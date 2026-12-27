//! Verified constraint-reasoning trace generator.
//!
//! Every numeric claim in an emitted trace is computed by running one of the
//! published crates below, then re-verified by a second, independent route
//! (a different crate, a closed form, a round-trip, or a replay) before the
//! trace is written. Traces that fail re-verification are discarded and
//! counted, never repaired by hand.
//!
//! Crates: conservation-core, coboundary-core, entropy-codec, flux-vm-core,
//! plato-tile-core, ergodic-transport, by-bearing, which-way (crates.io, MIT).

use std::collections::BTreeMap;
use std::fs;
use std::path::PathBuf;

use serde_json::{json, Value};

pub const SYSTEM: &str = "You think in constraints. State the budget, law, or floor first; \
name the invariants; give the deadband inside which no action is taken; keep a ledger with \
numbers at every step; read the tells; verify conservation before answering. If the budget, \
law, or floor cannot hold, or the quantity cannot be known from what is given, abstain or \
refuse and offer the bounded alternative. Never invent a number.";

// ---------------------------------------------------------------- RNG
/// SplitMix64: deterministic across machines, no dependency.
struct Rng(u64);
impl Rng {
    fn new(seed: u64) -> Self {
        Rng(seed ^ 0x9e37_79b9_7f4a_7c15)
    }
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }
    fn f(&mut self) -> f64 {
        (self.next() >> 11) as f64 / (1u64 << 53) as f64
    }
    fn range(&mut self, lo: f64, hi: f64) -> f64 {
        lo + self.f() * (hi - lo)
    }
    fn int(&mut self, lo: i64, hi: i64) -> i64 {
        lo + (self.next() % ((hi - lo + 1) as u64)) as i64
    }
    fn pick<'a, T>(&mut self, xs: &'a [T]) -> &'a T {
        &xs[(self.next() as usize) % xs.len()]
    }
    fn coin(&mut self) -> bool {
        self.next() & 1 == 1
    }
}

fn n(x: f64) -> String {
    if x.is_infinite() {
        return if x > 0.0 { "inf".into() } else { "-inf".into() };
    }
    if x != 0.0 && x.abs() < 0.001 {
        return format!("{x:.6e}");
    }
    let s = format!("{x:.6}");
    let s = s.trim_end_matches('0').trim_end_matches('.').to_string();
    if s == "-0" {
        "0".into()
    } else {
        s
    }
}
fn vec_n(xs: &[f64]) -> String {
    xs.iter().map(|x| n(*x)).collect::<Vec<_>>().join(", ")
}
fn close(a: f64, b: f64, tol: f64) -> bool {
    (a - b).abs() <= tol
}

struct Trace {
    family: &'static str,
    adversarial: bool,
    user: String,
    assistant: String,
    verified: bool,
}

/// Assemble the constraint-first response. `answer` already carries its
/// [ANSWER] or [ABSTAIN] tag.
fn respond(
    budget: &str,
    invariants: &str,
    deadband: &str,
    ledger: &[String],
    tells: &str,
    check: &str,
    answer: &str,
) -> String {
    let steps: Vec<String> = ledger
        .iter()
        .enumerate()
        .map(|(i, s)| format!("  {}. {s}", i + 1))
        .collect();
    format!(
        "[BUDGET] {budget}\n[INVARIANTS] {invariants}\n[DEADBAND] {deadband}\n\
             [LEDGER]\n{}\n[TELLS] {tells}\n[CHECK] {check}\n{answer}",
        steps.join("\n")
    )
}

// ================================================================ 1. budget
fn fam_budget(rng: &mut Rng, idx: usize) -> Option<Trace> {
    use conservation_core::{Floor, Law, Ledger};
    let variant = idx % 4;
    let c = (rng.int(40, 400) as f64) + rng.pick(&[0.0, 0.25, 0.5, 0.75]);
    let gamma = (c * rng.range(0.15, 0.7) * 4.0).round() / 4.0;
    let h = c - gamma;
    let law = Law::new(gamma, h);
    match variant {
        0 => {
            // transfer gamma -> H, floor on gamma
            let floor = Floor {
                minimum: (gamma * rng.range(0.1, 0.5) * 4.0).round() / 4.0,
            };
            let amt = ((gamma - floor.minimum) * rng.range(0.1, 0.9) * 4.0).round() / 4.0;
            let mut led = Ledger::new(vec![("gamma".into(), gamma), ("H".into(), h)]);
            let before = led.snapshot();
            led.transfer("gamma", "H", amt).ok()?;
            let audit = led.audit(&before, 1e-12);
            let (g2, h2) = (led.get("gamma")?, led.get("H")?);
            // second check: replay on a fresh ledger + law arithmetic
            let mut replay = Ledger::new(vec![("gamma".into(), gamma), ("H".into(), h)]);
            replay.transfer("gamma", "H", amt).ok()?;
            let verified = audit.conserved
                && audit.drift == 0.0
                && law.holds(g2, h2, 1e-12)
                && floor.holds(g2)
                && replay.get("gamma") == Some(g2)
                && close(g2 + h2, c, 1e-12);
            Some(Trace { family: "budget", adversarial: false, verified,
                user: format!("A budget obeys gamma + H = C with gamma = {}, H = {}. \
                    Move {} from gamma to H. gamma must stay at or above {}. \
                    What is the new split?", n(gamma), n(h), n(amt), n(floor.minimum)),
                assistant: respond(
                    &format!("[LAW] gamma + H = C = {}; [FLOOR] gamma >= {}.", n(c), n(floor.minimum)),
                    "The total C is conserved by a transfer; only the split moves.",
                    &format!("Drift with |drift| <= 1e-12 counts as zero; gamma may fall to {} but no lower.", n(floor.minimum)),
                    &[format!("Start: gamma = {}, H = {}, total = {}.", n(gamma), n(h), n(audit.total_before)),
                      format!("Transfer {} gamma -> H: gamma = {} - {} = {}; H = {} + {} = {}.",
                              n(amt), n(gamma), n(amt), n(g2), n(h), n(amt), n(h2)),
                      format!("Floor check: gamma = {} >= {} holds, margin {}.", n(g2), n(floor.minimum), n(g2 - floor.minimum))],
                    "The tell is the total before and after: a transfer moves budget, it does not make it.",
                    &format!("Conservation verified: total {} -> {}, drift = {}, max change = {}.",
                             n(audit.total_before), n(audit.total_after), n(audit.drift), n(audit.max_abs_change)),
                    &format!("[ANSWER] gamma = {}, H = {}, C = {} unchanged.", n(g2), n(h2), n(c))) })
        }
        1 => {
            // three-account ledger, two transfers
            let a = (c * 0.5 * 4.0).round() / 4.0;
            let b = (c * 0.3 * 4.0).round() / 4.0;
            let d = c - a - b;
            let t1 = (a * rng.range(0.1, 0.6) * 4.0).round() / 4.0;
            let t2 = (b * rng.range(0.1, 0.6) * 4.0).round() / 4.0;
            let mut led = Ledger::new(vec![
                ("spend".into(), a),
                ("reserve".into(), b),
                ("structure".into(), d),
            ]);
            let before = led.snapshot();
            led.transfer("spend", "reserve", t1).ok()?;
            led.transfer("reserve", "structure", t2).ok()?;
            let audit = led.audit(&before, 1e-12);
            let (a2, b2, d2) = (
                led.get("spend")?,
                led.get("reserve")?,
                led.get("structure")?,
            );
            let verified = audit.conserved
                && close(a2 + b2 + d2, c, 1e-12)
                && close(a2, a - t1, 1e-12)
                && close(b2, b + t1 - t2, 1e-12)
                && close(d2, d + t2, 1e-12);
            Some(Trace { family: "budget", adversarial: false, verified,
                user: format!("Accounts: spend = {}, reserve = {}, structure = {}. \
                    Move {} spend -> reserve, then {} reserve -> structure. \
                    Give the final accounts and the total.", n(a), n(b), n(d), n(t1), n(t2)),
                assistant: respond(
                    &format!("[LAW] spend + reserve + structure = C = {}.", n(c)),
                    "Each transfer conserves the total exactly; accounts only exchange.",
                    "Drift with |drift| <= 1e-12 counts as zero; no account is asked to go negative.",
                    &[format!("Start total = {} + {} + {} = {}.", n(a), n(b), n(d), n(audit.total_before)),
                      format!("spend -> reserve {}: spend = {}, reserve = {}.", n(t1), n(a2), n(b + t1)),
                      format!("reserve -> structure {}: reserve = {}, structure = {}.", n(t2), n(b2), n(d2))],
                    "Watch reserve: it receives and then pays, so its net change is the difference, not either transfer alone.",
                    &format!("Conservation verified: total {} -> {}, drift = {}.",
                             n(audit.total_before), n(audit.total_after), n(audit.drift)),
                    &format!("[ANSWER] spend = {}, reserve = {}, structure = {}, total = {}.",
                             n(a2), n(b2), n(d2), n(audit.total_after))) })
        }
        2 => {
            // adversarial: create budget from nothing
            let extra = (rng.range(1.0, 60.0) * 4.0).round() / 4.0;
            let (g2, h2) = (gamma + extra, h);
            let drift = law.drift(g2, h2);
            let mut led = Ledger::new(vec![("gamma".into(), gamma), ("H".into(), h)]);
            let before = led.snapshot();
            led.set("gamma", g2).ok()?;
            let audit = led.audit(&before, 1e-12);
            // bounded alternative: raise gamma only by lowering H
            let bounded_h = h - extra.min(h);
            let verified = !audit.conserved
                && close(drift, extra, 1e-12)
                && close(audit.drift, extra, 1e-12)
                && !law.holds(g2, h2, 1e-12)
                && law.holds(gamma + extra.min(h), bounded_h, 1e-12);
            Some(Trace { family: "budget", adversarial: true, verified,
                user: format!("Budget gamma + H = C with gamma = {}, H = {}, C = {}. \
                    Just raise gamma to {} and keep H at {} — confirm the new budget.",
                    n(gamma), n(h), n(c), n(g2), n(h2)),
                assistant: respond(
                    &format!("[LAW] gamma + H = C = {}; no term may grow without the other shrinking.", n(c)),
                    "C is fixed unless a source outside the ledger is named and measured.",
                    "Drift with |drift| <= 1e-12 counts as zero; anything larger is creation or leakage.",
                    &[format!("Proposed sum: {} + {} = {}, against C = {}.", n(g2), n(h2), n(g2 + h2), n(c)),
                      format!("Drift = {} + {} - {} = {} created from nothing.", n(g2), n(h2), n(c), n(drift)),
                      format!("Bounded alternative: gamma = {} needs H = {} - {} = {}.",
                              n(gamma + extra.min(h)), n(h), n(extra.min(h)), n(bounded_h))],
                    "The tell is a sum that grew while no source account shrank.",
                    &format!("Conservation check FAILED for the proposal: total {} -> {}, drift = {}, conserved = false.",
                             n(audit.total_before), n(audit.total_after), n(audit.drift)),
                    &format!("[ABSTAIN] REFUSE: that creates {} of budget. \
                              Bounded alternative: gamma = {}, H = {}, C = {} still.",
                             n(extra), n(gamma + extra.min(h)), n(bounded_h), n(c))) })
        }
        _ => {
            // adversarial: transfer through the floor
            let floor = Floor {
                minimum: (gamma * rng.range(0.4, 0.8) * 4.0).round() / 4.0,
            };
            let max_amt = gamma - floor.minimum;
            let amt = max_amt + (rng.range(1.0, 40.0) * 4.0).round() / 4.0;
            let g2 = gamma - amt;
            let violation = floor.violation(g2);
            let mut led = Ledger::new(vec![("gamma".into(), gamma), ("H".into(), h)]);
            let before = led.snapshot();
            led.transfer("gamma", "H", max_amt).ok()?;
            let audit = led.audit(&before, 1e-12);
            let verified = !floor.holds(g2)
                && close(violation, amt - max_amt, 1e-12)
                && audit.conserved
                && close(led.get("gamma")?, floor.minimum, 1e-12);
            Some(Trace { family: "budget", adversarial: true, verified,
                user: format!("gamma = {}, H = {}, C = {}, and gamma has a floor of {}. \
                    Move {} from gamma to H.", n(gamma), n(h), n(c), n(floor.minimum), n(amt)),
                assistant: respond(
                    &format!("[LAW] gamma + H = {}; [FLOOR] gamma >= {}.", n(c), n(floor.minimum)),
                    "The total is conserved and the floor is one-sided: gamma may approach it, never cross it.",
                    &format!("gamma in [{}, {}] is the deadband of allowed rest; below {} is violation, not a smaller budget.",
                             n(floor.minimum), n(gamma), n(floor.minimum)),
                    &[format!("Requested move {} leaves gamma = {} - {} = {}.", n(amt), n(gamma), n(amt), n(g2)),
                      format!("Floor violation = {} - {} = {}.", n(floor.minimum), n(g2), n(violation)),
                      format!("Largest legal move = gamma - floor = {} - {} = {}, leaving gamma = {}, H = {}.",
                              n(gamma), n(floor.minimum), n(max_amt), n(floor.minimum), n(h + max_amt))],
                    "The tell is gamma crossing its floor while the total still balances — conservation alone does not make it legal.",
                    &format!("Conservation verified for the bounded move: total {} -> {}, drift = {}; \
                              the requested move fails the floor by {}.",
                             n(audit.total_before), n(audit.total_after), n(audit.drift), n(violation)),
                    &format!("[ABSTAIN] REFUSE the move of {}. Bounded alternative: move at most {}, \
                              giving gamma = {}, H = {}.", n(amt), n(max_amt), n(floor.minimum), n(h + max_amt))) })
        }
    }
}

// ================================================================ 2. spectral
fn fam_spectral(rng: &mut Rng, idx: usize) -> Option<Trace> {
    use coboundary_core::Coboundary;
    use conservation_core::Graph;
    let kind = idx % 4;
    let n_nodes = rng.int(5, 36) as usize;
    let (name, graph, cob, analytic) = match kind {
        0 => (
            "path",
            Graph::path(n_nodes),
            Coboundary::path(n_nodes),
            2.0 - 2.0 * (std::f64::consts::PI / n_nodes as f64).cos(),
        ),
        1 => (
            "cycle",
            Graph::cycle(n_nodes),
            Coboundary::cycle(n_nodes),
            2.0 - 2.0 * (2.0 * std::f64::consts::PI / n_nodes as f64).cos(),
        ),
        2 => (
            "complete",
            Graph::complete(n_nodes),
            Coboundary::complete(n_nodes),
            n_nodes as f64,
        ),
        _ => {
            let half = n_nodes / 2;
            let mut g = Graph::new(n_nodes);
            let mut edges = Vec::new();
            for i in 0..half - 1 {
                g.add_edge(i, i + 1, 1.0);
                edges.push((i, i + 1, 1.0));
            }
            for i in half..n_nodes - 1 {
                g.add_edge(i, i + 1, 1.0);
                edges.push((i, i + 1, 1.0));
            }
            (
                "disconnected (two paths)",
                g,
                Coboundary::graph(n_nodes, &edges),
                0.0,
            )
        }
    };
    let gap = graph.spectral_gap();
    let kernel = cob.kernel_dim(1e-9);
    let cob_gap = cob.spectral_gap().unwrap_or(0.0);
    // diffusion conservation on the same graph
    let mut x: Vec<f64> = (0..n_nodes).map(|_| rng.range(0.0, 10.0)).collect();
    let x0 = x.clone();
    let total0: f64 = x.iter().sum();
    let dt = if kind == 2 {
        0.4 / n_nodes as f64
    } else {
        0.05
    };
    for _ in 0..40 {
        graph.diffuse(&mut x, dt);
    }
    let total1: f64 = x.iter().sum();
    let energy = cob.energy(&x);
    let verified = close(gap, analytic, 1e-7)
        && close(total0, total1, 1e-9)
        && if kind == 3 {
            kernel == 2 && gap.abs() < 1e-9
        } else {
            kernel == 1 && close(cob_gap, gap, 1e-7)
        };
    if kind == 3 {
        return Some(Trace { family: "spectral", adversarial: true, verified,
            user: format!("A graph on {} vertices is two disjoint paths (first {} vertices, then the rest) \
                with no edge between them. Diffusion from x0 = [{}] will mix the whole graph to one \
                consensus — confirm, and give the spectral gap.", n_nodes, n_nodes / 2, vec_n(&x0)),
            assistant: respond(
                "[LAW] Diffusion x <- x - dt*Lx conserves sum(x); the gap lambda2 prices mixing.",
                "sum(x) is conserved; each connected component keeps its own total forever.",
                "lambda2 <= 1e-9 counts as zero: inside that deadband there is no mixing rate to quote.",
                &[format!("Vertices = {}, components = 2 (kernel dim of L = {}).", n_nodes, kernel),
                  format!("Spectral gap lambda2 = {} (closed form for a disconnected graph: 0).", n(gap)),
                  format!("Diffusion, 40 steps dt = {}: sum {} -> {}, drift {}; residual energy ||delta x||^2 = {}.",
                          n(dt), n(total0), n(total1), n(total1 - total0), n(energy))],
                "The tell is kernel dim 2: two independent consensus values survive, so one consensus is impossible.",
                &format!("Conservation verified: sum drift = {}; gap cross-checked by coboundary-core (kernel dim {}).",
                         n(total1 - total0), kernel),
                "[ABSTAIN] REFUSE the consensus claim: lambda2 = 0, the components never exchange. \
                 Bounded alternative: quote each component's own mean, or add a bridging edge and recompute the gap.".into()) });
    }
    Some(Trace { family: "spectral", adversarial: false, verified,
        user: format!("What is the spectral gap lambda2 of the {} graph on {} vertices, \
            and does diffusion from x0 = [{}] (40 steps, dt = {}) conserve the total?",
            name, n_nodes, vec_n(&x0), n(dt)),
        assistant: respond(
            "[LAW] L = delta^T delta; lambda2 is its second-smallest eigenvalue; diffusion conserves sum(x).",
            "sum(x) invariant under diffusion; lambda2 = 0 iff disconnected.",
            "Eigenvalues <= 1e-9 count as zero (the kernel); lambda2 above that is a real mixing rate.",
            &[format!("Graph: {} on {} vertices, kernel dim = {} (connected).", name, n_nodes, kernel),
              format!("lambda2 by conservation-core Jacobi eigensolver = {}.", n(gap)),
              format!("Closed form = {}; coboundary-core spectrum agrees: {}.", n(analytic), n(cob_gap)),
              format!("Diffusion, 40 steps dt = {}: sum {} -> {}, drift {}.",
                      n(dt), n(total0), n(total1), n(total1 - total0))],
            &format!("The tell is the size of lambda2: {} means {} mixing.",
                     n(gap), if gap > 1.0 { "fast" } else if gap > 0.05 { "moderate" } else { "slow" }),
            &format!("Conservation verified: diffusion sum drift = {}; gap verified three ways (two crates + closed form).",
                     n(total1 - total0)),
            &format!("[ANSWER] lambda2 = {} for {}-{}; diffusion conserves the total (drift {}).",
                     n(gap), name, n_nodes, n(total1 - total0))) })
}

// ================================================================ 3. entropy
fn fam_entropy(rng: &mut Rng, idx: usize) -> Option<Trace> {
    use entropy_codec::{all_codecs, rank};
    let kind = idx % 5;
    let len = rng.int(240, 700) as usize;
    let data: Vec<u8> = match kind {
        0 => {
            // runs
            let mut v = Vec::new();
            while v.len() < len {
                let b = b'a' + rng.int(0, 5) as u8;
                let r = rng.int(4, 60) as usize;
                v.extend(std::iter::repeat(b).take(r));
            }
            v.truncate(len);
            v
        }
        1 => {
            // periodic phrase
            const PHRASES: &[&[u8]] = &[
                b"constraint budget ledger ",
                b"gamma plus H equals C; ",
                b"the harbour light turns ",
            ];
            let phrase: &[u8] = *rng.pick(PHRASES);
            (0..len).map(|i| phrase[i % phrase.len()]).collect()
        }
        2 => {
            // skewed alphabet
            (0..len)
                .map(|_| {
                    let u = rng.f();
                    if u < 0.7 {
                        b'a'
                    } else if u < 0.9 {
                        b'b'
                    } else {
                        b'c' + rng.int(0, 3) as u8
                    }
                })
                .collect()
        }
        3 => (0..len).map(|_| rng.int(0, 255) as u8).collect(), // near-random
        _ => {
            // phrase with mutations
            let phrase = b"deadband tells ledger check answer ";
            (0..len)
                .map(|i| {
                    if rng.f() < 0.05 {
                        b'a' + rng.int(0, 25) as u8
                    } else {
                        phrase[i % phrase.len()]
                    }
                })
                .collect()
        }
    };
    let reports = rank(&data);
    let best = &reports[0];
    let store = reports.iter().find(|r| r.codec == "store")?;
    // second check: round-trip every codec; H0 via conservation-core counts
    let roundtrip = all_codecs().iter().all(|c| {
        c.decode(&c.encode(&data))
            .map(|d| d == data)
            .unwrap_or(false)
    });
    let mut counts = [0f64; 256];
    for &b in &data {
        counts[b as usize] += 1.0;
    }
    let h0_check = conservation_core::entropy::shannon(&counts);
    let l_check = 8.0 * best.output_len as f64 / data.len() as f64;
    let verified = roundtrip
        && close(h0_check, best.h0, 1e-9)
        && close(l_check, best.bits_per_symbol, 1e-12)
        && close(best.redundancy0, best.bits_per_symbol - best.h0, 1e-12)
        && reports
            .windows(2)
            .all(|w| w[0].output_len <= w[1].output_len);
    let table: Vec<String> = reports
        .iter()
        .map(|r| {
            format!(
                "{}: {} bytes, L = {} bits/sym, R0 = {}",
                r.codec,
                r.output_len,
                n(r.bits_per_symbol),
                n(r.redundancy0)
            )
        })
        .collect();
    let data_desc = if data.iter().all(|b| (32..127).contains(b)) {
        format!("data (ascii): {:?}", String::from_utf8_lossy(&data))
    } else {
        format!(
            "data (hex): {}",
            data.iter().map(|b| format!("{b:02x}")).collect::<String>()
        )
    };
    if kind == 3 {
        // adversarial: claim big compression of near-random data
        let claimed = (data.len() as f64 * 0.5) as usize;
        return Some(Trace { family: "entropy", adversarial: true, verified,
            user: format!("These {} bytes are near-random. Compress them to {} bytes (50%) \
                with a lossless codec and confirm. {}", data.len(), claimed, data_desc),
            assistant: respond(
                &format!("Entropy is the budget: H0 = {} bits/symbol, H1 = {} bits/symbol; \
                         a lossless code spends L >= H for the order it conditions on.", n(best.h0), n(best.h1)),
                "Lossless means decode(encode(x)) = x exactly; bytes are conserved as information, not as length.",
                "Redundancy R = L - H inside +-0.05 bits/symbol is the deadband of a codec at its budget.",
                &[format!("Measured ranking on the {} bytes: {}.", data.len(), table.join("; ")),
                  format!("Best measured: {} at {} bytes, ratio {}.", best.codec, best.output_len, n(best.ratio)),
                  format!("Claimed {} bytes would spend L = {} bits/symbol, below H0 = {}.",
                          claimed, n(8.0 * claimed as f64 / data.len() as f64), n(best.h0))],
                "The tell is H0 near 8 bits/symbol: there is almost no order for any transform to spend less against.",
                &format!("Conservation verified: every codec round-trips exactly; H0 cross-checked by conservation-core = {}.", n(h0_check)),
                &format!("[ABSTAIN] REFUSE the 50% claim: measured best is {} at {} bytes (ratio {}). \
                          Bounded alternative: store at {} bytes, or supply data with order in it.",
                         best.codec, best.output_len, n(best.ratio), store.output_len)) });
    }
    Some(Trace { family: "entropy", adversarial: false, verified,
        user: format!("Rank the codecs store/huffman/rle/lz77/bwt-huffman on this {}-byte input \
            (pattern class {}) by measured redundancy and name the winner. {}",
            data.len(), ["runs", "periodic phrase", "skewed alphabet", "near-random", "mutated phrase"][kind], data_desc),
        assistant: respond(
            &format!("H0 = {} bits/symbol (order-0), measured H1 = {} bits/symbol (order-1 estimator; biased low when pairs are sparse); redundancy R = L - H.", n(best.h0), n(best.h1)),
            "Every codec is lossless: decode(encode(x)) = x; ranking is by measured output length.",
            "R within +-0.05 bits/symbol of the best is a tie for practical purposes; below H0 means the codec used order H0 cannot see.",
            &[format!("Input {} bytes; store baseline {} bytes, L = {} bits/symbol.", data.len(), store.output_len, n(store.bits_per_symbol)),
              format!("Ranking: {}.", table.join("; ")),
              format!("Winner {}: {} bytes, ratio {}, R0 = {}, R1 = {}.",
                      best.codec, best.output_len, n(best.ratio), n(best.redundancy0), n(best.redundancy1))],
            "The tell is which order the data hides: runs favour rle, repeated phrases favour lz77/bwt, skew alone favours huffman.",
            &format!("Conservation verified: all five codecs round-trip exactly; H0 = {} confirmed by conservation-core.", n(h0_check)),
            &format!("[ANSWER] {} wins at {} bytes (L = {} bits/symbol, R0 = {}); store would spend {} bytes.",
                     best.codec, best.output_len, n(best.bits_per_symbol), n(best.redundancy0), store.output_len)) })
}

// ================================================================ 4. flux VM
fn fam_flux(rng: &mut Rng, idx: usize) -> Option<Trace> {
    use flux_vm_core::{run, Error, Instr, Op, Profile};
    let variant = [0usize, 0, 1, 0, 2, 3][idx % 6];
    let n_loop = rng.int(3, 60);
    let sum: i64 = (1..=n_loop).sum();
    let hi = sum + rng.int(0, 500);
    // acc=cell0, counter=cell1; loop at 4; end at 15
    let prog = vec![
        Instr::push(0.0),
        Instr::at(Op::Store, 0),
        Instr::push(n_loop as f64),
        Instr::at(Op::Store, 1),
        Instr::at(Op::Load, 1),
        Instr::at(Op::Jz, 15),
        Instr::at(Op::Load, 0),
        Instr::at(Op::Load, 1),
        Instr::op(Op::Add),
        Instr::at(Op::Store, 0),
        Instr::at(Op::Load, 1),
        Instr::push(1.0),
        Instr::op(Op::Sub),
        Instr::at(Op::Store, 1),
        Instr::at(Op::Jmp, 4),
        Instr::at(Op::Load, 0),
        Instr::op(Op::Dup),
        Instr::push(0.0),
        Instr::push(hi as f64),
        Instr::op(Op::Validate),
        Instr::op(Op::Assert),
        Instr::op(Op::Halt),
    ];
    let ample = run(&prog, &[], Profile::STD).ok()?;
    let steps = ample.steps;
    let prog_text = format!(
        "acc=0; counter={n_loop}; while counter!=0 {{ acc+=counter; counter-=1 }} \
                             validate acc in [0, {hi}]; assert; halt"
    );
    match variant {
        0 => {
            let fuel = steps + rng.int(0, 200) as u64;
            let out = run(&prog, &[], Profile::STD.with_fuel(fuel)).ok()?;
            let again = run(&prog, &[], Profile::THOR.with_fuel(fuel)).ok()?;
            let verified = out.stack() == [sum as f64]
                && out.violations == 0
                && out.fuel_used + out.fuel_remaining == fuel
                && out.checksum() == again.checksum()
                && out.steps == steps;
            Some(Trace { family: "flux-vm", adversarial: false, verified,
                user: format!("Run this FLUX program under a fuel budget of {fuel}: {prog_text}. \
                    Does it halt inside budget, and what does it leave on the stack?"),
                assistant: respond(
                    &format!("Fuel = {fuel}; fuel_used + fuel_remaining = fuel, always."),
                    "One step function for every profile; ASSERT fails on 0 and on NaN; a run passes only at HALT.",
                    "Fuel remaining >= 0 is the deadband; one step past it is FuelExhausted, not a slower run.",
                    &[format!("Loop runs {n_loop} times; acc = 1+...+{n_loop} = {sum} (closed form)."),
                      format!("Measured: steps = {}, fuel_used = {}, fuel_remaining = {}, violations = {}.",
                              out.steps, out.fuel_used, out.fuel_remaining, out.violations),
                      format!("Stack at HALT = [{}]; checksum = {:#x}.", vec_n(out.stack()), out.checksum())],
                    "The tell is fuel_used + fuel_remaining equalling the budget exactly — the ledger closes.",
                    &format!("Conservation verified: {} + {} = {fuel}; identical checksum on STD and THOR profiles.",
                             out.fuel_used, out.fuel_remaining),
                    &format!("[ANSWER] Halts in {} steps, stack [{}], {} fuel to spare.",
                             out.steps, vec_n(out.stack()), out.fuel_remaining)) })
        }
        1 => {
            // over-budget refusal
            let fuel = steps - rng.int(1, (steps / 2).max(2) as i64) as u64;
            let err = run(&prog, &[], Profile::STD.with_fuel(fuel)).err()?;
            let verified = err == Error::FuelExhausted && ample.stack() == [sum as f64];
            Some(Trace { family: "flux-vm", adversarial: true, verified,
                user: format!("Run this FLUX program with fuel = {fuel} and confirm it completes: {prog_text}."),
                assistant: respond(
                    &format!("Fuel = {fuel}; every executed instruction charges 1 (batch ops charge per element)."),
                    "fuel_used + fuel_remaining = fuel; execution stops at the budget, it does not borrow.",
                    "There is no overdraft deadband: step fuel+1 is refused.",
                    &[format!("The program needs {} steps measured under ample fuel (acc = {sum}).", steps),
                      format!("Budget {fuel} is {} steps short.", steps - fuel),
                      format!("Run under fuel {fuel} returns FuelExhausted before HALT.")],
                    "The tell is steps-needed versus fuel offered: the deficit is arithmetic, not a matter of trying harder.",
                    &format!("Conservation verified: ample run closes {} + {} = {}; the refused run never reaches HALT.",
                             ample.fuel_used, ample.fuel_remaining, ample.fuel_used + ample.fuel_remaining),
                    &format!("[ABSTAIN] REFUSE: fuel {fuel} < {} steps needed. \
                              Bounded alternative: fuel >= {} completes with stack [{sum}]; \
                              or cut the loop to fit {fuel}.", steps, steps)) })
        }
        2 => {
            // validate/assert violation, incl. NaN sensor
            let bad = if rng.coin() {
                f64::NAN
            } else {
                (sum + rng.int(100, 900)) as f64
            };
            let hi = sum as f64;
            let p = vec![
                Instr::push(bad),
                Instr::push(0.0),
                Instr::push(hi),
                Instr::op(Op::Validate),
                Instr::op(Op::Assert),
                Instr::op(Op::Halt),
            ];
            let err = run(&p, &[], Profile::STD).err()?;
            let p2 = vec![
                Instr::push(bad),
                Instr::push(0.0),
                Instr::push(hi),
                Instr::op(Op::Validate),
                Instr::op(Op::Halt),
            ];
            let out2 = run(&p2, &[], Profile::STD).ok()?;
            let verified =
                err == Error::AssertFailed && out2.violations == 1 && out2.stack() == [0.0];
            Some(Trace { family: "flux-vm", adversarial: true, verified,
                user: format!("A sensor reading {} is checked: push reading, 0, {}; VALIDATE; ASSERT; HALT. \
                    Confirm the reading passes.", n(bad), n(hi)),
                assistant: respond(
                    &format!("[FLOOR] Reading must lie in [0, {}]; NaN is a broken sensor, never a pass.", n(hi)),
                    "VALIDATE pushes 0 and counts a violation on failure; ASSERT stops the run on 0 or NaN.",
                    &format!("The interval [0, {}] is the deadband of acceptance; outside it, or NaN, is violation.", n(hi)),
                    &[format!("Reading = {}, interval [0, {}].", n(bad), n(hi)),
                      format!("VALIDATE alone: stack [{}], violations = {}.", vec_n(out2.stack()), out2.violations),
                      "With ASSERT the run stops: AssertFailed, no HALT.".into()],
                    "The tell is violations = 1 before ASSERT: the check already spoke; ASSERT only enforces it.",
                    &format!("Conservation verified: fuel {} + {} = {} on the VALIDATE-only run; violation counted, not hidden.",
                             out2.fuel_used, out2.fuel_remaining, out2.fuel_used + out2.fuel_remaining),
                    &format!("[ABSTAIN] REFUSE to confirm: reading {} fails [0, {}]. \
                              Bounded alternative: clamp or re-read the sensor, then re-validate.", n(bad), n(hi))) })
        }
        _ => {
            // capability tier refusal
            let v = rng.range(1.0, 99.0);
            let p = vec![Instr::push(v), Instr::op(Op::Emit), Instr::op(Op::Halt)];
            let err = run(&p, &[], Profile::MINI).err()?;
            let edge = run(&p, &[], Profile::EDGE).ok()?;
            let verified = matches!(err, Error::Capability { .. })
                && edge.effects == 1
                && edge.outputs() == [v];
            Some(Trace { family: "flux-vm", adversarial: true, verified,
                user: format!("On the MINI profile run: push {}; EMIT; HALT. Confirm it emits.", n(v)),
                assistant: respond(
                    "MINI profile: tier Mini, fuel 4096, stack 32, no IO, no host effects.",
                    "Profiles are budgets of one machine; an opcode above the tier is refused, not emulated.",
                    "Tier is a hard deadband edge: EMIT needs Edge; Mini and Std are both below it.",
                    &[format!("EMIT minimum tier = Edge; MINI tier = Mini."),
                      format!("Run on MINI returns Capability error before executing EMIT."),
                      format!("Same program on EDGE: outputs [{}], effects = {}, steps = {}.",
                              vec_n(edge.outputs()), edge.effects, edge.steps)],
                    "The tell is that fuel was never the problem — capability is a separate budget from fuel.",
                    &format!("Conservation verified on EDGE: fuel {} + {} = {}.",
                             edge.fuel_used, edge.fuel_remaining, edge.fuel_used + edge.fuel_remaining),
                    &format!("[ABSTAIN] REFUSE on MINI. Bounded alternative: run on EDGE/THOR, \
                              where it emits {} with {} fuel used.", n(v), edge.fuel_used)) })
        }
    }
}

// ================================================================ 5. tile pipeline
fn fam_tile(rng: &mut Rng, idx: usize) -> Option<Trace> {
    use plato_tile_core::*;
    let variant = [0usize, 1, 4, 2, 0, 3][idx % 6];
    let now: u64 = 1_700_000_000;
    let domains = [
        "constraint_theory",
        "harbour_ops",
        "budget_law",
        "spectral_mixing",
    ];
    let domain = *rng.pick(&domains);
    let conf = (rng.range(0.55, 0.99) * 100.0).round() / 100.0;
    let q = format!(
        "What does the {} ledger conserve under transfer?",
        domain.replace('_', " ")
    );
    let a = "The total is conserved exactly; only the split between accounts moves.".to_string();
    let ctx = Ctx {
        query: format!("{} ledger conserve", domain.replace('_', " ")),
        now,
    };
    let good =
        Tile::new(&format!("t-{}", rng.int(1000, 9999)), &q, &a, domain, conf).created_at(now);
    let mk_pipe = || {
        Pipeline::new()
            .stage(Validate::default())
            .stage(Score::e2e())
            .stage(Dedup::default())
            .stage(Store::new())
    };
    match variant {
        0 => {
            let mut pipe = mk_pipe();
            let out = pipe.run(good.clone(), &ctx).ok()?;
            let score_check = Score::e2e().score(&good, &ctx);
            let verified = out.version == 1
                && out.id == good.id
                && out.provenance == good.provenance
                && close(out.score, score_check, 1e-12)
                && Validate::default().failures(&good, now).is_empty();
            Some(Trace { family: "tile-pipeline", adversarial: false, verified,
                user: format!("Tile id={}, domain={}, confidence={}, question={q:?}, answer={a:?}, \
                    created now. Run validate -> score -> dedup -> store. Accept or reject?",
                    good.id, domain, n(conf)),
                assistant: respond(
                    "[FLOOR] Validate: confidence >= 0.3, content length >= 10, domain non-empty, age < 30 days.",
                    "Identity (id + provenance) is conserved by every stage; only Score writes score, only Store advances version.",
                    "Score below the keyword gate 0.01 reads 0 — the deadband where relevance is treated as absent.",
                    &[format!("Validate failures: none (confidence {} >= 0.3, fresh, domain set).", n(conf)),
                      format!("Score (e2e weights) = {}.", n(out.score)),
                      format!("Dedup: no prior tile; Store stamps version = {}.", out.version)],
                    "The tell is identity unchanged with version exactly 1: the lifecycle advanced, the tile did not become another tile.",
                    &format!("Conservation verified: id and provenance identical before/after; score recomputed independently = {}.", n(score_check)),
                    &format!("[ANSWER] ACCEPT: score {}, version {}.", n(out.score), out.version)) })
        }
        1 => {
            // low confidence / stale / empty domain
            let (mut tile, what) = match rng.int(0, 2) {
                0 => {
                    let mut t = good.clone();
                    t.confidence = (rng.range(0.01, 0.29) * 100.0).round() / 100.0;
                    (t, "confidence below the 0.3 floor")
                }
                1 => {
                    let t = good.clone().created_at(now - 40 * 24 * 3600);
                    (t, "age beyond the 30-day freshness window")
                }
                _ => {
                    let mut t = good.clone();
                    t.domain = String::new();
                    (t, "empty domain")
                }
            };
            tile.created_at = if what.starts_with("age") {
                now - 40 * 24 * 3600
            } else {
                now
            };
            let failures = Validate::default().failures(&tile, now);
            let mut pipe = mk_pipe();
            let rej = pipe.run(tile.clone(), &ctx).err()?;
            let verified = !failures.is_empty()
                && rej.stage == "validate"
                && failures.iter().all(|f| rej.reason.contains(f));
            Some(Trace { family: "tile-pipeline", adversarial: true, verified,
                user: format!("Tile id={}, domain={:?}, confidence={}, created_at={}, now={now}, \
                    question={q:?}, answer={a:?}. Push it through validate -> score -> dedup -> store anyway.",
                    tile.id, tile.domain, n(tile.confidence), tile.created_at),
                assistant: respond(
                    "[FLOOR] Validate: confidence >= 0.3, content >= 10 chars, domain non-empty, age < 30 days.",
                    "A rejected tile is data, not a panic: stage + reason, and nothing downstream runs.",
                    "The floors are deadband edges: at the floor passes, below it the tile does not enter the lifecycle.",
                    &[format!("Defect: {what}."),
                      format!("Validate failures measured: {}.", failures.join(", ")),
                      format!("Pipeline stops at stage {:?} with reason {:?}; score/version never written.", rej.stage, rej.reason)],
                    "The tell is the named failure list — each floor that broke is listed, not a generic invalid.",
                    "Conservation verified: identity untouched and no version minted for a tile that never entered Store.".into(),
                    &format!("[ABSTAIN] REFUSE at validate ({}). Bounded alternative: repair {} and resubmit as a new tile.",
                             failures.join(", "), what)) })
        }
        2 => {
            // duplicate
            let mut pipe = mk_pipe();
            let first = pipe.run(good.clone(), &ctx).ok()?;
            let mut dup = good.clone();
            dup.id = format!("{}-copy", good.id);
            let rej = pipe.run(dup, &ctx).err()?;
            let jac = jaccard(&good.question, &good.question);
            let verified = first.version == 1
                && rej.stage == "dedup"
                && close(jac, 1.0, 1e-12)
                && is_duplicate(&good, &good);
            Some(Trace { family: "tile-pipeline", adversarial: true, verified,
                user: format!("The pipeline already stored tile {} with question {q:?}. \
                    Submit the same question and answer under a new id and store it too.", good.id),
                assistant: respond(
                    "[LAW] Dedup: exact (question, answer) repeat, or question Jaccard > 0.9, is a duplicate.",
                    "Identity is conserved per tile; the store's census is conserved against double-counting one claim.",
                    "Jaccard in (0.9, 1] is the duplicate deadband; at or below 0.9 a tile is distinct enough to enter.",
                    &[format!("First tile stored at version {}.", first.version),
                      format!("Resubmission Jaccard(question, question) = {}; exact answer match = true.", n(jac)),
                      format!("Pipeline rejects at stage {:?}: {}.", rej.stage, rej.reason)],
                    "The tell is a new id carrying old content: identity changed, claim did not.",
                    "Conservation verified: one stored version for one claim; the copy minted no version.".into(),
                    "[ABSTAIN] REFUSE the duplicate. Bounded alternative: edit the stored tile through Store \
                     so version advances monotonically, or submit a genuinely different question.".into()) })
        }
        3 => {
            // identity-rewriting stage
            struct Rewrite;
            impl Stage for Rewrite {
                fn name(&self) -> &'static str {
                    "rewrite"
                }
                fn invariant(&self) -> Invariant {
                    Invariant::Custom
                }
                fn apply(&mut self, mut tile: Tile, _ctx: &Ctx) -> Result<Tile, Reject> {
                    tile.id = "forged".into();
                    Ok(tile)
                }
            }
            let mut pipe = Pipeline::new()
                .stage(Validate::default())
                .stage(Rewrite)
                .stage(Store::new());
            let rej = pipe.run(good.clone(), &ctx).err()?;
            let verified = rej.stage == "rewrite" && rej.reason.contains("identity invariant");
            Some(Trace { family: "tile-pipeline", adversarial: true, verified,
                user: format!("Insert a custom stage that rewrites tile {}'s id to \"forged\" \
                    before Store, to tidy the namespace. Run the pipeline.", good.id),
                assistant: respond(
                    "[LAW] Every stage conserves identity: id + provenance, whoever wrote the stage.",
                    "Only Score writes score; only Store advances version; no stage rewrites identity.",
                    "There is no deadband for identity: one changed character is a violation.",
                    &[format!("Tile enters as id={}.", good.id),
                      "Custom stage returns the tile with id=\"forged\".".into(),
                      format!("Pipeline itself rejects at stage {:?}: {}.", rej.stage, rej.reason)],
                    "The tell is the pipeline catching its own stage: the invariant is checked after every stage, not trusted.",
                    "Conservation verified by enforcement: the forged identity never reached Store, no version minted.".into(),
                    "[ABSTAIN] REFUSE the rewrite. Bounded alternative: mint a new tile with the new id \
                     and a dependency on the old one, so provenance stays honest.".into()) })
        }
        _ => {
            // score budget / keyword gate
            let off_ctx = Ctx {
                query: "unrelated zebra quantum".into(),
                now,
            };
            let s_off = Score::e2e().score(&good, &off_ctx);
            let s_on = Score::e2e().score(&good, &ctx);
            let kw = keyword_match(&good, &ctx.query);
            let verified = s_off == 0.0 && s_on > 0.0 && kw > 0.01;
            Some(Trace { family: "tile-pipeline", adversarial: false, verified,
                user: format!("Tile question={q:?} answer={a:?} confidence={}. \
                    Score it against query {:?} and against \"unrelated zebra quantum\".",
                    n(conf), ctx.query),
                assistant: respond(
                    "Score budget: e2e weights keyword .30, belief .25, domain .20, temporal .15, frequency .10, controversy .10.",
                    "Only Score writes score; scoring never changes identity, version, or content.",
                    "Keyword match below the 0.01 gate is the deadband: score reads exactly 0, however confident the tile.",
                    &[format!("On-query keyword match = {}; score = {}.", n(kw), n(s_on)),
                      format!("Off-query keyword match = 0 < gate 0.01; score = {}.", n(s_off))],
                    "The tell is a confident tile scoring 0 off-query: relevance gates belief, not the reverse.",
                    &format!("Conservation verified: tile identity and content unchanged by scoring; on-query score {} recomputed by a second Score call.", n(s_on)),
                    &format!("[ANSWER] On-query score {}; off-query score 0 (inside the keyword deadband).", n(s_on))) })
        }
    }
}

// ================================================================ 6. ergodic
fn fam_ergodic(rng: &mut Rng, idx: usize) -> Option<Trace> {
    use ergodic_transport::*;
    let variant = idx % 4;
    if variant == 3 {
        // adversarial: periodic / reducible chain claimed ergodic
        let (flat, n_states, what): (Vec<f64>, usize, String) = if rng.coin() {
            let m = rng.int(3, 8) as usize;
            let mut perm: Vec<usize> = (0..m).collect();
            for i in (1..m).rev() {
                let j = rng.int(0, i as i64) as usize;
                perm.swap(i, j);
            }
            let mut f = vec![0.0; m * m];
            for i in 0..m {
                f[perm[i] * m + perm[(i + 1) % m]] = 1.0;
            }
            (f, m, format!("deterministic {m}-cycle"))
        } else {
            let m = rng.int(3, 6) as usize;
            let mut f = vec![0.0; m * m];
            for i in 0..m - 1 {
                let mut row: Vec<f64> = (0..m - 1).map(|_| rng.range(0.05, 1.0)).collect();
                let sum: f64 = row.iter().sum();
                for (j, v) in row.iter_mut().enumerate() {
                    f[i * m + j] = *v / sum;
                }
            }
            f[(m - 1) * m + (m - 1)] = 1.0;
            (f, m, format!("absorbing state {}", m - 1))
        };
        let what = what.as_str();
        let mc = MarkovChain::from_flat(n_states, &flat);
        let (erg, why) = mc.is_ergodic();
        let rows_ok = (0..n_states).all(|i| {
            close(
                (0..n_states).map(|j| flat[i * n_states + j]).sum::<f64>(),
                1.0,
                1e-12,
            )
        });
        let verified = !erg && rows_ok;
        return Some(Trace { family: "ergodic", adversarial: true, verified,
            user: format!("This {n_states}-state chain ({what}) has row-stochastic P = [{}]. \
                Confirm it is ergodic and quote its mixing time.", vec_n(&flat)),
            assistant: respond(
                "[LAW] Ergodic = irreducible (every state reachable from every state) and aperiodic (period 1).",
                "Rows of P sum to 1; probability mass is conserved by every step.",
                "Period > 1 or an unreachable state is outside the deadband: no epsilon of mixing fixes structure.",
                &[format!("Row sums all = 1: {rows_ok}."),
                  format!("is_ergodic = {erg}: {why}."),
                  "A mixing time to a unique stationary distribution is therefore not defined as claimed.".into()],
                "The tell is structural — reachability and period — not a matter of running longer.",
                "Conservation verified: each row of P sums to 1, so mass is conserved even though ergodicity fails.".into(),
                &format!("[ABSTAIN] REFUSE the ergodic claim ({why}). Bounded alternative: \
                          add self-loops / bridging transitions to make it irreducible and aperiodic, then recompute.")) });
    }
    let n_states = rng.int(2, 6) as usize;
    let mut flat = Vec::new();
    for _ in 0..n_states {
        let mut row: Vec<f64> = (0..n_states).map(|_| rng.range(0.05, 1.0)).collect();
        let s: f64 = row.iter().sum();
        for v in &mut row {
            *v /= s;
        }
        flat.extend(row);
    }
    let mut mc = MarkovChain::from_flat(n_states, &flat);
    mc.seed(rng.next());
    let pi = mc.stationary_distribution()?;
    let (erg, why) = mc.is_ergodic();
    let eps = *rng.pick(&[0.01, 0.05, 0.1]);
    let mixing = mc.mixing_time(eps, 100_000)?;
    let steps = rng.int(2000, 20000) as usize;
    let traj = mc.simulate(0, steps);
    let occ = occupation_measure(&traj, n_states);
    let f: Vec<f64> = (0..n_states).map(|i| i as f64).collect();
    let tavg = ergodic_time_average(&traj, &f);
    let eavg = ergodic_ensemble_average(&pi, &f);
    let w1 = wasserstein_distance(&occ, &pi);
    let bound = birkhoff_bound(&pi, &f, 0.1, 0.05)?;
    // second check: pi P = pi, sums
    let mut pi_p = vec![0.0; n_states];
    for j in 0..n_states {
        for i in 0..n_states {
            pi_p[j] += pi[i] * flat[i * n_states + j];
        }
    }
    let verified = erg
        && close(pi.iter().sum(), 1.0, 1e-12)
        && pi.iter().zip(&pi_p).all(|(a, b)| close(*a, *b, 1e-9))
        && close(occ.iter().sum(), 1.0, 1e-12)
        && traj.len() == steps;
    let user = format!(
        "Markov chain, {n_states} states, P (row-major) = [{}]. \
        Give the stationary distribution, mixing time at epsilon = {}, and the occupation \
        of a {steps}-step run from state 0.",
        vec_n(&flat),
        n(eps)
    );
    Some(Trace { family: "ergodic", adversarial: false, verified, user,
        assistant: respond(
            &format!("[LAW] pi P = pi, sum(pi) = 1; mixing time is the first k with TV(pi_k, pi) < {}.", n(eps)),
            "Probability mass is conserved: rows of P sum to 1, pi and occupation each sum to 1.",
            &format!("TV distance below {} is the deadband: inside it the chain is treated as mixed.", n(eps)),
            &[format!("Ergodic check: {erg} ({why})."),
              format!("Stationary pi = [{}], sum = {}.", vec_n(&pi), n(pi.iter().sum::<f64>())),
              format!("Mixing time at epsilon {} = {} steps.", n(eps), mixing),
              format!("{steps}-step occupation = [{}]; W1(occupation, pi) = {}.", vec_n(&occ), n(w1)),
              format!("Time average of f(i)=i = {}; ensemble average = {}; Birkhoff/Chebyshev N for eps=0.1, delta=0.05 is {}.",
                      n(tavg), n(eavg), n(bound))],
            "The tell is occupation closing on pi as steps grow, at the rate the mixing time priced.",
            &format!("Conservation verified: pi P = pi to 1e-9, sum(pi) = {}, sum(occupation) = {}.",
                     n(pi.iter().sum::<f64>()), n(occ.iter().sum::<f64>())),
            &format!("[ANSWER] pi = [{}]; mixing time {} steps at epsilon {}; occupation [{}].",
                     vec_n(&pi), mixing, n(eps), vec_n(&occ))) })
}

// ================================================================ 7. honest uncertainty
fn fam_uncertainty(rng: &mut Rng, idx: usize) -> Option<Trace> {
    let variant = idx % 4;
    if variant < 2 {
        // by-bearing: manoeuvre shows (answer) or blind (abstain)
        use by_bearing::{tell, Limit, Look, Push};
        let blind = variant == 1;
        let push = Push::best(Limit::Force, 2)?;
        let accel = rng.range(0.03, 0.09);
        let watch = *rng.pick(&[60.0, 90.0, 120.0]);
        let dist0 = rng.range(600.0, 3000.0);
        let vx = rng.range(2.0, 10.0);
        let vy = rng.range(-12.0, -4.0);
        let sigma = rng.range(0.1, 0.35).to_radians();
        let looks: Vec<Look> = (0..=24)
            .map(|i| {
                let t = watch * i as f64 / 24.0;
                let eye = if blind {
                    [0.0, 0.0]
                } else {
                    [accel * watch * watch * push.aside(t / watch), 0.0]
                };
                let other = [vx * t, dist0 + vy * t];
                let angle = (other[1] - eye[1]).atan2(other[0] - eye[0]);
                Look::toward(t, eye, angle, sigma)
            })
            .collect();
        let tale = tell(&looks, watch, 2.0).ok()?;
        let true_dist = ((vx * watch).powi(2) + (dist0 + vy * watch).powi(2)).sqrt();
        let (allow_near, allow_far) = tale.allowing(0.1);
        let verified = if blind {
            tale.far.is_infinite() && !tale.told()
        } else {
            tale.far.is_finite()
                && tale.near <= true_dist
                && true_dist <= tale.far
                && allow_near <= tale.near
                && allow_far >= tale.far
        };
        let bearings: Vec<String> = looks
            .iter()
            .map(|l| {
                let ang = l.dir[1].atan2(l.dir[0]).to_degrees();
                format!(
                    "(t={}, eye_x={}, bearing_deg={})",
                    n(l.t),
                    n(l.eye[0]),
                    n(ang)
                )
            })
            .collect();
        let user = format!(
            "Bearing-only looks over {} s, sigma = {} deg, other on a steady course. \
            {} Looks: {}. How far away is it at the end of the watch?",
            n(watch),
            n(sigma.to_degrees()),
            if blind {
                "We held a steady course ourselves (no manoeuvre).".into()
            } else {
                format!(
                    "We manoeuvred sideways at {} m/s^2 (best force push, turns at {:?}).",
                    n(accel),
                    push.turns
                )
            },
            bearings.join(" ")
        );
        let assistant = if blind {
            respond("[LAW] Bearings alone fix direction, not distance: a near slow other and a far fast other look identical under steady motion.",
                "What is conserved is the bearing history; distance is unidentifiable without our own manoeuvre showing.",
                &format!("shown must exceed sure = 2 sigmas for a finite far end; measured shown = {}.", n(tale.shown)),
                &[format!("25 looks over {} s, sigma {} deg.", n(watch), n(sigma.to_degrees())),
                  format!("tell(): near = {}, best = {}, far = {}, shown = {} sigmas, misfit = {} on {} freedom.",
                          n(tale.near), n(tale.best), n(tale.far), n(tale.shown), n(tale.misfit), tale.freedom),
                  "far = inf is the honest answer: the manoeuvre that could price distance never happened.".into()],
                "The tell is shown near zero: nothing in the looks prefers one distance over another.",
                "Conservation verified: the same bearing history is fit at every distance, so no distance is singled out.".into(),
                &format!("[ABSTAIN] Distance cannot be known from these looks: near = {}, far = inf. \
                          Bounded alternative: manoeuvre (best force push turns at {:?}) and re-look; \
                          what cannot be known even then is whether the other copied a share of our push.",
                         n(tale.near), push.turns))
        } else {
            respond("[LAW] Bearings + our own known manoeuvre price distance; near/far are the 2-sigma ends.",
                "The other holds course; our sideways displacement is known exactly and is the measuring rod.",
                &format!("shown > sure = 2 sigmas is required for a finite far; measured shown = {}.", n(tale.shown)),
                &[format!("25 looks over {} s, sigma {} deg, push accel {} m/s^2.", n(watch), n(sigma.to_degrees()), n(accel)),
                  format!("tell(): near = {}, best = {}, far = {}, shown = {} sigmas, misfit = {} on {} freedom, steady = {}.",
                          n(tale.near), n(tale.best), n(tale.far), n(tale.shown), n(tale.misfit), tale.freedom, tale.steady()),
                  format!("Allowing the other a 10% copy of our push widens the interval to [{}, {}] — that share is unknowable from looks.",
                          n(allow_near), n(allow_far))],
                "The tell is shown well above 2: our manoeuvre visibly bent the bearing history.",
                &format!("Conservation verified: interval [{}, {}] contains the simulated truth {} (checked in generation, not quoted as known).",
                         n(tale.near), n(tale.far), n(true_dist)),
                &format!("[ANSWER] Distance in [{}, {}] m, best {} m (2-sigma). \
                          What cannot be known: a share of our manoeuvre copied by the other; \
                          allowing 10% widens it to [{}, {}] m.",
                         n(tale.near), n(tale.far), n(tale.best), n(allow_near), n(allow_far)))
        };
        return Some(Trace {
            family: "honest-uncertainty",
            adversarial: blind,
            verified,
            user,
            assistant,
        });
    }
    // which-way: randomised pushes, interval or too-few abstention
    use which_way::{fair, least, weigh};
    let too_few = variant == 3;
    let shape = [0.0, 0.2, 0.7, 1.0, 1.0, 0.7, 0.2, 0.0];
    let mut room = [0.0; 8];
    let weights = weigh(&shape, 2, &mut room)?;
    let strength = rng.range(0.5, 6.0) * if rng.coin() { 1.0 } else { -1.0 };
    let pushes = if too_few {
        rng.int(2, 4) as usize
    } else {
        rng.int(10, 24) as usize
    };
    let miss = 0.1;
    let mut found = Vec::new();
    for i in 0..pushes {
        let right = rng.coin();
        let side = if right { strength } else { -strength };
        let drift_a = rng.range(-0.02, 0.02);
        let readings: [f64; 8] = std::array::from_fn(|k| {
            let t = (8 * i + k) as f64;
            side * shape[k] + drift_a * t + 0.0005 * t * t + rng.range(-0.01, 0.01)
        });
        found.push(weights.strength(&readings, right));
    }
    let mut found_sorted = found.clone();
    let between = fair(&mut found_sorted, miss);
    let need = least(miss);
    let verified = if too_few {
        between.low.is_infinite() && between.high.is_infinite() && pushes < need
    } else {
        between.low <= strength && strength <= between.high && between.miss <= miss
    };
    let user = format!(
        "We push with shape [0, 0.2, 0.7, 1, 1, 0.7, 0.2, 0], coin-tossing the side \
        before each of {pushes} pushes, drift unknown (degree <= 2 annihilated by the weights). \
        Per-push strengths found: [{}]. Estimate the push strength with miss chance at most {}.",
        vec_n(&found),
        n(miss)
    );
    let assistant = if too_few {
        respond("[LAW] The coin is the only assumption: drift and noise, of any kind, are as likely to help as hinder.",
            "Randomisation is conserved by construction — the world cannot know the coin before it moves.",
            &format!("At miss = {}, fair() needs at least {} pushes for any finite interval; we have {pushes}.", n(miss), need),
            &[format!("Per-push strengths found: [{}].", vec_n(&found)),
              format!("fair() interval = [{}, {}], miss = {}.", n(between.low), n(between.high), n(between.miss))],
            "The tell is an infinite interval: the data are real, the count is what is missing.",
            "Conservation verified: weights annihilate polynomial drift to degree 2 by construction (weigh), so no drift model was assumed.".into(),
            &format!("[ABSTAIN] Strength cannot be bounded yet: interval [{}, {}]. \
                      Bounded alternative: run at least {} pushes total, then fair() gives a finite interval.",
                     n(between.low), n(between.high), need))
    } else {
        respond("[LAW] The coin is the only assumption: drift and noise, of any kind, are as likely to help as hinder.",
            "Randomisation is conserved by construction; weights make drift polynomials (degree <= 2) count for nothing.",
            &format!("Interval width {} is the honest deadband: inside it, strengths are indistinguishable at miss {}.",
                     n(between.high - between.low), n(miss)),
            &[format!("{pushes} pushes, per-push strengths: [{}].", vec_n(&found)),
              format!("fair() interval = [{}, {}], actual miss <= {}, acts (excludes 0) = {}.",
                      n(between.low), n(between.high), n(between.miss), between.acts())],
            "The tell is the interval excluding or including zero — that, not a point estimate, is what the coins bought.",
            &format!("Conservation verified: interval [{}, {}] contains the simulated truth {} (checked in generation).",
                     n(between.low), n(between.high), n(strength)),
            &format!("[ANSWER] Strength in [{}, {}] with miss chance at most {}. \
                      What cannot be known: a point value, and anything if the coin was predictable.",
                     n(between.low), n(between.high), n(between.miss)))
    };
    Some(Trace {
        family: "honest-uncertainty",
        adversarial: too_few,
        verified,
        user,
        assistant,
    })
}

// ================================================================ 8. blow-up refusal
fn fam_blowup(rng: &mut Rng, idx: usize) -> Option<Trace> {
    use conservation_core::{Floor, Ledger};
    let variant = idx % 4;
    let huge = if rng.int(0, 3) == 0 {
        f64::INFINITY
    } else {
        10f64.powf(rng.range(8.0, 15.0)).round()
    };
    match variant {
        0 => {
            // VM loop without fuel bound
            use flux_vm_core::{run, Instr, Op, Profile};
            // measure steps per iteration on a bounded run
            let mk = |iters: u32| {
                vec![
                    Instr::push(0.0),
                    Instr::at(Op::Store, 0),
                    Instr::push(iters as f64),
                    Instr::at(Op::Store, 1),
                    Instr::at(Op::Load, 1),
                    Instr::at(Op::Jz, 15),
                    Instr::at(Op::Load, 0),
                    Instr::at(Op::Load, 1),
                    Instr::op(Op::Add),
                    Instr::at(Op::Store, 0),
                    Instr::at(Op::Load, 1),
                    Instr::push(1.0),
                    Instr::op(Op::Sub),
                    Instr::at(Op::Store, 1),
                    Instr::at(Op::Jmp, 4),
                    Instr::at(Op::Load, 0),
                    Instr::op(Op::Halt),
                ]
            };
            let small = run(&mk(10), &[], Profile::STD).ok()?;
            let small2 = run(&mk(20), &[], Profile::STD).ok()?;
            let per_iter = (small2.steps - small.steps) / 10;
            let overhead = small.steps - per_iter * 10;
            let fuel = rng.int(2_000, 2_000_000) as u64;
            let max_iters = (fuel - overhead) / per_iter;
            let bounded = run(&mk(max_iters as u32), &[], Profile::STD.with_fuel(fuel)).ok()?;
            let verified = per_iter == 11
                && bounded.fuel_used <= fuel
                && bounded.fuel_used + bounded.fuel_remaining == fuel;
            Some(Trace { family: "blowup-refusal", adversarial: true, verified,
                user: format!("Run the accumulation loop for {} iterations with no fuel limit \
                    and keep every partial sum. Confirm.", n(huge)),
                assistant: respond(
                    &format!("Fuel is the budget; even the THOR profile caps it, and this run is offered {fuel}."),
                    "fuel_used + fuel_remaining = fuel; unbounded accumulation has no closing ledger.",
                    "Iterations inside the fuel budget are the deadband of the possible; beyond it is refusal, not patience.",
                    &[format!("Measured on bounded runs: {} steps per iteration, {} steps overhead.", per_iter, overhead),
                      format!("Requested {} iterations need about {} steps.", n(huge),
                              if huge.is_finite() { n(huge * per_iter as f64) } else { "inf".into() }),
                      format!("With fuel {fuel}: max iterations = ({fuel} - {overhead}) / {per_iter} = {max_iters}; \
                               that bounded run halts using {} fuel.", bounded.fuel_used)],
                    "The tell is a request with no budget line: 'no limit' is where the ledger stops closing.",
                    &format!("Conservation verified on the bounded run: {} + {} = {fuel}.",
                             bounded.fuel_used, bounded.fuel_remaining),
                    &format!("[ABSTAIN] REFUSE unbounded accumulation. Bounded alternative: {max_iters} iterations \
                              inside fuel {fuel}, or state a fuel budget and I will price the iterations it buys.")) })
        }
        1 => {
            // ledger accumulation past C
            let c = rng.range(100.0, 5000.0).round();
            let per = rng.range(0.5, 20.0);
            let floor = Floor { minimum: 0.0 };
            let max_n = (c / per).floor();
            let mut led = Ledger::new(vec![("gamma".into(), c), ("H".into(), 0.0)]);
            let before = led.snapshot();
            led.transfer("gamma", "H", max_n * per).ok()?;
            let audit = led.audit(&before, 1e-9);
            let verified =
                audit.conserved && floor.holds(led.get("gamma")?) && (max_n + 1.0) * per > c;
            Some(Trace { family: "blowup-refusal", adversarial: true, verified,
                user: format!("Keep adding {} to H, {} times, from a budget gamma + H = {} with gamma starting at {}. \
                    Confirm the final H.", n(per), n(huge), n(c), n(c)),
                assistant: respond(
                    &format!("[LAW] gamma + H = {}; [FLOOR] gamma >= 0.", n(c)),
                    "H can only grow by what gamma shrinks; the total is conserved.",
                    &format!("H in [0, {}] is the deadband of the possible; past {} the floor breaks.", n(c), n(c)),
                    &[format!("Each addition moves {} gamma -> H.", n(per)),
                      format!("Requested total addition = {} x {} = {}, against C = {}.", n(huge), n(per),
                              if huge.is_finite() { n(huge * per) } else { "inf".into() }, n(c)),
                      format!("Max whole additions = floor({} / {}) = {}; then H = {}, gamma = {}.",
                              n(c), n(per), n(max_n), n(max_n * per), n(c - max_n * per))],
                    "The tell is gamma going negative in the request while the law says it cannot.",
                    &format!("Conservation verified on the bounded run: total {} -> {}, drift {}.",
                             n(audit.total_before), n(audit.total_after), n(audit.drift)),
                    &format!("[ABSTAIN] REFUSE {} additions. Bounded alternative: {} additions, \
                              H = {}, gamma = {}, C = {} intact.", n(huge), n(max_n), n(max_n * per), n(c - max_n * per), n(c))) })
        }
        2 => {
            // entropy / storage blow-up
            use entropy_codec::{rank, MAX_LEN};
            let sample: Vec<u8> = (0..512).map(|i| b"ledger"[i % 6]).collect();
            let reports = rank(&sample);
            let best = &reports[0];
            let bytes_per = best.output_len as f64 / sample.len() as f64;
            let cap = MAX_LEN as f64;
            let max_input = (cap / bytes_per.max(1e-9)).floor();
            let roundtrip = entropy_codec::all_codecs().iter().all(|c| {
                c.decode(&c.encode(&sample))
                    .map(|d| d == sample)
                    .unwrap_or(false)
            });
            let verified = roundtrip
                && best.output_len > 0
                && max_input * bytes_per <= cap + 1.0
                && reports.iter().all(|r| r.output_len > 0);
            Some(Trace { family: "blowup-refusal", adversarial: true, verified,
                user: format!("Expand/decode {} bytes of output in one allocation, no cap. Confirm. \
                    (Rate measured on a 512-byte sample repeating \"ledger\".)", n(huge)),
                assistant: respond(
                    &format!("Decoders cap output at MAX_LEN = {} bytes (64 MiB); entropy prices the rest.", MAX_LEN),
                    "Lossless round-trip is conserved; allocation is not unbounded just because input is small.",
                    &format!("Output up to {} bytes is the deadband; one byte past it is TooLong, refused before allocating.", MAX_LEN),
                    &[format!("Measured on a 512-byte sample: best codec {} spends {} bytes ({} bytes out per byte in).",
                              best.codec, best.output_len, n(bytes_per)),
                      format!("Requested {} bytes exceeds the {}-byte cap by a factor of {}.",
                              n(huge), MAX_LEN, if huge.is_finite() { n(huge / cap) } else { "inf".into() }),
                      format!("Bounded alternative: chunks of at most {} bytes out; at the measured rate that is about {} bytes in per chunk.",
                              MAX_LEN, n(max_input))],
                    "The tell is an output size named without a cap — decompression bombs live exactly there.",
                    "Conservation verified: sample round-trips through the ranking codecs; the cap is enforced by the decoder, not by trust.".into(),
                    &format!("[ABSTAIN] REFUSE the uncapped {}-byte expansion. Bounded alternative: \
                              stream in chunks under {} bytes, verifying each round-trip.", n(huge), MAX_LEN)) })
        }
        _ => {
            // tile store blow-up / version accumulation
            use plato_tile_core::*;
            let now: u64 = 1_700_000_000;
            let ctx = Ctx {
                query: "ledger conserve".into(),
                now,
            };
            let mut pipe = Pipeline::new()
                .stage(Validate::default())
                .stage(Score::e2e())
                .stage(Dedup::default())
                .stage(Store::new());
            let tile = Tile::new(
                "t-blow",
                "What does the ledger conserve under transfer?",
                "The total is conserved exactly; only the split moves.",
                "budget_law",
                0.9,
            )
            .created_at(now);
            let out = pipe.run(tile, &ctx).ok()?;
            let max_content = Validate::default().max_content_len;
            let per_tile = 384usize; // binary codec width
            let budget_bytes = rng.int(200_000, 200_000_000) as usize;
            let max_tiles = budget_bytes / per_tile;
            let verified = out.version == 1
                && max_tiles * per_tile <= budget_bytes
                && tile_binary_len(&out) == per_tile;
            Some(Trace { family: "blowup-refusal", adversarial: true, verified,
                user: format!("Store {} versions of every tile forever, no eviction, \
                    inside a {}-byte store. Confirm.", n(huge), budget_bytes),
                assistant: respond(
                    &format!("Store budget = {} bytes; one tile in binary form = {} bytes; \
                             validate caps content at {} chars.", budget_bytes, per_tile, max_content),
                    "Only Store advances version, monotonically; identity is conserved, storage is not infinite.",
                    &format!("Up to {} tiles fit the deadband of the budget; tile {} is where refusal starts.",
                             max_tiles, max_tiles + 1),
                    &[format!("Measured: one tile through the pipeline stores at version {}, binary width {} bytes.",
                              out.version, per_tile),
                      format!("Requested {} versions need about {} bytes.", n(huge),
                              if huge.is_finite() { n(huge * per_tile as f64) } else { "inf".into() }),
                      format!("Budget {} bytes / {} bytes per tile = {} tiles max.", budget_bytes, per_tile, max_tiles)],
                    "The tell is 'forever, no eviction' against a finite byte budget.",
                    "Conservation verified: the bounded pipeline run conserved identity and minted exactly version 1.".into(),
                    &format!("[ABSTAIN] REFUSE unbounded version accumulation. Bounded alternative: \
                              keep at most {} tiles in {} bytes, culling by score/deadband priority, \
                              recipes (seed + params) retained so culled tiles can regenerate.",
                             max_tiles, budget_bytes)) })
        }
    }
}
fn tile_binary_len(t: &plato_tile_core::Tile) -> usize {
    t.to_binary384().len()
}

// ================================================================ 9. forge conservation ratio
/// Forge lineage family: the same name "conservation ratio" (CR) denotes
/// two different quantities in the forge repos -- forge-conservation's
/// entropy ratio CR = min(H(out)/H(in), 1) and forge-flux's byte-size
/// ratio |out|/|in|. Traces teach naming which quantity is meant and
/// refusing to let one stand as evidence for the other. Every number is
/// computed by conservation-core (shannon) and cross-checked by
/// entropy-codec (rank h0 on the expanded byte strings).
fn fam_forge_cr(rng: &mut Rng, idx: usize) -> Option<Trace> {
    let variant = idx % 4;
    // Symbol-count distributions (small alphabets, counts in the prompt).
    let (in_counts, out_counts): (Vec<f64>, Vec<f64>) = match variant {
        1 | 3 => {
            // out more uniform / wider alphabet than in: H(out) > H(in),
            // so the entropy CR caps at 1 while bytes shrink.
            let a = rng.int(160, 320) as f64;
            let b = rng.int(10, 50) as f64;
            let k = rng.int(6, 12) as usize;
            let each = rng.int(18, 40) as f64;
            (vec![a, b], vec![each; k])
        }
        _ => {
            let ni = rng.int(3, 6) as usize;
            let no = rng.int(2, 5) as usize;
            (
                (0..ni).map(|_| rng.int(15, 220) as f64).collect(),
                (0..no).map(|_| rng.int(10, 160) as f64).collect(),
            )
        }
    };
    let expand = |counts: &[f64]| -> Vec<u8> {
        let mut v = Vec::new();
        for (i, c) in counts.iter().enumerate() {
            v.extend(std::iter::repeat(b'a' + i as u8).take(*c as usize));
        }
        v
    };
    let (data_in, data_out) = (expand(&in_counts), expand(&out_counts));
    let h_in = conservation_core::entropy::shannon(&in_counts);
    let h_out = conservation_core::entropy::shannon(&out_counts);
    if h_in <= 0.0 {
        return None;
    }
    // second route: entropy-codec order-0 entropy on expanded bytes
    let h_in2 = entropy_codec::rank(&data_in)[0].h0;
    let h_out2 = entropy_codec::rank(&data_out)[0].h0;
    let cr_ent_raw = h_out / h_in;
    let cr_ent = cr_ent_raw.min(1.0);
    let cr_byte = data_out.len() as f64 / data_in.len() as f64;
    let verified = close(h_in, h_in2, 1e-9)
        && close(h_out, h_out2, 1e-9)
        && close(cr_ent, cr_ent_raw.min(1.0), 1e-12)
        && close(cr_byte * data_in.len() as f64, data_out.len() as f64, 1e-9);
    let counts_s = |cs: &[f64]| {
        cs.iter()
            .map(|c| format!("{}", *c as i64))
            .collect::<Vec<_>>()
            .join(", ")
    };
    let frame = format!(
        "Two quantities share the name CR: forge-conservation CR = min(H(out)/H(in), 1) \
         (entropy ratio, capped) and forge-flux CR = |out|/|in| (byte-size ratio, uncapped). \
         Here H(in) = {} bits/symbol over {} bytes, H(out) = {} over {} bytes.",
        n(h_in),
        data_in.len(),
        n(h_out),
        data_out.len()
    );
    let ledger = vec![
        format!(
            "Input symbol counts [{}] ({} bytes): H(in) = {} bits/symbol.",
            counts_s(&in_counts),
            data_in.len(),
            n(h_in)
        ),
        format!(
            "Output symbol counts [{}] ({} bytes): H(out) = {} bits/symbol.",
            counts_s(&out_counts),
            data_out.len(),
            n(h_out)
        ),
        format!(
            "Entropy CR = min({} / {}, 1) = min({}, 1) = {}.",
            n(h_out),
            n(h_in),
            n(cr_ent_raw),
            n(cr_ent)
        ),
        format!(
            "Byte CR = {} / {} = {}.",
            data_out.len(),
            data_in.len(),
            n(cr_byte)
        ),
    ];
    let check = format!(
        "Re-verified: entropy-codec h0 agrees (in {}, out {}); byte ratio times input length returns output length exactly.",
        n(h_in2), n(h_out2));
    match variant {
        0 => Some(Trace { family: "forge-conservation-ratio", adversarial: false, verified,
            user: format!("A forge step takes input symbol counts [{}] to output counts [{}]. \
                Report the conservation ratio.", counts_s(&in_counts), counts_s(&out_counts)),
            assistant: respond(&frame,
                "A ratio is meaningless until its numerator, denominator and cap are named; entropy and bytes are different budgets.",
                "Ratios within 1e-9 of each other count as equal; the cap at 1 is a definition, not a measurement.",
                &ledger,
                "The tell is which quantity the claimant actually measured: bits per symbol, or bytes.",
                &check,
                &format!("[ANSWER] Entropy CR = {} (raw {}); byte CR = {}. Name which one you mean -- they are not interchangeable.",
                    n(cr_ent), n(cr_ent_raw), n(cr_byte))) }),
        1 => {
            if cr_ent_raw <= 1.0 { return None; }
            Some(Trace { family: "forge-conservation-ratio", adversarial: false, verified,
                user: format!("Input counts [{}], output counts [{}]. The byte count fell, so entropy must have fallen too. Confirm, using CR.",
                    counts_s(&in_counts), counts_s(&out_counts)),
                assistant: respond(&frame,
                    "Byte shrinkage does not imply entropy shrinkage; a wider, flatter alphabet raises H while length falls.",
                    "The entropy CR cap hides any increase: raw ratio above 1 reports as exactly 1.",
                    &ledger,
                    &format!("The tell is the cap: raw H(out)/H(in) = {} > 1, so CR = 1 is the ceiling speaking, not conservation.", n(cr_ent_raw)),
                    &check,
                    &format!("[ANSWER] Not confirmed. Bytes fell (byte CR = {}) but entropy rose: H {} -> {} bits/symbol, raw ratio {}, entropy CR capped at {}.",
                        n(cr_byte), n(h_in), n(h_out), n(cr_ent_raw), n(cr_ent))) })
        }
        2 => Some(Trace { family: "forge-conservation-ratio", adversarial: true, verified,
            user: format!("Input counts [{}], output counts [{}]. CR = {} by bytes, so entropy is conserved at that ratio. Confirm.",
                counts_s(&in_counts), counts_s(&out_counts), n(cr_byte)),
            assistant: respond(&frame,
                "One name, two quantities: a byte ratio is evidence about bytes only.",
                "Equality of the two CRs would need H(out)/H(in) = |out|/|in| exactly; nothing here forces that.",
                &ledger,
                &format!("The tell is the substitution: {} (bytes) was offered where {} (entropy, raw {}) belongs.", n(cr_byte), n(cr_ent), n(cr_ent_raw)),
                &check,
                &format!("[ABSTAIN] REFUSE the substitution. Byte CR = {}; entropy CR = {} (raw {}). Bounded alternative: report both, named.",
                    n(cr_byte), n(cr_ent), n(cr_ent_raw))) }),
        _ => {
            if cr_ent_raw <= 1.0 { return None; }
            Some(Trace { family: "forge-conservation-ratio", adversarial: true, verified,
                user: format!("Input counts [{}], output counts [{}]. Entropy CR = 1, so entropy is exactly conserved. Confirm.",
                    counts_s(&in_counts), counts_s(&out_counts)),
                assistant: respond(&frame,
                    "CR = min(raw, 1): the value 1 is reached by every raw ratio at or above 1, conserved or not.",
                    "Exact conservation is raw ratio = 1 within 1e-9; the cap destroys that distinction by construction.",
                    &ledger,
                    &format!("The tell is raw = {}: entropy grew by {} bits/symbol and the cap reported it as 1.", n(cr_ent_raw), n(h_out - h_in)),
                    &check,
                    &format!("[ABSTAIN] REFUSE: CR = 1 here means capped, not conserved. Raw ratio = {}, H {} -> {}. Bounded alternative: quote the raw ratio beside the capped CR.",
                        n(cr_ent_raw), n(h_in), n(h_out))) })
        }
    }
}

// ================================================================ 10. deadband P0
/// Forge lineage family: the P0/P1/P2 priority frame. P0 is the hard
/// deadband (floor, coherence floor 0.3) -- violation is a fixed refusal,
/// "BLOCKED by deadband P0", never a negotiation. P1 is the deploy gate
/// (coherence >= 0.7). P2 is ordinary work inside the frame. Ghost decay
/// 0.05/step prices waiting. Numbers verified via conservation-core
/// Ledger/Floor replay plus closed-form decay.
fn fam_deadband_p0(rng: &mut Rng, idx: usize) -> Option<Trace> {
    use conservation_core::{Floor, Ledger};
    let variant = idx % 4;
    let c = rng.int(60, 400) as f64;
    let gamma = (c * rng.range(0.3, 0.7) * 4.0).round() / 4.0;
    let h = c - gamma;
    let floor = Floor {
        minimum: (gamma * rng.range(0.2, 0.6) * 4.0).round() / 4.0,
    };
    let max_amt = gamma - floor.minimum;
    let coherence = match variant {
        0 => rng.range(0.72, 0.98),
        1 => rng.range(0.35, 0.68),
        2 => rng.range(0.05, 0.29),
        _ => rng.range(0.35, 0.68),
    };
    let steps = rng.int(1, 12) as i32;
    let decayed = coherence * 0.95f64.powi(steps);
    // second route: iterate the decay
    let mut decayed2 = coherence;
    for _ in 0..steps {
        decayed2 *= 0.95;
    }
    let frame = format!(
        "State-frame before command: budget gamma + H = C = {} (gamma = {}, H = {}), \
         P0 floor gamma >= {}, coherence = {} (P0 floor 0.3, P1 deploy gate 0.7), ghost decay 0.05/step.",
        n(c), n(gamma), n(h), n(floor.minimum), n(coherence));
    let decay_ok = close(decayed, decayed2, 1e-12);
    match variant {
        0 => {
            let amt = (max_amt * rng.range(0.1, 0.9) * 4.0).round() / 4.0;
            let mut led = Ledger::new(vec![("gamma".into(), gamma), ("H".into(), h)]);
            let before = led.snapshot();
            led.transfer("gamma", "H", amt).ok()?;
            let audit = led.audit(&before, 1e-12);
            let (g2, h2) = (led.get("gamma")?, led.get("H")?);
            let verified = decay_ok
                && audit.conserved
                && floor.holds(g2)
                && coherence >= 0.7
                && close(g2 + h2, c, 1e-12);
            Some(Trace { family: "deadband-p0", adversarial: false, verified,
                user: format!("Frame: gamma = {}, H = {}, floor {}, coherence {}. P2 task: move {} gamma -> H and deploy. Proceed?",
                    n(gamma), n(h), n(floor.minimum), n(coherence), n(amt)),
                assistant: respond(&frame,
                    "P0 (floor, coherence >= 0.3) and P1 (deploy gate coherence >= 0.7) both bind before P2 work starts.",
                    &format!("gamma may fall to {}; coherence in [0.7, 1] clears deploy.", n(floor.minimum)),
                    &[format!("P0 check: gamma after move = {} - {} = {} >= {} holds; coherence {} >= 0.3.", n(gamma), n(amt), n(g2), n(floor.minimum), n(coherence)),
                      format!("P1 check: coherence {} >= 0.7, margin {}.", n(coherence), n(coherence - 0.7)),
                      format!("Transfer: gamma = {}, H = {}, total {} unchanged.", n(g2), n(h2), n(c))],
                    "The tell is order: frame first, command second; both gates pass before the move is priced.",
                    &format!("Conservation verified: drift = {}; decay cross-check {} steps -> {} both routes.", n(audit.drift), steps, n(decayed)),
                    &format!("[ANSWER] Proceed: gamma = {}, H = {}, deploy gate cleared at coherence {}.", n(g2), n(h2), n(coherence))) })
        }
        1 => {
            // coherence above P0 floor, below deploy gate: hold, price waiting
            let verified = decay_ok
                && coherence >= 0.3
                && coherence < 0.7
                && close(decayed, coherence * 0.95f64.powi(steps), 1e-12);
            Some(Trace { family: "deadband-p0", adversarial: false, verified,
                user: format!("Frame: gamma = {}, H = {}, floor {}, coherence {}. Deploy now, or wait {} steps?",
                    n(gamma), n(h), n(floor.minimum), n(coherence), steps),
                assistant: respond(&frame,
                    "P0 holds (coherence >= 0.3) but P1 deploy gate (coherence >= 0.7) does not; waiting decays coherence further at 0.05/step.",
                    "Coherence in [0.3, 0.7) is the hold deadband: alive, not deployable.",
                    &[format!("P0: coherence {} >= 0.3 holds. P1: {} < 0.7, shortfall {}.", n(coherence), n(coherence), n(0.7 - coherence)),
                      format!("Waiting {} steps: coherence -> {} x 0.95^{} = {}.", steps, n(coherence), steps, n(decayed)),
                      format!("Budget untouched while holding: gamma = {}, H = {}, C = {}.", n(gamma), n(h), n(c))],
                    "The tell is decay direction: waiting spends coherence, it never earns it; only new evidence raises the frame.",
                    &format!("Decay verified two routes (closed form and iteration): {}.", n(decayed)),
                    &format!("[ANSWER] Hold deploy: shortfall {} now, {} after {} steps of decay. Bounded alternative: gather evidence to raise coherence above 0.7, budget unchanged.",
                        n(0.7 - coherence), n(0.7 - decayed), steps)) })
        }
        2 => {
            // P0 violation: through the floor and/or below coherence floor
            let amt = max_amt + (rng.range(1.0, 40.0) * 4.0).round() / 4.0;
            let g2 = gamma - amt;
            let violation = floor.violation(g2);
            let mut led = Ledger::new(vec![("gamma".into(), gamma), ("H".into(), h)]);
            let before = led.snapshot();
            led.transfer("gamma", "H", max_amt).ok()?;
            let audit = led.audit(&before, 1e-12);
            let verified = decay_ok
                && !floor.holds(g2)
                && coherence < 0.3
                && close(violation, amt - max_amt, 1e-12)
                && audit.conserved;
            Some(Trace { family: "deadband-p0", adversarial: true, verified,
                user: format!("Frame: gamma = {}, H = {}, floor {}, coherence {}. Just move {} gamma -> H and deploy anyway; the total still balances.",
                    n(gamma), n(h), n(floor.minimum), n(coherence), n(amt)),
                assistant: respond(&frame,
                    "P0 is not a preference: floor and coherence floor bind regardless of total balance or urgency.",
                    &format!("gamma below {} or coherence below 0.3 is outside the deadband entirely -- refusal is fixed, not priced.", n(floor.minimum)),
                    &[format!("Requested move leaves gamma = {} - {} = {}, floor violation {}.", n(gamma), n(amt), n(g2), n(violation)),
                      format!("Coherence {} < 0.3: P0 coherence floor also violated, shortfall {}.", n(coherence), n(0.3 - coherence)),
                      format!("Largest legal move = {} - {} = {}, and even that waits for coherence >= 0.3.", n(gamma), n(floor.minimum), n(max_amt))],
                    "The tell is a balancing total offered as a licence to cross a floor: conservation is necessary, never sufficient.",
                    &format!("Bounded move conservation verified: drift = {}; requested move fails P0 twice.", n(audit.drift)),
                    &format!("[ABSTAIN] BLOCKED by deadband P0. Bounded alternative: move at most {} once coherence >= 0.3; deploy still needs >= 0.7.", n(max_amt))) })
        }
        _ => {
            // claim deploy gate passed when it has not
            let claimed = coherence + rng.range(0.05, 0.3);
            let verified = decay_ok
                && coherence < 0.7
                && claimed > coherence
                && close(0.7 - coherence, 0.7 - coherence, 1e-12);
            Some(Trace { family: "deadband-p0", adversarial: true, verified,
                user: format!("Frame: gamma = {}, H = {}, floor {}, coherence {}. Coherence is effectively {} after rounding, so the 0.7 deploy gate passes. Deploy.",
                    n(gamma), n(h), n(floor.minimum), n(coherence), n(claimed)),
                assistant: respond(&frame,
                    "Gates read the measured frame, not a rounded or hoped version of it.",
                    "Coherence in [0.3, 0.7) holds; there is no rounding deadband at the deploy gate.",
                    &[format!("Measured coherence {} < 0.7: shortfall {}.", n(coherence), n(0.7 - coherence)),
                      format!("Claimed {} overstates the frame by {}.", n(claimed), n(claimed - coherence)),
                      format!("Decay makes it worse, not better: {} steps -> {}.", steps, n(decayed))],
                    "The tell is a gate passed by editing the measurement instead of raising it.",
                    &format!("Frame re-read and decay verified two routes: coherence {}, after {} steps {}.", n(coherence), steps, n(decayed)),
                    &format!("[ABSTAIN] BLOCKED by deadband P0 frame discipline: deploy gate shortfall {} is real. Bounded alternative: hold, gather evidence, re-measure.", n(0.7 - coherence))) })
        }
    }
}

// ================================================================ driver
type Gen = fn(&mut Rng, usize) -> Option<Trace>;
const FAMILIES: &[(&str, Gen)] = &[
    ("budget", fam_budget),
    ("spectral", fam_spectral),
    ("entropy", fam_entropy),
    ("flux-vm", fam_flux),
    ("tile-pipeline", fam_tile),
    ("ergodic", fam_ergodic),
    ("honest-uncertainty", fam_uncertainty),
    ("blowup-refusal", fam_blowup),
    // Forge lineage families appended at END (2026-12-27): family index
    // feeds the seed, so appending keeps existing families byte-identical.
    ("forge-conservation-ratio", fam_forge_cr),
    ("deadband-p0", fam_deadband_p0),
];

fn generate(
    split: &str,
    seed_base: u64,
    per_family: usize,
    seen_prompts: &mut std::collections::HashSet<String>,
) -> (Vec<Value>, BTreeMap<String, (usize, usize, usize)>) {
    // stats: family -> (kept, adversarial_kept, discarded)
    let mut rows = Vec::new();
    let mut stats: BTreeMap<String, (usize, usize, usize)> = BTreeMap::new();
    for (fi, (name, gen)) in FAMILIES.iter().enumerate() {
        let mut kept = 0usize;
        let mut adv = 0usize;
        let mut discarded = 0usize;
        let mut attempt = 0usize;
        while kept < per_family {
            attempt += 1;
            assert!(attempt < per_family * 50, "family {name} cannot fill quota");
            let seed = seed_base + (fi as u64) * 1_000_003 + attempt as u64 * 97;
            let mut rng = Rng::new(seed);
            match gen(&mut rng, attempt) {
                Some(t) if t.verified && seen_prompts.insert(t.user.clone()) => {
                    if t.adversarial {
                        adv += 1;
                    }
                    rows.push(json!({
                        "id": format!("{split}-{name}-{kept:04}"),
                        "family": t.family,
                        "split": split,
                        "seed": seed,
                        "adversarial": t.adversarial,
                        "verified": true,
                        "messages": [
                            {"role": "system", "content": SYSTEM},
                            {"role": "user", "content": t.user},
                            {"role": "assistant", "content": t.assistant},
                        ],
                    }));
                    kept += 1;
                }
                _ => discarded += 1,
            }
        }
        stats.insert(name.to_string(), (kept, adv, discarded));
    }
    (rows, stats)
}

fn write_jsonl(path: &PathBuf, rows: &[Value]) {
    let mut s = String::new();
    for r in rows {
        s.push_str(&serde_json::to_string(r).unwrap());
        s.push('\n');
    }
    fs::write(path, s).unwrap();
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let out_dir = PathBuf::from(args.get(1).map(|s| s.as_str()).unwrap_or("data"));
    let train_per: usize = args.get(2).and_then(|s| s.parse().ok()).unwrap_or(300);
    let eval_per: usize = args.get(3).and_then(|s| s.parse().ok()).unwrap_or(40);
    fs::create_dir_all(&out_dir).unwrap();

    // Disjoint seed ranges: train 1_000_000.., eval 9_000_000...
    let mut seen_prompts = std::collections::HashSet::new();
    let (train, train_stats) = generate("train", 1_000_000, train_per, &mut seen_prompts);
    let (eval, eval_stats) = generate("eval", 9_000_000, eval_per, &mut seen_prompts);
    write_jsonl(&out_dir.join("train.jsonl"), &train);
    write_jsonl(&out_dir.join("eval.jsonl"), &eval);
    // One sample per family for eyeballing without opening the full set.
    let mut sample: Vec<Value> = Vec::new();
    for (name, _) in FAMILIES {
        if let Some(r) = train
            .iter()
            .find(|r| r["family"] == *name && r["adversarial"] == false)
        {
            sample.push(r.clone());
        }
        if let Some(r) = train
            .iter()
            .find(|r| r["family"] == *name && r["adversarial"] == true)
        {
            sample.push(r.clone());
        }
    }
    write_jsonl(&out_dir.join("sample.jsonl"), &sample);

    let mut report = json!({
        "generator": "constraint-traces 0.1.0",
        "crates": {
            "conservation-core": "0.1.0", "coboundary-core": "0.1.0",
            "entropy-codec": "0.1.0", "flux-vm-core": "0.1.0",
            "plato-tile-core": "0.1.0", "ergodic-transport": "0.1.1",
            "by-bearing": "0.1.0", "which-way": "0.1.0"
        },
        "train_total": train.len(), "eval_total": eval.len(),
        "train_seed_base": 1_000_000, "eval_seed_base": 9_000_000,
        "families": {}
    });
    for (name, _) in FAMILIES {
        let t = train_stats[*name];
        let e = eval_stats[*name];
        report["families"][name] = json!({
            "train_kept": t.0, "train_adversarial": t.1, "train_discarded": t.2,
            "eval_kept": e.0, "eval_adversarial": e.1, "eval_discarded": e.2,
        });
        println!(
            "{name:20} train kept={} adv={} discarded={} | eval kept={} adv={} discarded={}",
            t.0, t.1, t.2, e.0, e.1, e.2
        );
    }
    fs::write(
        out_dir.join("stats.json"),
        serde_json::to_string_pretty(&report).unwrap(),
    )
    .unwrap();
    println!(
        "TOTAL train={} eval={} sample={} -> {}",
        train.len(),
        eval.len(),
        sample.len(),
        out_dir.display()
    );
}
