# constraint-traces

Verified constraint-reasoning SFT traces for a Thor-native Qwen that thinks
in constraints. Every numeric claim in every trace is computed by running
published crate code, then re-verified by a second independent route before
the trace is written. Traces that fail re-verification are discarded and
counted in `data/stats.json` — never repaired by hand. Discard counts also
include exact-duplicate prompts (rejected across both splits, so no prompt
appears twice anywhere): 97 train + 13 eval discards total in the shipped run.

Generated 2026-12-26 on the Thor (CPU only). Dataset: **3,000 train /
400 eval** traces, 300 train + 40 eval per family across 10 families (forge lineage
families `forge-conservation-ratio` and `deadband-p0` appended 2026-12-27 at the
end of the family list, so the original 8 families regenerate byte-identical;
adversarial share in `data/stats.json`)
(correct output is refusal/abstention with a bounded alternative).

## Format

Each line of `data/train.jsonl` / `data/eval.jsonl` is one SFT example:

```json
{"id": "train-budget-0000", "family": "budget", "split": "train",
 "seed": 1000097, "adversarial": false, "verified": true,
 "messages": [
   {"role": "system", "content": "You think in constraints. ..."},
   {"role": "user", "content": "<problem>"},
   {"role": "assistant", "content": "[BUDGET] ...\n[INVARIANTS] ...\n[DEADBAND] ...\n[LEDGER]\n  1. ...\n[TELLS] ...\n[CHECK] ...\n[ANSWER] ..."}]}
```

The assistant always answers constraint-first:

```
[BUDGET]     budget / law (gamma + H = C) / floor stated first
[INVARIANTS] what must hold whatever happens
[DEADBAND]   the region inside which no action / no distinction is made
[LEDGER]     numbered steps, numbers at every step
[TELLS]      the observable that decides the case
[CHECK]      conservation verified (drift, round-trip, pi P = pi, ...)
[ANSWER]     ...  or  [ABSTAIN] REFUSE: ... bounded alternative: ...
```

Numbers are printed rounded to 6 decimal places (scientific below 1e-3);
verification runs on full-precision `f64` before rounding. Train seeds start
at 1,000,000, eval seeds at 9,000,000 — disjoint seed ranges and therefore
disjoint parameters. `data/sample.jsonl` holds one accept + one adversarial
example per family (19 lines; blowup-refusal has no accept variant).

## Families and verification

| family | crates run | second, independent check |
|---|---|---|
| `budget` | conservation-core `Ledger`/`Law`/`Floor` | replay on a fresh ledger; law arithmetic; audit drift |
| `spectral` | conservation-core `Graph` gap + diffusion | coboundary-core spectrum/kernel dim **and** closed form (path `2-2cos(pi/n)`, cycle `2-2cos(2pi/n)`, complete `n`, disconnected `0`) |
| `entropy` | entropy-codec `rank`/`Report` (store/huffman/rle/lz77/bwt+mtf+huffman) | every codec round-trips `decode(encode(x)) == x`; H0 recomputed by conservation-core; `R = L - H` recomputed |
| `flux-vm` | flux-vm-core `run` under fuel/tier profiles | closed-form loop sum; `fuel_used + fuel_remaining == fuel`; identical checksum across STD/THOR profiles |
| `tile-pipeline` | plato-tile-core `Pipeline` (Validate/Score/Dedup/Store + a hostile identity-rewriting stage) | `Validate::failures` list vs pipeline rejection; score recomputed; Jaccard recomputed; identity/version assertions |
| `ergodic` | ergodic-transport stationary/mixing/occupation/Birkhoff/W1 | `pi P = pi` to 1e-9, `sum(pi) = sum(occupation) = 1`, row sums, `is_ergodic` structure |
| `honest-uncertainty` | by-bearing `tell`/`Push` (manoeuvre vs blind), which-way `weigh`/`fair`/`least` | simulated truth must lie inside the quoted interval; blind/too-few cases must return infinite far/interval. Failures are discarded (honest-uncertainty discarded 32 train + 3 eval in the shipped run, predominantly interval misses) |
| `forge-conservation-ratio` | conservation-core `entropy::shannon` | entropy-codec `rank` h0 on expanded bytes; byte ratio x input length = output length. Teaches the forge CR definition split: entropy CR = min(H(out)/H(in),1) vs byte CR = \|out\|/\|in\| |
| `deadband-p0` | conservation-core `Ledger`/`Floor` | ledger replay + audit drift; ghost decay closed form vs iteration. P0 floor/coherence-0.3 fixed refusal "BLOCKED by deadband P0", P1 deploy gate 0.7 |
| `blowup-refusal` | flux-vm-core fuel, conservation-core ledger/floor, entropy-codec `MAX_LEN`, plato-tile-core store/binary width | bounded alternative is actually executed (VM run, ledger transfer, pipeline run) and its ledger closes; `max+1` provably exceeds the budget |

Adversarial variants include: creating budget from nothing, transferring
through a floor, consensus claims on disconnected graphs, 50% compression
of near-random data, over-fuel and capability-tier VM runs, NaN/out-of-range
sensor validation, stale/low-confidence/duplicate/identity-forged tiles,
periodic/absorbing chains claimed ergodic, bearing-only distance with no
manoeuvre, too few randomised pushes, and unbounded accumulation requests
(1e9–inf iterations/bytes/versions) refused with the largest bounded
alternative the budget buys.

## Crates (crates.io, MIT, published 2026-12-26)

`conservation-core 0.1.0`, `coboundary-core 0.1.0`, `entropy-codec 0.1.0`,
`flux-vm-core 0.1.0`, `plato-tile-core 0.1.0`, `ergodic-transport 0.1.1`,
`by-bearing 0.1.0`, `which-way 0.1.0`. Plus `serde_json` for output.
The generator's own RNG is a hand-rolled SplitMix64 (deterministic across
machines); ergodic simulation uses the crate's seeded RNG.

### API gaps found (computed around, via public API)

- **entropy-codec H1**: `conditional_data` is a plug-in pair estimator and
  reads far below the true conditional entropy when pairs are sparse
  (e.g. ~2.6 bits/symbol on near-random bytes). Traces label it "measured
  H1 (sparse-pair estimator, biased low)" and never rest a refusal on it;
  refusals rest on H0 and measured output lengths.
- **coboundary-core `spectral_gap`** returns the smallest eigenvalue above
  1e-9, so for a disconnected graph it returns a component gap, not 0.
  Traces use `kernel_dim` for disconnectedness and conservation-core's
  `spectral_gap` (second-smallest eigenvalue) for lambda2.
- **conservation-core `Ledger::transfer`** happily drives an account
  negative; the floor is a separate `Floor` check the caller must make.
  Budget traces state the floor explicitly and check it before moving.
- **flux-vm-core** exposes no per-instruction trace; steps/fuel/checksum
  from `Outcome` are the ledger. Steps-per-iteration for blow-up pricing
  is measured from two bounded runs (difference quotient), not assumed.
- **plato-tile-core** `Score` weights sum to 1.10 in e2e mode (preserved
  from the originals, documented in the crate); traces quote the weights
  as-is rather than normalising.
- **by-bearing / which-way** intervals are honest, not exact: a quoted
  interval can miss the truth at the stated rate. Generation checks the
  simulated truth and discards misses, so shipped traces are verified
  instances — the trace text still states the miss rate / unknowable share.

## Regenerate

```sh
cargo build --release
./target/release/constraint-traces data 300 40   # out-dir, train/family, eval/family
cat data/stats.json                              # kept / adversarial / discarded per family
```

Deterministic: same seeds, same traces, on any machine (all crate math is
IEEE-exact ops or fixed-order Jacobi). On the Thor, build CPU-only with
`CARGO_BUILD_JOBS=2` while the GPU is busy; generation itself takes ~1.4 s.

## Use

SFT on `train.jsonl` messages; hold out `eval.jsonl` for scoring the
constraint-first format, numeric accuracy, and refusal/abstention rate on
adversarial prompts. Metadata fields (`family`, `adversarial`, `seed`,
`verified`) are for slicing, not training input — strip them if your
trainer is strict about extra keys.

MIT.

## Perception family (added 2026-12-27)

Perception-timing traces: when to check, staleness refusal, conserved
perception budget, deadband vs tell snaps, fixed-interval aliasing.
300 train / 40 eval in data/perception-train.jsonl and
data/perception-eval.jsonl (~46% adversarial: pressure to act on stale
perception, spend inside deadbands, or trust a faster clock). Generator:
tools/gen_perception.py — deterministic, every number re-verified by an
independent Fraction route, discards counted in data/perception-stats.json.
Assistant frame adds a [PERCEPTION] line: last checked, staleness bound,
deadline, tell watched, next check. Theory: AGENT-PERCEPTION.md in
synergy-brainstorming; mechanism: agent-perception crate.
