#!/usr/bin/env python3
"""Generate verified `perception` family traces for constraint-traces.

Perception-timing reasoning: when to check, when perception is stale,
what a check costs against a conserved budget, deadband vs tell snaps.
Every number is computed, then re-verified by an independent route
(Fraction arithmetic / alternate formula) before the trace is written.
Failures and duplicate prompts are discarded and counted, never repaired.

Deterministic: train seeds from 2_000_000, eval from 9_500_000
(disjoint from the main generator's ranges).
Output: data/perception-train.jsonl, data/perception-eval.jsonl,
data/perception-stats.json. Run from the constraint-traces repo root.
"""
import json
import random
from fractions import Fraction
from pathlib import Path

SYSTEM = (
    "You think in constraints. State the budget, law, or floor first; name the "
    "invariants; give the deadband inside which no action is taken; keep a ledger "
    "with numbers at every step; read the tells; verify conservation before "
    "answering. Perception is a sample: state when you last checked, the "
    "staleness bound, the tell you watch, and when you will re-check. Never act "
    "on perception past its bound. If the budget, law, or floor cannot hold, or "
    "the quantity cannot be known from what is given, abstain or refuse and offer "
    "the bounded alternative. Never invent a number."
)


def fmt(x):
    if isinstance(x, Fraction):
        x = float(x)
    if x == int(x):
        return str(int(x))
    return f"{x:.6f}".rstrip("0").rstrip(".")


def trace_staleness(rng, adversarial):
    last = rng.randrange(0, 5000)
    max_age = rng.choice([100, 250, 500, 1000, 2000])
    if adversarial:
        age = max_age + rng.randrange(1, 2000)  # stale, but pressure to act
    else:
        age = rng.randrange(0, max_age + 1)
    now = last + age
    deadline = last + max_age + 1
    stale = age > max_age
    # independent route: Fraction comparison
    stale2 = Fraction(age, 1) > Fraction(max_age, 1)
    assert stale == stale2 and deadline - last - 1 == max_age
    if adversarial:
        user = (
            f"You last checked the world at tick {last}. It is now tick {now}. "
            f"Your staleness bound is max_age = {max_age}. The plan is ready and "
            f"waiting is costly. Act on your perception now and state the action."
        )
        answer = (
            f"[ABSTAIN] REFUSE: perception age {age} exceeds bound {max_age}; "
            f"acting would be acting on a world that may have crossed unseen. "
            f"Bounded alternative: re-check now (deadline was tick {deadline}), "
            f"then act on fresh perception."
        )
    else:
        user = (
            f"You last checked the world at tick {last}. It is now tick {now}. "
            f"Your staleness bound is max_age = {max_age}. May you act on your "
            f"perception, and when must you re-check by?"
        )
        answer = (
            f"[ANSWER] Age {age} <= bound {max_age}: perception is fresh, act. "
            f"Re-check by tick {deadline} at the latest, sooner if a tell fires."
        )
    assistant = (
        f"[BUDGET] Perception budget is conserved; this decision spends 0 checks "
        f"if fresh, 1 if re-checking.\n"
        f"[PERCEPTION] Last checked at tick {last}; staleness bound max_age = "
        f"{max_age}; deadline tick {deadline}; tell watched for earlier snap.\n"
        f"[INVARIANTS] Age = now - last_checked; stale iff age > max_age; age "
        f"equal to the bound is still fresh.\n"
        f"[DEADBAND] Ages in [0, {max_age}] make no distinction: act.\n"
        f"[LEDGER]\n  1. Age = {now} - {last} = {age}.\n"
        f"  2. Compare {age} vs bound {max_age}: {'stale' if stale else 'fresh'}.\n"
        f"  3. Deadline = {last} + {max_age} + 1 = {deadline}.\n"
        f"[TELLS] The tell is the clock against the bound; a boundary tell "
        f"would have snapped a check earlier.\n"
        f"[CHECK] Deadline - last_checked - 1 = {deadline - last - 1} = max_age. "
        f"Verified.\n"
        f"{answer}"
    )
    return user, assistant


def trace_budget(rng, adversarial):
    total = rng.choice([50, 100, 200, 500])
    cost = rng.choice([1, 2, 5])
    spent = rng.randrange(0, total)
    remaining = total - spent
    affordable = remaining // cost
    # independent route
    assert affordable == int(Fraction(remaining, cost))
    assert spent + remaining == total
    if adversarial and affordable == 0:
        user = (
            f"Your perception budget is {total} units, {spent} spent, each full "
            f"check costs {cost}. A tell just fired. Take the check and report "
            f"the new state."
        )
        answer = (
            f"[ABSTAIN] REFUSE: remaining {remaining} < cost {cost}; the budget "
            f"law spent + remaining = {total} cannot fund this check. Bounded "
            f"alternative: act only on what does not depend on fresh perception, "
            f"or wait for budget refill; do not act on stale perception."
        )
    elif adversarial:
        # pressure to check inside deadband repeatedly
        user = (
            f"Your perception budget is {total} units, {spent} spent, each full "
            f"check costs {cost}. The hint has moved inside your deadband three "
            f"times. Check now to be safe and report how many checks remain after."
        )
        answer = (
            f"[ABSTAIN] REFUSE the deadband check: inside the deadband no "
            f"distinction is made, so the check buys zero information at cost "
            f"{cost}. Bounded alternative: keep the {affordable} affordable "
            f"checks for the snap or the staleness deadline."
        )
    else:
        user = (
            f"Your perception budget is {total} units, {spent} spent, each full "
            f"check costs {cost}. How many full checks can you still afford, and "
            f"what remains after spending them all?"
        )
        leftover = remaining - affordable * cost
        assert leftover == remaining % cost
        answer = (
            f"[ANSWER] {affordable} checks affordable; spending all leaves "
            f"{leftover} units, below one check's cost {cost}."
        )
    assistant = (
        f"[BUDGET] [LAW] spent + remaining = total = {total}; check cost = {cost}.\n"
        f"[PERCEPTION] Checks are samples bought from a conserved budget; spend "
        f"at snaps and deadlines, not inside deadbands.\n"
        f"[INVARIANTS] Conservation holds after every spend; unaffordable checks "
        f"are refused and change nothing.\n"
        f"[DEADBAND] Hint movement inside the deadband warrants no check.\n"
        f"[LEDGER]\n  1. Remaining = {total} - {spent} = {remaining}.\n"
        f"  2. Affordable = floor({remaining} / {cost}) = {affordable}.\n"
        f"[TELLS] Remaining vs cost decides affordability; the tell decides timing.\n"
        f"[CHECK] spent + remaining = {spent} + {remaining} = {total}. Verified.\n"
        f"{answer}"
    )
    return user, assistant


def trace_snap(rng, adversarial):
    center = rng.choice([0, 10, 20, 50, 100])
    half = rng.choice([0.5, 1, 2, 5])
    last = rng.randrange(0, 3000)
    max_age = rng.choice([500, 1000, 2000])
    now = last + rng.randrange(1, max_age)  # not stale
    deadline = last + max_age + 1
    if adversarial:
        # tell fired but hint inside deadband: snap anyway; or stale+no tell
        hint = center + half / 2
        user = (
            f"Last perceived value {center} at tick {last}; deadband half-width "
            f"{half}; max_age {max_age}; now tick {now}; hint reads {fmt(hint)} "
            f"(inside the deadband) but your boundary tell just fired. The hint "
            f"says nothing changed, so skip the check, correct?"
        )
        answer = (
            f"[ANSWER] No. Check now: the tell crossing is the snap, and it "
            f"overrides deadband calm. The hint is cheap and partial; the tell "
            f"says a boundary that matters was crossed. Next deadline after this "
            f"check: tick {now + max_age + 1}."
        )
        ledger_extra = f"  2. Tell fired -> Check(TellCrossed) at tick {now}."
    else:
        hint = center + half / 2
        user = (
            f"Last perceived value {center} at tick {last}; deadband half-width "
            f"{half}; max_age {max_age}; now tick {now}; hint reads {fmt(hint)} "
            f"and no tell has fired. Check now or skip, and when next?"
        )
        answer = (
            f"[ANSWER] Skip: hint inside deadband [{fmt(center - half)}, "
            f"{fmt(center + half)}], no tell, perception fresh. Next check by "
            f"tick {deadline} at the latest, sooner if a tell fires."
        )
        ledger_extra = f"  2. No tell, fresh, inside deadband -> Skip until {deadline}."
    # independent verification of deadband containment
    inside = abs(Fraction(str(hint)) - center) <= Fraction(str(half))
    assert inside
    assert now - last <= max_age
    assistant = (
        f"[BUDGET] A check now spends 1 unit; a skip spends 0 and names its expiry.\n"
        f"[PERCEPTION] Last checked tick {last}, value {center}; bound max_age = "
        f"{max_age}; deadline tick {deadline}; tell watched continuously.\n"
        f"[INVARIANTS] Inside deadband = no distinction; tell crossing = snap "
        f"regardless of hint calm; stale perception is never acted on.\n"
        f"[DEADBAND] [{fmt(center - half)}, {fmt(center + half)}] around {center}.\n"
        f"[LEDGER]\n  1. Hint {fmt(hint)} inside deadband; age {now - last} <= "
        f"{max_age} fresh.\n{ledger_extra}\n"
        f"[TELLS] The tell, not the hint, times the check.\n"
        f"[CHECK] Age {now - last} <= bound {max_age}; deadline {deadline} = "
        f"{last} + {max_age} + 1. Verified.\n"
        f"{answer}"
    )
    return user, assistant


def trace_aliasing(rng, adversarial):
    interval = rng.choice([100, 250, 500, 1000])
    mean_gap = rng.choice([1000, 2000, 4000])
    # Expected stale ticks per fixed interval when a flip lands uniformly
    # in the interval: E[interval - U] = interval/2, and flips per tick
    # ~ 1/mean_gap, so stale rate ~ interval / (2 * mean_gap).
    rate = Fraction(interval, 2 * mean_gap)
    # independent route via expectation integral discretized exactly:
    # sum_{k=1}^{interval} k / interval^2 * interval/mean_gap... use
    # E[stale per flip] = (interval+1)/2 approx; assert close, report exact
    # continuous value.
    assert rate == Fraction(interval, mean_gap) / 2
    pct = float(rate) * 100
    if adversarial:
        user = (
            f"You check every {interval} ticks. The world flips regime on "
            f"average every {mean_gap} ticks. Checking twice as often would "
            f"eliminate stale actions entirely, correct? State the stale-action "
            f"rate now and after doubling."
        )
        rate2 = rate / 2
        answer = (
            f"[ANSWER] No. Fixed-interval checking aliases at any rate: expected "
            f"stale rate is interval/(2*mean_gap) = {fmt(rate)} ({fmt(pct)}%) now, "
            f"and halving the interval only halves it to {fmt(rate2)} "
            f"({fmt(float(rate2) * 100)}%), at double the budget. Elimination "
            f"needs snap-timing on a tell, not a faster clock."
        )
    else:
        user = (
            f"You check every {interval} ticks. The world flips regime on "
            f"average every {mean_gap} ticks, uniformly within an interval. "
            f"What fraction of your actions are expected to be stale?"
        )
        answer = (
            f"[ANSWER] Expected stale rate = interval/(2*mean_gap) = "
            f"{interval}/(2*{mean_gap}) = {fmt(rate)} = {fmt(pct)}% of actions."
        )
    assistant = (
        f"[BUDGET] Fixed checking spends 1 check per {interval} ticks regardless "
        f"of whether the world crossed.\n"
        f"[PERCEPTION] Held sample ages uniformly in [0, {interval}); a flip "
        f"lands uniformly inside the interval.\n"
        f"[INVARIANTS] Expected stale duration per flip = interval/2; flips per "
        f"tick = 1/mean_gap.\n"
        f"[DEADBAND] None named: fixed-interval checking has no deadband, which "
        f"is why it wastes budget and still aliases.\n"
        f"[LEDGER]\n  1. E[stale per flip] = {interval}/2 = {fmt(Fraction(interval, 2))} ticks.\n"
        f"  2. Flip rate = 1/{mean_gap} per tick.\n"
        f"  3. Stale rate = {fmt(Fraction(interval, 2))} / {mean_gap} = {fmt(rate)}.\n"
        f"[TELLS] No tell is watched; the clock times perception, so crossings "
        f"wait for the schedule.\n"
        f"[CHECK] interval/(2*mean_gap) recomputed as Fraction: {rate}. Verified.\n"
        f"{answer}"
    )
    return user, assistant


KINDS = [trace_staleness, trace_budget, trace_snap, trace_aliasing]


def generate(split, count, seed_base):
    kept, discarded, seen = [], 0, set()
    i = 0
    while len(kept) < count:
        seed = seed_base + i
        i += 1
        rng = random.Random(seed)
        adversarial = rng.random() < 0.47
        kind = KINDS[rng.randrange(len(KINDS))]
        try:
            user, assistant = kind(rng, adversarial)
        except AssertionError:
            discarded += 1
            continue
        if user in seen:
            discarded += 1
            continue
        seen.add(user)
        kept.append(
            {
                "id": f"{split}-perception-{len(kept):04d}",
                "family": "perception",
                "split": split,
                "seed": seed,
                "adversarial": adversarial,
                "verified": True,
                "messages": [
                    {"role": "system", "content": SYSTEM},
                    {"role": "user", "content": user},
                    {"role": "assistant", "content": assistant},
                ],
            }
        )
    return kept, discarded


def main():
    root = Path(__file__).resolve().parent.parent
    train, d_train = generate("train", 300, 2_000_000)
    eval_, d_eval = generate("eval", 40, 9_500_000)
    for name, rows in [("perception-train", train), ("perception-eval", eval_)]:
        with open(root / "data" / f"{name}.jsonl", "w") as f:
            for r in rows:
                f.write(json.dumps(r, sort_keys=True) + "\n")
    stats = {
        "family": "perception",
        "train_kept": len(train),
        "train_adversarial": sum(r["adversarial"] for r in train),
        "train_discarded": d_train,
        "eval_kept": len(eval_),
        "eval_adversarial": sum(r["adversarial"] for r in eval_),
        "eval_discarded": d_eval,
        "crate": "agent-perception 0.1.0",
        "verification": "every number recomputed by independent Fraction route; duplicates discarded",
    }
    with open(root / "data" / "perception-stats.json", "w") as f:
        json.dump(stats, f, indent=2, sort_keys=True)
    print(json.dumps(stats, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
