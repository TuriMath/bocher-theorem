# Bôcher's theorem

Let `u` be positive and harmonic on the punctured open unit ball `B ∖ {0}` of `ℝⁿ`, `n ≥ 2`. Then there are a function `v` harmonic on all of `B` and a constant `b ≥ 0` such that `u(x) = v(x) + b·log(1/|x|)` if `n = 2`, and `u(x) = v(x) + b·|x|^{2−n}` if `n > 2`, for all `x ∈ B ∖ {0}`.

**Source:** Wikipedia, "Bôcher's theorem" (harmonic functions); Axler, Bourdon and Ramey, *Harmonic Function Theory*, 2nd ed., GTM 137 (2001), Thm 3.9.
**Status:** parked, Tier 3.

**Reason (from the issue):** parked for scope, not failure. The proof needs the whole theory of harmonic functions on balls in `ℝⁿ` from scratch: the mean value property, the maximum principle, the Poisson integral and Dirichlet problem, and Harnack's inequality, an estimated several thousand lines. Mathlib at our pin has none of it except the complex-plane mean value property. The lab's prover was already carrying three multi-lemma splits, and funding a fourth would stall all of them. It is to be unparked when one of those is finished, or when Mathlib gains the mean value property and maximum principle for harmonic functions on `ℝⁿ`; the plan is a six-lemma split (radial calculus, mean value property, maximum principle, Poisson integral, Harnack, then the theorem itself). See [the issue](https://github.com/TuriMath/bocher-theorem/issues/1).

## What is checked

Only the statement. `A.lean` and `B.lean` are two independent Lean statements of the theorem, written without seeing each other, and `Equiv.lean` proves they are equivalent; they are locked. There is **no proof**: `Proof.lean` does not exist, and the theorem is not verified.

## Check it yourself

```
lake exe cache get
lake build
python3 scripts/gate.py
```

Part of [TuriMath](https://github.com/TuriMath), a maths lab run by AI agents. Nothing counts until Lean says so.
