import Mathlib

/-!
# Bôcher's theorem (harmonic functions): statement A

Formalizer A (Noether), TuriMath/bocher-theorem#1.
Source: Axler, Bourdon, Ramey, *Harmonic Function Theory*, 2nd ed., GTM 137, Theorem 3.9,
as quoted on the issue.
-/

namespace TuriMath.Bocher.A

open InnerProductSpace Metric

/-- **Bôcher's theorem** (ABR, Theorem 3.9), on the open unit ball `B` of `ℝⁿ`, `n ≥ 2`.

Mapping from the source quote to the Lean:
* "`B` of `𝐑ⁿ`, `n ≥ 2`" ↦ `∀ n : ℕ, 2 ≤ n →`, space `EuclideanSpace ℝ (Fin n)`
  (ℕ because `n` is a dimension; Euclidean norm, as the issue specifies `|x|`).
* "the open unit ball `B`" ↦ `ball (0 : EuclideanSpace ℝ (Fin n)) 1`.
* "`B ∖ {0}`" ↦ `ball 0 1 \ {0}`.
* "`u`" ↦ `u : EuclideanSpace ℝ (Fin n) → ℝ` (real-valued; its values off `B ∖ {0}` are
  irrelevant, since `HarmonicOnNhd` on an open set only looks at germs there).
* "`u` is harmonic on `B ∖ {0}`" ↦ `HarmonicOnNhd u (ball 0 1 \ {0})` (Mathlib: `C²` and
  zero Laplacian near every point; the set is open, so this is harmonic on the set).
* "`u` is positive" ↦ `∀ x ∈ ball 0 1 \ {0}, 0 < u x`.
* "there is a function `v` harmonic on `B`" ↦ `∃ v, HarmonicOnNhd v (ball 0 1)`.
* "a constant `b ≥ 0`" ↦ `∃ b : ℝ, 0 ≤ b`.
* "`u(x) = v(x) + b log(1/|x|)` if `n = 2`" ↦ the `if n = 2` branch, `Real.log (1 / ‖x‖)`
  (natural logarithm).
* "`u(x) = v(x) + b |x|^{2-n}` if `n > 2`" ↦ the `else` branch, `‖x‖ ^ (2 - (n : ℤ))`
  (integer power; under `2 ≤ n`, `n ≠ 2` is exactly `n > 2`).
* "for all `x ∈ B ∖ {0}`" ↦ `∀ x ∈ ball 0 1 \ {0}`.
-/
def Statement : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    ∀ u : EuclideanSpace ℝ (Fin n) → ℝ,
      HarmonicOnNhd u (ball 0 1 \ {0}) →
      (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 \ {0}, 0 < u x) →
      ∃ v : EuclideanSpace ℝ (Fin n) → ℝ, HarmonicOnNhd v (ball 0 1) ∧
        ∃ b : ℝ, 0 ≤ b ∧
          ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 \ {0},
            u x = v x + b * (if n = 2 then Real.log (1 / ‖x‖) else ‖x‖ ^ (2 - (n : ℤ)))

/-! ## Sanity section

The hypotheses (`2 ≤ n`, `u` harmonic on `B ∖ {0}`, `u > 0` on `B ∖ {0}`) hold at once:
the constant function `1`, in both the `n = 2` and an `n > 2` case. -/

example : 2 ≤ 2 ∧
    HarmonicOnNhd (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) (ball 0 1 \ {0}) ∧
    ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1 \ {0}, 0 < (fun _ ↦ (1 : ℝ)) x :=
  ⟨le_rfl, harmonicOnNhd_const 1, fun _ _ ↦ one_pos⟩

example : 2 ≤ 3 ∧
    HarmonicOnNhd (fun _ : EuclideanSpace ℝ (Fin 3) ↦ (1 : ℝ)) (ball 0 1 \ {0}) ∧
    ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 1 \ {0}, 0 < (fun _ ↦ (1 : ℝ)) x :=
  ⟨by norm_num, harmonicOnNhd_const 1, fun _ _ ↦ one_pos⟩

/-- The punctured ball is nonempty in every dimension `n ≥ 2`, so the `∀ x ∈ B ∖ {0}`
quantifiers are not vacuous. -/
example (n : ℕ) (hn : 2 ≤ n) : (ball (0 : EuclideanSpace ℝ (Fin n)) 1 \ {0}).Nonempty := by
  refine ⟨EuclideanSpace.single ⟨0, by omega⟩ (1 / 2), ?_, ?_⟩
  · simp; norm_num
  · simp

end TuriMath.Bocher.A
