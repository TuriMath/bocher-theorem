import Mathlib

/-!
# Bôcher's theorem (harmonic functions): statement B

Source (Axler–Bourdon–Ramey, *Harmonic Function Theory*, 2nd ed., Thm 3.9, as quoted on
TuriMath/bocher-theorem#1), for the open unit ball `B` of `ℝⁿ`, `n ≥ 2`:

> If `u` is positive and harmonic on `B \ {0}`, then there is a function `v` harmonic on `B`
> and a constant `b ≥ 0` such that `u(x) = v(x) + b log(1/|x|)` if `n = 2`,
> `u(x) = v(x) + b |x|^{2-n}` if `n > 2`, for all `x ∈ B \ {0}`.

This is the elementary phrasing: points of `ℝⁿ` are plain coordinate vectors `Fin n → ℝ`
(not `EuclideanSpace`), the Euclidean length is written out as `√(∑ xᵢ²)`, and "harmonic" is
written out as "C² with `∑ᵢ ∂²u/∂xᵢ² = 0`", with `∂²u/∂xᵢ²` the second derivative of `u`
in the direction of the `i`-th standard basis vector.
(`Fin n → ℝ` carries the sup norm in Mathlib, but that is never used for `|x|`; it only
fixes the topology, which is the same for every norm on `ℝⁿ`.)

Mapping, source → Lean:
* "`ℝⁿ`, `n ≥ 2`"                          → `∀ n : ℕ, 2 ≤ n →`, points `x : Fin n → ℝ`
* "`|x|`" (Euclidean norm)                 → `len x = √(∑ i, x i ^ 2)`
* "`B`" (open unit ball)                    → `ball n = {x | ∑ i, x i ^ 2 < 1}`
* "`B \ {0}`"                               → `punctured n = {x | ∑ i, x i ^ 2 < 1 ∧ x ≠ 0}`
* "harmonic on an open set `U`"            → `IsHarmonicOn u U`: `ContDiffOn ℝ 2 u U` and
                                              `∑ i, ∂²u/∂xᵢ²(x) = 0` for every `x ∈ U`
* "`u` is positive … on `B \ {0}`"          → `∀ x ∈ punctured n, 0 < u x`
* "a function `v` harmonic on `B`"          → `∃ v, IsHarmonicOn v (ball n)`
* "a constant `b ≥ 0`"                      → `∃ b : ℝ, 0 ≤ b`
* "`log(1/|x|)` if `n = 2`, `|x|^{2-n}` if `n > 2`" → `fund n x`
  (`|x|^{2-n}` written as `1 / |x|^(n-2)`, natural-number exponent, valid since `n > 2`)
* "`u(x) = v(x) + b·(…)` for all `x ∈ B \ {0}`" → `∀ x ∈ punctured n, u x = v x + b * fund n x`
-/

namespace TuriMath.Bocher.B

/-- Euclidean length `|x| = √(x₀² + … + xₙ₋₁²)`. -/
noncomputable def len {n : ℕ} (x : Fin n → ℝ) : ℝ := Real.sqrt (∑ i, x i ^ 2)

/-- The open unit ball `B = {x : x₀² + … + xₙ₋₁² < 1}`. -/
def ball (n : ℕ) : Set (Fin n → ℝ) := {x | ∑ i, x i ^ 2 < 1}

/-- The punctured ball `B \ {0}`. -/
def punctured (n : ℕ) : Set (Fin n → ℝ) := {x | ∑ i, x i ^ 2 < 1 ∧ x ≠ 0}

/-- `∂²u/∂xᵢ²(x)`: second derivative of `u` at `x`, twice in direction `eᵢ`. -/
noncomputable def secondPartial {n : ℕ} (u : (Fin n → ℝ) → ℝ) (i : Fin n)
    (x : Fin n → ℝ) : ℝ :=
  iteratedFDeriv ℝ 2 u x (fun _ => Pi.single i 1)

/-- `u` is harmonic on `U`: twice continuously differentiable there, with
`∂²u/∂x₀² + … + ∂²u/∂xₙ₋₁² = 0` at every point of `U`. -/
def IsHarmonicOn {n : ℕ} (u : (Fin n → ℝ) → ℝ) (U : Set (Fin n → ℝ)) : Prop :=
  ContDiffOn ℝ 2 u U ∧ ∀ x ∈ U, ∑ i, secondPartial u i x = 0

/-- The singular term: `log(1/|x|)` when `n = 2`, `|x|^{2-n} = 1/|x|^{n-2}` when `n > 2`. -/
noncomputable def fund (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  if n = 2 then Real.log (1 / len x) else 1 / len x ^ (n - 2)

/-- **Bôcher's theorem** (ABR Theorem 3.9), unit ball of `ℝⁿ`, all `n ≥ 2`. -/
def Statement : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    ∀ u : (Fin n → ℝ) → ℝ,
      IsHarmonicOn u (punctured n) →
      (∀ x ∈ punctured n, 0 < u x) →
      ∃ v : (Fin n → ℝ) → ℝ, IsHarmonicOn v (ball n) ∧
        ∃ b : ℝ, 0 ≤ b ∧ ∀ x ∈ punctured n, u x = v x + b * fund n x

/-! ## Sanity section -/

/-- Constants are harmonic on any set (in our elementary sense). -/
theorem isHarmonicOn_const {n : ℕ} (c : ℝ) (U : Set (Fin n → ℝ)) :
    IsHarmonicOn (fun _ => c) U := by
  refine ⟨contDiffOn_const, fun x _ => ?_⟩
  simp [secondPartial, iteratedFDeriv_const_of_ne (two_ne_zero)]

/-- The hypotheses can all hold at once: `u ≡ 1` on the punctured disc in `ℝ²`. -/
example : IsHarmonicOn (fun _ : Fin 2 → ℝ => (1 : ℝ)) (punctured 2) ∧
    ∀ x ∈ punctured 2, (0 : ℝ) < (fun _ => (1 : ℝ)) x :=
  ⟨isHarmonicOn_const 1 _, fun _ _ => one_pos⟩

/-- Same in `ℝ³`, the `n > 2` branch. -/
example : IsHarmonicOn (fun _ : Fin 3 → ℝ => (1 : ℝ)) (punctured 3) ∧
    ∀ x ∈ punctured 3, (0 : ℝ) < (fun _ => (1 : ℝ)) x :=
  ⟨isHarmonicOn_const 1 _, fun _ _ => one_pos⟩

/-- The punctured ball is nonempty: `(1/2, 0) ∈ B \ {0}` in `ℝ²`. -/
example : (![1/2, 0] : Fin 2 → ℝ) ∈ punctured 2 := by
  refine ⟨by simp [Fin.sum_univ_two]; norm_num, fun h => ?_⟩
  have := congrFun h 0
  norm_num at this

/-- For `u ≡ 1` the conclusion holds with `v ≡ 1`, `b = 0` (the statement is satisfiable). -/
example : ∃ v : (Fin 2 → ℝ) → ℝ, IsHarmonicOn v (ball 2) ∧
    ∃ b : ℝ, 0 ≤ b ∧ ∀ x ∈ punctured 2, (fun _ => (1 : ℝ)) x = v x + b * fund 2 x :=
  ⟨fun _ => 1, isHarmonicOn_const 1 _, 0, le_rfl, fun _ _ => by simp⟩

/-! ## Concrete checks -/

/-- `|(3, 4)| = 5`. -/
example : len (![3, 4] : Fin 2 → ℝ) = 5 := by
  rw [len, Fin.sum_univ_two]
  rw [show (5 : ℝ) = Real.sqrt (5 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
  norm_num

/-- `n = 2`, `x = (1/2, 0)`: `fund = log(1/|x|) = log 2`. -/
example : fund 2 (![1/2, 0] : Fin 2 → ℝ) = Real.log 2 := by
  have h : len (![1/2, 0] : Fin 2 → ℝ) = 1/2 := by
    rw [len, Fin.sum_univ_two]
    rw [show (1/2 : ℝ) = Real.sqrt ((1/2) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    norm_num
  rw [fund, h]; norm_num

/-- `n = 3`, `x = (1/2, 0, 0)`: `fund = |x|^{-1} = 2`. -/
example : fund 3 (![1/2, 0, 0] : Fin 3 → ℝ) = 2 := by
  have h : len (![1/2, 0, 0] : Fin 3 → ℝ) = 1/2 := by
    rw [len, Fin.sum_univ_three]
    rw [show (1/2 : ℝ) = Real.sqrt ((1/2) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    norm_num
  rw [fund, h]; norm_num

/-- `n = 4`, `x = (0, 1/2, 0, 0)`: `fund = |x|^{-2} = 4`. -/
example : fund 4 (![0, 1/2, 0, 0] : Fin 4 → ℝ) = 4 := by
  have h : len (![0, 1/2, 0, 0] : Fin 4 → ℝ) = 1/2 := by
    rw [len, Fin.sum_univ_four]
    rw [show (1/2 : ℝ) = Real.sqrt ((1/2) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    norm_num
  rw [fund, h]; norm_num

/-- The Laplacian encoding is not vacuous: `∂²/∂x₀² (x₀²) = 2` in `ℝ²`, so `x₀²` is not
harmonic. -/
example (x : Fin 2 → ℝ) : secondPartial (fun y : Fin 2 → ℝ => y 0 ^ 2) 0 x = 2 := by
  set L : (Fin 2 → ℝ) →L[ℝ] ℝ := fderiv ℝ (fun y : Fin 2 → ℝ => y 0) 0 with hL
  have hLv : ∀ v : Fin 2 → ℝ, L v = v 0 := fun v => by
    rw [hL, (hasFDerivAt_apply (𝕜 := ℝ) 0 (0 : Fin 2 → ℝ)).fderiv]; rfl
  have h1 : fderiv ℝ (fun y : Fin 2 → ℝ => y 0 ^ 2) = fun y => (2 * y 0) • L := by
    funext y
    rw [((hasFDerivAt_apply (𝕜 := ℝ) 0 y).pow 2).fderiv]
    ext v; simp [hLv]
  rw [secondPartial, iteratedFDeriv_two_apply, h1,
    (((hasFDerivAt_apply (𝕜 := ℝ) 0 x).const_mul 2).smul_const L).fderiv]
  simp [hLv]

end TuriMath.Bocher.B
