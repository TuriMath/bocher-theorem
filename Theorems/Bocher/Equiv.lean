import Theorems.Bocher.A
import Theorems.Bocher.B

/-!
# Bôcher's theorem: A ↔ B

Both statements are matched through the continuous linear equivalence
`T : (Fin n → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin n)`: harmonicity (Mathlib's `HarmonicOnNhd` vs
the elementary `IsHarmonicOn`), the ball, the punctured ball and the norm all correspond.
Neither direction proves the theorem; each takes the other statement as hypothesis.
-/

namespace TuriMath.Bocher

open InnerProductSpace Metric Laplacian

section transfer

variable {n : ℕ}

/-- The identification `ℝⁿ = Fin n → ℝ` with `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def T (n : ℕ) : (Fin n → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm

lemma T_apply (y : Fin n → ℝ) (i : Fin n) : T n y i = y i := rfl

lemma norm_T (y : Fin n → ℝ) : ‖T n y‖ = B.len y := by
  rw [EuclideanSpace.norm_eq, B.len]
  simp [T_apply]

lemma T_single (i : Fin n) : T n (Pi.single i 1) = EuclideanSpace.single i 1 := by
  ext j
  by_cases h : j = i <;> simp [T_apply, h]

lemma secondPartial_comp (f : EuclideanSpace ℝ (Fin n) → ℝ) (y : Fin n → ℝ) (i : Fin n) :
    B.secondPartial (f ∘ T n) i y =
      iteratedFDeriv ℝ 2 f (T n y) ![EuclideanSpace.single i 1, EuclideanSpace.single i 1] := by
  have h := (T n).iteratedFDerivWithin_comp_right f uniqueDiffOn_univ (Set.mem_univ (T n y)) 2
  rw [Set.preimage_univ, iteratedFDerivWithin_univ, iteratedFDerivWithin_univ] at h
  rw [B.secondPartial, h]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  congr 1
  funext j; fin_cases j <;> rfl

lemma laplacian_comp (f : EuclideanSpace ℝ (Fin n) → ℝ) (y : Fin n → ℝ) :
    Δ f (T n y) = ∑ i, B.secondPartial (f ∘ T n) i y := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis f (EuclideanSpace.basisFun (Fin n) ℝ)]
  simp [secondPartial_comp]

lemma harmonic_iff (f : EuclideanSpace ℝ (Fin n) → ℝ) (U : Set (EuclideanSpace ℝ (Fin n)))
    (hU : IsOpen U) :
    HarmonicOnNhd f U ↔ B.IsHarmonicOn (f ∘ T n) (T n ⁻¹' U) := by
  constructor
  · intro h
    refine ⟨h.contDiffOn.comp (T n).contDiff.contDiffOn (fun y hy => hy), fun y hy => ?_⟩
    rw [← laplacian_comp]
    exact (h _ hy).2.self_of_nhds
  · rintro ⟨h1, h2⟩ z hz
    have hz' : (T n).symm z ∈ T n ⁻¹' U := by simpa using hz
    have key : ∀ z' ∈ U, Δ f z' = 0 := fun z' hz' => by
      have := laplacian_comp f ((T n).symm z')
      simp only [ContinuousLinearEquiv.apply_symm_apply] at this
      rw [this]; exact h2 _ (by simpa using hz')
    refine ⟨?_, Filter.eventually_of_mem (hU.mem_nhds hz) key⟩
    have hc : ContDiffOn ℝ 2 (f ∘ T n ∘ (T n).symm) U := by
      refine h1.comp (T n).symm.contDiff.contDiffOn (fun w hw => ?_)
      simpa using hw
    have : f ∘ T n ∘ (T n).symm = f := by funext w; simp
    rw [this] at hc
    exact (hc.contDiffWithinAt hz).contDiffAt (hU.mem_nhds hz)

lemma preimage_ball : T n ⁻¹' ball 0 1 = B.ball n := by
  ext y
  simp only [Set.mem_preimage, mem_ball, dist_zero_right, norm_T, B.ball, Set.mem_ofPred_eq,
    B.len]
  constructor
  · intro h
    have := (Real.sqrt_lt' one_pos).1 h
    simpa using this
  · intro h
    exact (Real.sqrt_lt' one_pos).2 (by simpa using h)

lemma preimage_punctured : T n ⁻¹' (ball 0 1 \ {0}) = B.punctured n := by
  ext y
  have h := Set.ext_iff.1 (preimage_ball (n := n)) y
  simp only [Set.mem_preimage, Set.mem_sdiff, Set.mem_singleton_iff, B.punctured,
    Set.mem_ofPred_eq, B.ball] at h ⊢
  rw [h]
  simp

lemma fund_eq (hn : 2 ≤ n) (y : Fin n → ℝ) :
    (if n = 2 then Real.log (1 / ‖T n y‖) else ‖T n y‖ ^ (2 - (n : ℤ))) = B.fund n y := by
  rw [norm_T, B.fund]
  split_ifs with h
  · rfl
  · have : (2 - (n : ℤ)) = -((n - 2 : ℕ) : ℤ) := by omega
    rw [this, zpow_neg, zpow_natCast, one_div]

end transfer

theorem equiv : A.Statement ↔ B.Statement := by
  constructor
  · intro hA n hn u hu hpos
    set uE : EuclideanSpace ℝ (Fin n) → ℝ := u ∘ (T n).symm with huE
    have huET : uE ∘ T n = u := by funext y; simp [huE]
    have h1 : HarmonicOnNhd uE (ball 0 1 \ {0}) := by
      rw [harmonic_iff _ _ (isOpen_ball.sdiff isClosed_singleton), huET, preimage_punctured]
      exact hu
    have h2 : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 \ {0}, 0 < uE x := by
      intro x hx
      apply hpos
      rw [← preimage_punctured]; simpa using hx
    obtain ⟨vE, hv, b, hb, heq⟩ := hA n hn uE h1 h2
    refine ⟨vE ∘ T n, ?_, b, hb, fun y hy => ?_⟩
    · have := (harmonic_iff vE _ isOpen_ball).1 hv
      rwa [preimage_ball] at this
    · have hy' : T n y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 \ {0} := by
        rw [← preimage_punctured] at hy; exact hy
      have := heq (T n y) hy'
      simp only [huE, Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply] at this
      rw [this, fund_eq hn]; rfl
  · intro hB n hn u hu hpos
    have h1 : B.IsHarmonicOn (u ∘ T n) (B.punctured n) := by
      rw [← preimage_punctured]
      exact (harmonic_iff u _ (isOpen_ball.sdiff isClosed_singleton)).1 hu
    have h2 : ∀ y ∈ B.punctured n, 0 < (u ∘ T n) y := by
      intro y hy
      apply hpos
      rw [← preimage_punctured] at hy; exact hy
    obtain ⟨v, hv, b, hb, heq⟩ := hB n hn _ h1 h2
    set vE : EuclideanSpace ℝ (Fin n) → ℝ := v ∘ (T n).symm with hvE
    have hvET : vE ∘ T n = v := by funext y; simp [hvE]
    refine ⟨vE, ?_, b, hb, fun x hx => ?_⟩
    · rw [harmonic_iff _ _ isOpen_ball, hvET, preimage_ball]
      exact hv
    · have hy : (T n).symm x ∈ B.punctured n := by
        rw [← preimage_punctured]; simpa using hx
      have := heq _ hy
      simp only [Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply] at this
      rw [this, ← fund_eq hn]
      simp [hvE]

end TuriMath.Bocher
