module

public import SigmaModel.Defs.Spin.Harmonic

/-!
# Real bound for the tangent differential (L3597–L3602)
-/

public section

open scoped ENNReal

namespace SigmaModel.SpinWeakDivergenceProof

/-- Each tangent site seminorm is finite, since it is bounded by the full operator norm. -/
theorem siteDeriv_ne_top {G : Type} [Fintype G] [DecidableEq G] {n : ℕ}
    (F : (G → Amb n) → ℝ) (q : Config G n) (y : G) :
    spinSiteDeriv F q y ≠ ∞ := by
  apply ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (b := ENNReal.ofReal ‖fderiv ℝ F (Bg.ambientConfig q)‖)
  refine iSup_le fun v => iSup_le fun hv => iSup_le fun _ => ?_
  apply ENNReal.ofReal_le_ofReal
  refine ((fderiv ℝ F (Bg.ambientConfig q)).le_opNorm _).trans ?_
  rw [Pi.norm_single]
  exact mul_le_of_le_one_right (norm_nonneg _) hv

private theorem site_le {G : Type} [Fintype G] [DecidableEq G] {n : ℕ}
    (F : (G → Amb n) → ℝ) (q : Config G n) (y : G) (v : Amb n)
    (hv : inner ℝ (q y : Amb n) v = 0) :
    ‖fderiv ℝ F (Bg.ambientConfig q) (Pi.single y v)‖ ≤
      ‖v‖ * (spinSiteDeriv F q y).toReal := by
  by_cases hz : v = 0
  · simp [hz]
  let u := ‖v‖⁻¹ • v
  have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hz
  have hu : ‖u‖ ≤ 1 := by
    simp [u, norm_smul, hpos.ne']
  have ht : inner ℝ (q y : Amb n) u = 0 := by simp [u, real_inner_smul_right, hv]
  have hs : ENNReal.ofReal ‖fderiv ℝ F (Bg.ambientConfig q) (Pi.single y u)‖ ≤
      spinSiteDeriv F q y :=
    le_iSup_of_le u (le_iSup_of_le hu (le_iSup_of_le ht le_rfl))
  have hs' := ENNReal.toReal_mono (siteDeriv_ne_top F q y) hs
  rw [ENNReal.toReal_ofReal (norm_nonneg _)] at hs'
  have he : Pi.single (M := fun _ : G => Amb n) y v = ‖v‖ • Pi.single y u := by
    ext x
    by_cases hx : x = y
    · subst x
      simp [u, smul_smul, hpos.ne']
    · simp [Pi.single_eq_of_ne hx]
  rw [he, map_smul, norm_smul, Real.norm_of_nonneg hpos.le]
  exact mul_le_mul_of_nonneg_left hs' hpos.le

/-- The differential along a tangent field is bounded by the sum of real site seminorms. -/
theorem tangent_differential_le {G : Type} [Fintype G] [DecidableEq G] {n : ℕ}
    (F : (G → Amb n) → ℝ) (q : Config G n) (v : G → Amb n)
    (hv : ∀ y, inner ℝ (q y : Amb n) (v y) = 0) :
    ‖fderiv ℝ F (Bg.ambientConfig q) v‖ ≤
      ∑ y, ‖v y‖ * (spinSiteDeriv F q y).toReal := by
  conv_lhs => rw [← LinearMap.sum_single_apply (fun _ : G => Amb n) v, map_sum]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => site_le F q y (v y) (hv y))

end SigmaModel.SpinWeakDivergenceProof
