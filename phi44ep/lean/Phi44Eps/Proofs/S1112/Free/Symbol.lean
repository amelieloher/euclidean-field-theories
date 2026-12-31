module

public import Phi44Eps.Defs.S1112.ContinuumKernels
import Phi44Eps.Proofs.Foundations.Kernels.PowerIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# The symbol of the free field with a cutoff

`cutSym ε r s = s^{α/2} + c_α ∫_{r²}^∞ e^{-ts} t^{-1-α/2} dt` is the reciprocal of `𝒢̂_r(q)` at `s = |q|²` (`paper/phi44eps.tex`, lines 4305–4315). Here are, for all `0 ≤ ε < 1`, the second
formula of the paper, the derivative in `r` and the bounds. The proofs of the derivative and of the elementary bounds follow `Proofs/S8/Cutoff/Flow.lean`, which has `ε ≤ 1/5`.
-/

public section

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology

namespace Phi44Eps.Proofs.FreeField

/-- The reciprocal of `𝒢̂_r` as a function of `s = |q|²`. -/
@[expose] noncomputable def cutSym (ε r s : ℝ) : ℝ := s ^ (alphaExp ε / 2) + cutMultiplier ε r s

theorem freeCutFourier_eq (ε r : ℝ) (q : Space) : freeCutFourier ε r q = (cutSym ε r (‖q‖ ^ 2))⁻¹ := by
  rw [freeCutFourier, cutSym, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg q)]
  congr 3
  push_cast
  ring

variable {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε < 1)

include hε in
theorem half_alpha_ge : 3 / 4 ≤ alphaExp ε / 2 := by unfold alphaExp; linarith

include hε1 in
theorem half_alpha_lt : alphaExp ε / 2 < 1 := by unfold alphaExp; linarith

include hε1 in
theorem gamma_pos : 0 < Real.Gamma (1 - alphaExp ε / 2) := Real.Gamma_pos_of_pos (by linarith [half_alpha_lt hε1])

include hε1 in
theorem cutMass_pos {r : ℝ} (hr : 0 < r) : 0 < cutMass ε r := div_pos (Real.rpow_pos_of_pos hr _) (gamma_pos hε1)

theorem inv_cutMass {r : ℝ} (hr : 0 < r) : (cutMass ε r)⁻¹ = Real.Gamma (1 - alphaExp ε / 2) * r ^ alphaExp ε := by
  rw [cutMass, inv_div, Real.rpow_neg hr.le, div_inv_eq_mul]

section

include hε hε1

theorem subordConst_pos : 0 < subordConst ε := div_pos (by linarith [half_alpha_ge hε]) (gamma_pos hε1)

omit hε1 in
theorem integrableOn_exp_mul_rpow {a s : ℝ} (ha : 0 < a) (hs : 0 ≤ s) :
    IntegrableOn (fun t : ℝ => Real.exp (-t * s) * t ^ (-1 - alphaExp ε / 2)) (Ioi a) := by
  have hβ := half_alpha_ge hε
  refine (integrableOn_Ioi_rpow_of_lt (a := -1 - alphaExp ε / 2) (by linarith) ha).mono' (Measurable.aestronglyMeasurable (by fun_prop))
    ((ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun t ht => ?_))
  have ht0 : 0 < t := ha.trans ht
  have hp : 0 ≤ t ^ (-1 - alphaExp ε / 2) := Real.rpow_nonneg ht0.le _
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le hp)]
  refine mul_le_of_le_one_left hp (Real.exp_le_one_iff.mpr ?_)
  rw [neg_mul]
  exact neg_nonpos.mpr (mul_nonneg ht0.le hs)

theorem integrableOn_one_sub {s : ℝ} (hs : 0 ≤ s) (T : ℝ) :
    IntegrableOn (fun t : ℝ => (1 - Real.exp (-t * s)) * t ^ (-1 - alphaExp ε / 2)) (Ioc 0 T) :=
  (Kernels.integrableOn_one_sub_exp (by linarith [half_alpha_ge hε]) (half_alpha_lt hε1) hs).mono_set Ioc_subset_Ioi_self

/-- The second formula of the paper (line 4307). -/
theorem cutSym_eq {r : ℝ} (hr : 0 < r) {s : ℝ} (hs : 0 ≤ s) :
    cutSym ε r s = cutMass ε r + subordConst ε * ∫ t in Ioc 0 (r ^ 2), (1 - Real.exp (-t * s)) * t ^ (-1 - alphaExp ε / 2) := by
  have hβ : 0 < alphaExp ε / 2 := by linarith [half_alpha_ge hε]
  have hG := gamma_pos hε1
  have hr2 : 0 < r ^ 2 := by positivity
  have hα : alphaExp ε ≠ 0 := by linarith
  have h1 : s ^ (alphaExp ε / 2) = subordConst ε * ∫ t in Ioi (0 : ℝ), (1 - Real.exp (-t * s)) * t ^ (-1 - alphaExp ε / 2) := by
    rw [Kernels.integral_one_sub_exp hβ (half_alpha_lt hε1) hs, subordConst]
    generalize Real.Gamma (1 - alphaExp ε / 2) = Γ at hG ⊢
    field_simp
  have hi := Kernels.integrableOn_one_sub_exp hβ (half_alpha_lt hε1) hs
  have h2 : ∫ t in Ioi (r ^ 2), (1 - Real.exp (-t * s)) * t ^ (-1 - alphaExp ε / 2) =
      (∫ t in Ioi (r ^ 2), Real.exp (-t * 0) * t ^ (-1 - alphaExp ε / 2)) - ∫ t in Ioi (r ^ 2), Real.exp (-t * s) * t ^ (-1 - alphaExp ε / 2) := by
    rw [← integral_sub (integrableOn_exp_mul_rpow hε hr2 le_rfl) (integrableOn_exp_mul_rpow hε hr2 hs)]
    congr 1
    funext t
    simp only [mul_zero, Real.exp_zero]
    ring
  rw [cutSym, h1, ← Ioc_union_Ioi_eq_Ioi hr2.le, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi (hi.mono_set Ioc_subset_Ioi_self)
    (hi.mono_set (Ioi_subset_Ioi hr2.le)), h2, ← cutMultiplier_zero hε hr, cutMultiplier, cutMultiplier]
  ring

theorem cutMultiplier_nonneg {r : ℝ} (hr : 0 < r) (s : ℝ) : 0 ≤ cutMultiplier ε r s :=
  mul_nonneg (subordConst_pos hε hε1).le (setIntegral_nonneg measurableSet_Ioi fun _ ht =>
    mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg ((by positivity : (0 : ℝ) < r ^ 2).trans ht).le _))

theorem cutMultiplier_le {r : ℝ} (hr : 0 < r) {s : ℝ} (hs : 0 ≤ s) : cutMultiplier ε r s ≤ cutMass ε r * Real.exp (-(r ^ 2 * s)) := by
  have hr2 : 0 < r ^ 2 := by positivity
  rw [← cutMultiplier_zero hε hr, cutMultiplier, cutMultiplier, mul_assoc, ← integral_mul_const]
  refine mul_le_mul_of_nonneg_left (setIntegral_mono_on (integrableOn_exp_mul_rpow hε hr2 hs)
    ((integrableOn_exp_mul_rpow hε hr2 le_rfl).mul_const _) measurableSet_Ioi fun t ht => ?_) (subordConst_pos hε hε1).le
  have hp : 0 ≤ t ^ (-1 - alphaExp ε / 2) := Real.rpow_nonneg (hr2.trans ht).le _
  rw [mul_zero, Real.exp_zero, one_mul, mul_comm]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hp
  nlinarith [mul_le_mul_of_nonneg_right (le_of_lt ht) hs]

theorem cutMass_le_cutSym {r : ℝ} (hr : 0 < r) {s : ℝ} (hs : 0 ≤ s) : cutMass ε r ≤ cutSym ε r s := by
  rw [cutSym_eq hε hε1 hr hs]
  refine le_add_of_nonneg_right (mul_nonneg (subordConst_pos hε hε1).le (setIntegral_nonneg measurableSet_Ioc fun t ht => ?_))
  exact mul_nonneg (Kernels.one_sub_exp_nonneg hs ht.1.le) (Real.rpow_nonneg ht.1.le _)

theorem cutSym_pos {r : ℝ} (hr : 0 < r) {s : ℝ} (hs : 0 ≤ s) : 0 < cutSym ε r s := (cutMass_pos hε1 hr).trans_le (cutMass_le_cutSym hε hε1 hr hs)

theorem rpow_le_cutSym {r : ℝ} (hr : 0 < r) (s : ℝ) : s ^ (alphaExp ε / 2) ≤ cutSym ε r s := le_add_of_nonneg_right (cutMultiplier_nonneg hε hε1 hr s)

/-- The derivative of the symbol in the cutoff. -/
theorem hasDerivAt_cutSym {r : ℝ} (hr : 0 < r) {s : ℝ} (hs : 0 ≤ s) :
    HasDerivAt (fun r => cutSym ε r s) (-(alphaExp ε * cutMass ε r * Real.exp (-(r ^ 2 * s))) / r) r := by
  have hr2 : 0 < r ^ 2 := by positivity
  have hG := (gamma_pos hε1).ne'
  have hc : ContinuousOn (fun t => Real.exp (-t * s) * t ^ (-1 - alphaExp ε / 2)) (Ioi 0) := fun t ht =>
    (ContinuousAt.mul (by fun_prop) (Real.continuousAt_rpow_const t _ (Or.inl (ne_of_gt ht)))).continuousWithinAt
  have hsq : HasDerivAt (fun r : ℝ => r ^ 2) (2 * r) r := by simpa using hasDerivAt_pow 2 r
  have h := HasDerivAt.comp (h := fun r : ℝ => r ^ 2) r
    (Kernels.hasDerivAt_integral_Ioi hc (fun b hb => integrableOn_exp_mul_rpow hε hb hs) hr2) hsq
  refine ((h.const_mul (subordConst ε)).const_add (s ^ (alphaExp ε / 2))).congr_deriv ?_
  have hp : (r ^ 2) ^ (-1 - alphaExp ε / 2) = r ^ (-alphaExp ε) / r ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le, ← Real.rpow_sub hr]
    congr 1
    push_cast
    ring
  rw [hp, subordConst, cutMass, neg_mul]
  generalize Real.Gamma (1 - alphaExp ε / 2) = Γ at hG ⊢
  field_simp

/-! ### The transform `𝒢̂_r` -/

theorem freeCutFourier_pos {r : ℝ} (hr : 0 < r) (q : Space) : 0 < freeCutFourier ε r q := by
  rw [freeCutFourier_eq]
  exact inv_pos.2 (cutSym_pos hε hε1 hr (sq_nonneg _))

theorem freeCutFourier_le {r : ℝ} (hr : 0 < r) (q : Space) : freeCutFourier ε r q ≤ (cutMass ε r)⁻¹ := by
  rw [freeCutFourier_eq]
  exact inv_anti₀ (cutMass_pos hε1 hr) (cutMass_le_cutSym hε hε1 hr (sq_nonneg _))

theorem freeCutFourier_le_rpow {r : ℝ} (hr : 0 < r) {q : Space} (hq : q ≠ 0) : freeCutFourier ε r q ≤ (‖q‖ ^ alphaExp ε)⁻¹ :=
  inv_anti₀ (Real.rpow_pos_of_pos (norm_pos_iff.2 hq) _) (le_add_of_nonneg_right (cutMultiplier_nonneg hε hε1 hr _))

/-- (e.ampl.freeflow) for the transforms. -/
theorem hasDerivAt_freeCutFourier {r : ℝ} (hr : 0 < r) (q : Space) :
    HasDerivAt (fun r => freeCutFourier ε r q) (r⁻¹ * (cutDensityFourier ε r q * freeCutFourier ε r q ^ 2)) r := by
  have h := (hasDerivAt_cutSym hε hε1 hr (sq_nonneg ‖q‖)).inv (cutSym_pos hε hε1 hr (sq_nonneg _)).ne'
  simp_rw [freeCutFourier_eq]
  refine h.congr_deriv ?_
  rw [cutDensityFourier]
  have := (cutSym_pos hε hε1 hr (sq_nonneg ‖q‖)).ne'
  field_simp

/-- The increment of `𝒢̂_r` between two cutoffs has a Gaussian factor. -/
theorem freeCutFourier_sub_bounds {r r' : ℝ} (hr : 0 < r) (hrr : r ≤ r') (q : Space) :
    0 ≤ freeCutFourier ε r' q - freeCutFourier ε r q ∧
      freeCutFourier ε r' q - freeCutFourier ε r q ≤ Real.exp (-(r ^ 2 * ‖q‖ ^ 2)) * freeCutFourier ε r' q := by
  have hr' : 0 < r' := hr.trans_le hrr
  have hs := sq_nonneg ‖q‖
  have h1 := cutSym_pos hε hε1 hr hs
  have h2 := cutSym_pos hε hε1 hr' hs
  have hd := cutMass_pos hε1 hr
  have hmono : cutMultiplier ε r' (‖q‖ ^ 2) ≤ cutMultiplier ε r (‖q‖ ^ 2) := by
    refine mul_le_mul_of_nonneg_left (setIntegral_mono_set (integrableOn_exp_mul_rpow hε (by positivity) hs) ?_
      (Ioi_subset_Ioi (by gcongr)).eventuallyLE) (subordConst_pos hε hε1).le
    refine (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun t ht => ?_)
    exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg ((by positivity : (0 : ℝ) < r ^ 2).trans ht).le _)
  have h3 : cutSym ε r (‖q‖ ^ 2) - cutSym ε r' (‖q‖ ^ 2) = cutMultiplier ε r (‖q‖ ^ 2) - cutMultiplier ε r' (‖q‖ ^ 2) := by
    rw [cutSym, cutSym]
    ring
  have h4 : 0 ≤ cutSym ε r (‖q‖ ^ 2) - cutSym ε r' (‖q‖ ^ 2) := by rw [h3]; linarith
  have h5 : cutSym ε r (‖q‖ ^ 2) - cutSym ε r' (‖q‖ ^ 2) ≤ cutSym ε r (‖q‖ ^ 2) * Real.exp (-(r ^ 2 * ‖q‖ ^ 2)) := by
    have h6 := cutMultiplier_le hε hε1 hr hs
    have h7 := cutMultiplier_nonneg hε hε1 hr' (‖q‖ ^ 2)
    have h8 := mul_le_mul_of_nonneg_right (cutMass_le_cutSym hε hε1 hr hs) (Real.exp_pos (-(r ^ 2 * ‖q‖ ^ 2))).le
    rw [h3]
    linarith
  rw [freeCutFourier_eq, freeCutFourier_eq]
  generalize cutSym ε r (‖q‖ ^ 2) = a at h1 h4 h5 ⊢
  generalize cutSym ε r' (‖q‖ ^ 2) = b at h2 h4 h5 ⊢
  have h9 : b⁻¹ - a⁻¹ = (a - b) * (a⁻¹ * b⁻¹) := by field_simp
  rw [h9]
  refine ⟨mul_nonneg h4 (by positivity), (mul_le_mul_of_nonneg_right h5 (by positivity)).trans_eq ?_⟩
  field_simp

omit hε1 in
theorem tendsto_cutMass_atTop : Tendsto (cutMass ε) atTop (𝓝 0) := by
  have h := (tendsto_rpow_neg_atTop (y := alphaExp ε) (by linarith [half_alpha_ge hε])).div_const (Real.Gamma (1 - alphaExp ε / 2))
  rwa [zero_div] at h

omit hε1 in
theorem tendsto_inv_cutMass_zero : Tendsto (fun r => (cutMass ε r)⁻¹) (𝓝[>] 0) (𝓝 0) := by
  have hα : 0 < alphaExp ε := by linarith [half_alpha_ge hε]
  have h := ((Real.continuousAt_rpow_const 0 (alphaExp ε) (Or.inr hα.le)).tendsto.const_mul (Real.Gamma (1 - alphaExp ε / 2))).mono_left
    (nhdsWithin_le_nhds (s := Ioi 0))
  rw [Real.zero_rpow hα.ne', mul_zero] at h
  exact h.congr' (eventually_mem_nhdsWithin.mono fun r hr => (inv_cutMass hr).symm)

theorem tendsto_freeCutFourier {q : Space} (hq : q ≠ 0) : Tendsto (fun r => freeCutFourier ε r q) atTop (𝓝 (‖q‖ ^ alphaExp ε)⁻¹) := by
  have h1 : Tendsto (fun r => cutMultiplier ε r (‖q‖ ^ 2)) atTop (𝓝 0) := by
    refine squeeze_zero' ((eventually_gt_atTop 0).mono fun r hr => cutMultiplier_nonneg hε hε1 hr _)
      ((eventually_gt_atTop 0).mono fun r hr => (cutMultiplier_le hε hε1 hr (sq_nonneg _)).trans ?_) (tendsto_cutMass_atTop hε)
    exact mul_le_of_le_one_right (cutMass_pos hε1 hr).le (Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity)))
  have h2 := (h1.const_add (‖q‖ ^ alphaExp ε)).inv₀ (by rw [add_zero]; exact (Real.rpow_pos_of_pos (norm_pos_iff.2 hq) _).ne')
  rwa [add_zero] at h2

end

end Phi44Eps.Proofs.FreeField
