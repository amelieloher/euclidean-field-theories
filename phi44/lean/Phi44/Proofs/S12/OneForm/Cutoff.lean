module

public import Phi44.Proofs.S12.OneForm.Smooth
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.LinearCombination
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! Compactly supported cutoffs of functions with distributional gradients for the Gibbs law. -/

public section

open MeasureTheory Filter Set Metric
open scoped ENNReal ContDiff Topology

namespace Phi44.Proofs.OneForm

variable {X : Type*} [Fintype X]

private noncomputable def centeredBump : ContDiffBump (0 : X → ℝ) :=
  ⟨1, 2, zero_lt_one, one_lt_two⟩

noncomputable def cutoff (n : ℕ) (z : X → ℝ) : ℝ :=
  (centeredBump (X := X) : (X → ℝ) → ℝ) (((n : ℝ) + 1)⁻¹ • z)

theorem cutoffSmooth (n : ℕ) : ContDiff ℝ ∞ (cutoff (X := X) n) :=
  (centeredBump (X := X)).contDiff.comp (contDiff_id.const_smul _)

theorem cutoffCompact (n : ℕ) : HasCompactSupport (cutoff (X := X) n) := by
  let r : ℝ := n + 1
  have hr : r ≠ 0 := by positivity
  exact (centeredBump (X := X)).hasCompactSupport.comp_smul (inv_ne_zero hr)

theorem cutoffRange (n : ℕ) (z : X → ℝ) : 0 ≤ cutoff n z ∧ cutoff n z ≤ 1 :=
  ⟨(centeredBump (X := X)).nonneg, (centeredBump (X := X)).le_one⟩

theorem cutoffEventuallyOne (z : X → ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ w ∈ ball z 1, cutoff n w = 1 := by
  obtain ⟨N, hN⟩ := exists_nat_ge (‖z‖ + 1)
  filter_upwards [eventually_ge_atTop N] with n hn w hw
  have hn' : 0 < (n : ℝ) + 1 := by positivity
  have hnorm : ‖w‖ ≤ (n : ℝ) + 1 := by
    calc
      ‖w‖ ≤ ‖w - z‖ + ‖z‖ := by
        simpa only [sub_add_cancel] using norm_add_le (w - z) z
      _ ≤ ‖z‖ + 1 := by
        have hdist : ‖w - z‖ < 1 := by simpa only [mem_ball, dist_eq_norm] using hw
        linarith only [hdist]
      _ ≤ (n : ℝ) + 1 := hN.trans (by exact_mod_cast Nat.le_succ_of_le hn)
  apply (centeredBump (X := X)).one_of_mem_closedBall
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn'.le)]
  change ((n : ℝ) + 1)⁻¹ * ‖w‖ ≤ 1
  rw [inv_mul_eq_div, div_le_one hn']
  exact hnorm

variable [DecidableEq X]

theorem cutoffDerivativeEventuallyZero (z : X → ℝ) (i : X) :
    ∀ᶠ n : ℕ in atTop, partialAt (cutoff n) i z = 0 := by
  filter_upwards [cutoffEventuallyOne z] with n hn
  have he : cutoff n =ᶠ[𝓝 z] fun _ => 1 :=
    Filter.Eventually.mono (ball_mem_nhds z zero_lt_one) fun w hw => hn w hw
  simp [partialAt, he.fderiv_eq]

theorem cutoffDerivativeBound :
    ∃ B : X → ℝ, (∀ i, 0 ≤ B i) ∧ ∀ n z i, |partialAt (cutoff n) i z| ≤ B i := by
  have h (i : X) : ∃ C : ℝ, ∀ z, ‖partialAt (centeredBump (X := X) : (X → ℝ) → ℝ) i z‖ ≤ C :=
    (smoothPartial (centeredBump (X := X)).contDiff i).continuous.bounded_above_of_compact_support
      (compactPartial (centeredBump (X := X)).hasCompactSupport i)
  choose B hB using h
  refine ⟨B, fun i => (norm_nonneg _).trans (hB i 0), fun n z i => ?_⟩
  let r := ((n : ℝ) + 1)⁻¹
  let T : (X → ℝ) →L[ℝ] (X → ℝ) := r • ContinuousLinearMap.id ℝ _
  have hr : 0 ≤ r := by positivity
  have hr₁ : r ≤ 1 := inv_le_one_of_one_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg n))
  have he : partialAt (cutoff n) i z = r * partialAt (centeredBump (X := X) : (X → ℝ) → ℝ) i (T z) := by
    change fderiv ℝ ((centeredBump (X := X) : (X → ℝ) → ℝ) ∘ T) z (Pi.single i 1) = _
    rw [fderiv_comp _ ((centeredBump (X := X)).contDiff.differentiable (n := ∞) (by simp) _)
      T.differentiableAt, ContinuousLinearMap.comp_apply, T.fderiv]
    change fderiv ℝ (centeredBump (X := X) : (X → ℝ) → ℝ) (T z) (r • Pi.single i 1) = _
    rw [map_smul]
    rfl
  rw [he, abs_mul, abs_of_nonneg hr]
  exact (mul_le_mul_of_nonneg_right hr₁ (abs_nonneg _)).trans (by
    simpa only [one_mul, Real.norm_eq_abs] using hB i (T z))

omit [DecidableEq X] in
theorem gibbsMemLpCompact {H : (X → ℝ) → ℝ} (hH : Continuous H) (hDensity : HasGibbsDensity H)
    {f : (X → ℝ) → ℂ} (hf : MemLp f 2 (gibbsLaw H)) (hfc : HasCompactSupport f) :
    MemLp f 2 volume := by
  have hac : (volume : Measure (X → ℝ)) ≪ gibbsLaw H := absolutelyContinuous_tilted hDensity.1
  have hm := hf.aestronglyMeasurable.mono_ac hac
  have hi := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have hvol : Integrable (fun z => Real.exp (-H z) * ‖f z‖ ^ 2) volume :=
    (integrable_tilted_iff hDensity.1 _).mp hi
  obtain ⟨C, hC⟩ := (hfc.isCompact.image hH.rexp).bddAbove
  refine (memLp_two_iff_integrable_sq_norm hm).mpr
    ((hvol.const_mul (max 0 C)).mono' (hm.norm.pow (2 : ℕ)) (ae_of_all _ fun z => ?_))
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  by_cases hz : f z = 0
  · simp [hz]
  · have hb := hC (mem_image_of_mem _ (subset_tsupport _ hz))
    have ht := mul_le_mul_of_nonneg_right (hb.trans (le_max_right 0 C))
      (show 0 ≤ Real.exp (-H z) * ‖f z‖ ^ 2 by positivity)
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at ht
    exact ht

omit [DecidableEq X] in
private theorem gibbsLocallyIntegrable {H : (X → ℝ) → ℝ} (hH : Continuous H) (hDensity : HasGibbsDensity H)
    {f : (X → ℝ) → ℂ} (hf : MemLp f 2 (gibbsLaw H)) : LocallyIntegrable f volume := by
  refine locallyIntegrable_iff.mpr fun K hK => ?_
  have hi : MemLp (K.indicator f) 2 (gibbsLaw H) := hf.indicator hK.measurableSet
  have hc : HasCompactSupport (K.indicator f) :=
    hK.of_isClosed_subset isClosed_closure (closure_minimal support_indicator_subset hK.isClosed)
  have hl := (gibbsMemLpCompact hH hDensity hi hc).locallyIntegrable (by norm_num)
  exact (integrableOn_congr_fun (fun _ hz => indicator_of_mem hz f) hK.measurableSet).mp
    (hl.integrableOn_isCompact hK)

omit [DecidableEq X] in
theorem compactMultiplierMemLp {μ : Measure (X → ℝ)} {a : (X → ℝ) → ℂ}
    {χ : (X → ℝ) → ℝ} (ha : MemLp a 2 μ) (hc : Continuous χ) (hcc : HasCompactSupport χ) :
    MemLp (fun z => χ z • a z) 2 μ := by
  exact (hc.memLp_top_of_hasCompactSupport hcc μ).smul ha

theorem weakGradCutoff {H : (X → ℝ) → ℝ} (hH : Continuous H) (hDensity : HasGibbsDensity H)
    {a : (X → ℝ) → ℂ} {G : (X → ℝ) → X → ℂ} (ha : IsWeakGrad (gibbsLaw H) a G)
    {χ : (X → ℝ) → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) :
    IsWeakGrad (gibbsLaw H) (fun z => χ z • a z)
      (fun z i => χ z • G z i + partialAt χ i z • a z) := by
  have hχd (i : X) := smoothPartial hχ i
  have hχdc (i : X) := compactPartial hχc i
  have haL := gibbsLocallyIntegrable hH hDensity ha.1
  have hGL (i : X) := gibbsLocallyIntegrable hH hDensity (ha.2.1 i)
  refine ⟨compactMultiplierMemLp ha.1 hχ.continuous hχc, fun i =>
    (compactMultiplierMemLp (ha.2.1 i) hχ.continuous hχc).add
      (compactMultiplierMemLp ha.1 (hχd i).continuous (hχdc i)), ?_⟩
  intro ψ hψ hψc i
  have hψd := smoothPartial hψ i
  have h₁ : Integrable (fun z => (χ z * partialAt ψ i z) • a z) volume :=
    haL.integrable_smul_left_of_hasCompactSupport (hχ.continuous.mul hψd.continuous)
      hχc.mul_right
  have h₂ : Integrable (fun z => (partialAt χ i z * ψ z) • a z) volume :=
    haL.integrable_smul_left_of_hasCompactSupport ((hχd i).continuous.mul hψ.continuous)
      (hχdc i).mul_right
  have h₃ : Integrable (fun z => (χ z * ψ z) • G z i) volume :=
    (hGL i).integrable_smul_left_of_hasCompactSupport (hχ.continuous.mul hψ.continuous)
      hχc.mul_right
  have he (z : X → ℝ) :
      partialAt (fun z => χ z * ψ z) i z = χ z * partialAt ψ i z + partialAt χ i z * ψ z := by
    unfold partialAt
    rw [show fderiv ℝ (fun z => χ z * ψ z) z = _ from
      (((hχ.differentiable (by simp) z).hasFDerivAt).mul
        (hψ.differentiable (by simp) z).hasFDerivAt).fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, mul_comm (ψ z)]
  have hw := (ha.2.2 (fun z => χ z * ψ z) (hχ.mul hψ) hχc.mul_right i).2.2
  have he₁ (z : X → ℝ) : (χ z • a z) * ((partialAt ψ i z : ℝ) : ℂ) =
      (χ z * partialAt ψ i z) • a z := by simp only [Complex.real_smul, Complex.ofReal_mul]; ring
  have he₂ (z : X → ℝ) : (χ z • G z i + partialAt χ i z • a z) * (ψ z : ℂ) =
      (χ z * ψ z) • G z i + (partialAt χ i z * ψ z) • a z := by
    simp only [Complex.real_smul, Complex.ofReal_mul]
    ring
  simp_rw [he₁, he₂]
  refine ⟨h₁, h₃.add h₂, ?_⟩
  have eq₁ (z : X → ℝ) : a z * ((partialAt (fun z => χ z * ψ z) i z : ℝ) : ℂ) =
      (χ z * partialAt ψ i z) • a z + (partialAt χ i z * ψ z) • a z := by
    simp only [he, Complex.real_smul, Complex.ofReal_add]
    ring
  have eq₂ (z : X → ℝ) : G z i * ((χ z * ψ z : ℝ) : ℂ) = (χ z * ψ z) • G z i := by
    rw [Complex.real_smul, mul_comm]
  simp_rw [eq₁, eq₂] at hw
  rw [integral_add h₁ h₂] at hw
  rw [integral_add h₃ h₂]
  linear_combination hw

end Phi44.Proofs.OneForm
