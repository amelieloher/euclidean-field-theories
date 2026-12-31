module

import KPZ.Proofs.Common.Coupling
public import KPZ.Statements.Sec05.Basic
import KPZ.Proofs.DiskProblem
import KPZ.Proofs.DiskProblem.Matching
import KPZ.Proofs.Sanity
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Coupling at the scales of the Gaussian bridge

The constant test in the disk energy bounds the bare strength. The reciprocal coupling identity
from Proposition 5.4 gives the scale changes used in the proof of Proposition 5.6
(Step 3).
-/

open MeasureTheory

namespace KPZ.Kernel

private theorem diskEnergy_one (η : Mollifier) {d v : ℝ} (hd : 0 < d)
    (hd₁ : d ≤ 1) : diskEnergy η d v 1 = -v := by
  have hgrad : gradient (1 : Plane → ℝ) = fun _ => 0 :=
    gradient_fun_const' (c := (1 : ℝ))
  unfold diskEnergy
  simp only [hgrad, Pi.one_apply, norm_zero, zero_pow (by decide : 2 ≠ 0),
    one_pow, mul_one, zero_sub, integral_neg]
  congr 1
  change (∫ x, pairPotential η d v x ∂diskVolume) = v
  have he := DiskProblem.integral_pairPotential_disk η (v := v) hd hd₁ (fun _ => 1)
  simp only [mul_one] at he
  rw [he]
  simp only [pairPotential, rescale, integral_const_mul]
  rw [Measure.integral_comp_smul volume η.autocorr d⁻¹, η.integral_autocorr]
  have hdim : Module.finrank ℝ Plane = 2 := by simp [Plane]
  simp only [hdim, inv_pow, inv_inv, abs_of_nonneg (sq_nonneg d), smul_eq_mul, mul_one]
  field_simp [hd.ne']

public theorem strength_le {η : Mollifier} {u₀ d v : ℝ}
    (h : WeakCoupling η u₀ d v) : v ≤ referenceCoupling η d v := by
  let S := (fun φ => diskEnergy η d v (1 + φ)) '' smoothDiskVariations
  have hS : BddBelow S := by
    by_contra hn
    have hz : sInf S = 0 := Real.sInf_of_not_bddBelow hn
    have ht : referenceCoupling η d v = 0 := by
      unfold referenceCoupling
      change -sInf S = 0
      rw [hz, neg_zero]
    exact h.coupling_pos.ne' ht
  have hmem : -v ∈ S := by
    refine ⟨0, ⟨contDiff_const, ?_⟩, ?_⟩
    · simp
    · change diskEnergy η d v (1 + 0) = -v
      rw [add_zero, diskEnergy_one η h.d_pos h.d_le_one]
  exact neg_le_neg_iff.mp (by simpa only [referenceCoupling, neg_neg] using csInf_le hS hmem)

/-- Proposition 5.4 gives a positive bare-strength threshold for the reciprocal identity. -/
public theorem exists_coupling_identity (η : Mollifier) :
    ∃ v₁ : ℝ, 0 < v₁ ∧ ∀ {d v : ℝ}, 0 < v → v ≤ v₁ → 0 < d → d ≤ 1 →
      (2 * Real.pi)⁻¹ * Real.log (1 / d) < 1 / cutoffCoupling η v →
      1 / referenceCoupling η d v =
        1 / cutoffCoupling η v - (2 * Real.pi)⁻¹ * Real.log (1 / d) := by
  obtain ⟨v₁, _, hv₁, _, _, _, _, _, h⟩ := diskProblem η
  exact ⟨v₁, hv₁, fun hv hv₁' hd hd₁ hp => (h _ hv hv₁' _ hd hd₁ hp).1⟩

/-- The coupling decreases on passage to a smaller radius, as in the proof of Proposition 5.6.
The second conclusion identifies the loss of coupling with the endpoint factor. -/
public theorem coupling_at_radius {η : Mollifier} {u₀ d v r : ℝ}
    (h : WeakCoupling η u₀ d v) (hdr : d ≤ r) (hr₁ : r ≤ 1)
    (hid : ∀ {e : ℝ}, 0 < e → e ≤ 1 →
      (2 * Real.pi)⁻¹ * Real.log (1 / e) < 1 / cutoffCoupling η v →
      1 / referenceCoupling η e v =
        1 / cutoffCoupling η v - (2 * Real.pi)⁻¹ * Real.log (1 / e)) :
    WeakCoupling η u₀ (d / r) v ∧
      referenceCoupling η (d / r) v * gammaFactor η d v r = referenceCoupling η d v := by
  have hr := h.d_pos.trans_le hdr
  have he := div_pos h.d_pos hr
  have he₁ := (div_le_one₀ hr).2 hdr
  have hde : d ≤ d / r := (le_div_iff₀ hr).2 (mul_le_of_le_one_right h.d_pos.le hr₁)
  have hl := Real.log_le_log (one_div_pos.mpr he) (one_div_le_one_div_of_le h.d_pos hde)
  have hl' := mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ (2 * Real.pi)⁻¹)
  have hp := hl'.trans_lt h.below_pole
  have hdEq := hid h.d_pos h.d_le_one h.below_pole
  have heEq := hid he he₁ hp
  have hu : 0 < referenceCoupling η (d / r) v := by
    apply one_div_pos.mp
    rw [heEq]
    exact sub_pos.mpr hp
  have hle : referenceCoupling η (d / r) v ≤ referenceCoupling η d v := by
    apply (one_div_le_one_div h.coupling_pos hu).mp
    rw [hdEq, heEq]
    exact sub_le_sub_left hl' _
  refine ⟨⟨he, he₁, h.v_pos, hp, hu, hle.trans h.coupling_le⟩, ?_⟩
  have hlog : Real.log (1 / (d / r)) = Real.log (1 / d) - Real.log (1 / r) := by
    rw [show 1 / (d / r) = (1 / d) / (1 / r) by field_simp [h.d_pos.ne', hr.ne'],
      Real.log_div (one_div_ne_zero h.d_pos.ne') (one_div_ne_zero hr.ne')]
  rw [hlog] at heEq
  have hre : 1 / referenceCoupling η (d / r) v = 1 / referenceCoupling η d v +
      (2 * Real.pi)⁻¹ * Real.log (1 / r) := by linarith only [hdEq, heEq]
  simp only [gammaFactor, max_eq_left hdr]
  field_simp [hu.ne', h.coupling_pos.ne', Real.pi_ne_zero] at hre ⊢
  linear_combination -hre

end KPZ.Kernel
