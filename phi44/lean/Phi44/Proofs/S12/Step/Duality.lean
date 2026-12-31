module

public import Phi44.Defs.S12.Setup
import Phi44.Proofs.S12.Exist.Sobolev

/-! Form-resolvent symmetry and the norm test used at paper lines 4385–4388. -/

public section

open MeasureTheory
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace Phi44.Proofs.S12Step

open S12Exist

/-- Symmetry follows by using the two solutions as tests in each other's equations. -/
theorem resolvent_pairing {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : Measure (ι → ℝ)} {S : Set ((ι → ℝ) → ℂ)} {s : ℝ}
    {z u f w : (ι → ℝ) → ℂ} {G K : (ι → ℝ) → ι → ℂ}
    (hf : IsFormResolvent μ S s z f G) (hw : IsFormResolvent μ S s u w K) :
    l2Inner μ f u = l2Inner μ z w := by
  have h₁ := hf.2.2.2 w K hw.2.1 hw.2.2.1
  have h₂ := hw.2.2.2 f G hf.2.1 hf.2.2.1
  rw [l2InnerField_toLp hw.2.2.1.2.1 hf.2.2.1.2.1,
    l2Inner_toLp hw.2.2.1.1 hf.2.2.1.1, l2Inner_toLp hw.2.2.1.1 hf.1] at h₁
  rw [l2InnerField_toLp hf.2.2.1.2.1 hw.2.2.1.2.1,
    l2Inner_toLp hf.2.2.1.1 hw.2.2.1.1, l2Inner_toLp hf.2.2.1.1 hw.1] at h₂
  rw [l2Inner_toLp hf.2.2.1.1 hw.1, l2Inner_toLp hf.1 hw.2.2.1.1, ← h₂]
  simpa only [map_add, map_mul, map_sum, Complex.conj_ofReal, inner_conj_symm] using
    congrArg (starRingEnd ℂ) h₁

/-- The normalized error itself is an admissible test for the norm bound. -/
theorem norm_le_of_sector_tests {N : ℕ} [NeZero N] {μ : Measure (TorusField N)}
    {k : TorusSite N} {u : TorusField N → ℂ} {B : ℝ}
    (hu : u ∈ sectorPerp μ k) (hB : 0 ≤ B)
    (ht : ∀ z ∈ sectorPerp μ k, sqNorm μ z ≤ 1 → ‖l2Inner μ z u‖ ≤ B) :
    Real.sqrt (sqNorm μ u).toReal ≤ B := by
  obtain ⟨hY, hu, hsec, horth⟩ := hu
  let U := hu.toLp u
  have hn : Real.sqrt (sqNorm μ u).toReal = ‖U‖ := by
    rw [Lp.norm_toLp, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
    · norm_num [sqNorm, Real.sqrt_eq_rpow, ENNReal.toReal_rpow]
    · exact hu.aestronglyMeasurable
  rw [hn]
  by_cases h0 : ‖U‖ = 0
  · exact h0 ▸ hB
  have hpos : 0 < ‖U‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
  let a : ℂ := (‖U‖⁻¹ : ℝ)
  let z := fun φ => a * u φ
  have hz : MemLp z 2 μ := hu.const_mul a
  have hsecZ : InSector μ k z := by
    intro x
    filter_upwards [hsec x] with φ hφ
    dsimp [z]
    rw [hφ]
    ring
  have hsmul : hz.toLp z = a • U := by
    apply Lp.ext
    filter_upwards [hz.coeFn_toLp, hu.coeFn_toLp, Lp.coeFn_smul a U] with φ h₁ h₂ h₃
    rw [h₁, h₃]
    change a * u φ = a * (hu.toLp u) φ
    rw [h₂]
  have horthZ : l2Inner μ (wave k) z = 0 := by
    rw [l2Inner_toLp hY hz, hsmul, inner_smul_right, ← l2Inner_toLp hY hu, horth, mul_zero]
  have hnormZ : ‖hz.toLp z‖ = 1 := by
    rw [hsmul, norm_smul]
    dsimp only [a]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hpos.le),
      inv_mul_cancel₀ h0]
  have hsqZ : sqNorm μ z ≤ 1 := by
    have hz' : eLpNorm z 2 μ = 1 := by
      have hh := Lp.enorm_def (hz.toLp z)
      rw [eLpNorm_congr_ae hz.coeFn_toLp] at hh
      simpa [← ofReal_norm, hnormZ] using hh.symm
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)] at hz'
    rotate_left
    · exact hz.aestronglyMeasurable
    norm_num at hz'
    unfold sqNorm
    have hh := congrArg (fun r : ℝ≥0∞ => r ^ (2 : ℝ)) hz'
    rw [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one, ENNReal.one_rpow] at hh
    simpa only [ENNReal.rpow_natCast] using hh.le
  have htest := ht z ⟨hY, hz, hsecZ, horthZ⟩ hsqZ
  rw [l2Inner_toLp hz hu, hsmul, inner_smul_left, inner_self_eq_norm_sq_to_K,
    norm_mul] at htest
  dsimp only [a] at htest
  simp only [Complex.conj_ofReal, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hpos)] at htest
  rw [RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg U)] at htest
  calc
    ‖U‖ = ‖U‖⁻¹ * ‖U‖ ^ 2 := by field_simp
    _ ≤ B := htest

end Phi44.Proofs.S12Step
