module

public import Phi44.Statements.S1314.Kernel
public import Phi44.Statements.S12.Integration
import Phi44.Proofs.S1314.KTorus.SectorEnergy
import Phi44.Proofs.S1314.Columns.Energy
import Phi44.Proofs.S1314.Analytic.TorusForm
import Phi44.Proofs.S1314.Bridge.Intertwine
import Phi44.Proofs.S12.Exist.GibbsData
import Phi44.Proofs.S12.Lift.Sobolev
import Phi44.Proofs.S12.Locality.Weak
import Phi44.Proofs.S12.OneForm.L2Calculus

/-! The trial-function bounds and monotonicity in paper lines 4524–4527. -/

public section

open MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs.KTorus

variable {L : ℕ} [NeZero L]

omit [NeZero L] in
private theorem mean_modulus_ge_one {μ : Measure (TorusField L)} {F : TorusField L → ℂ}
    (hm : meanC μ F = 1) :
    1 ≤ ∫ z, ‖F z‖ ∂μ := by
  have h := norm_integral_le_integral_norm (μ := μ) F
  change ‖meanC μ F‖ ≤ _ at h
  simpa only [hm, norm_one] using h

omit [NeZero L] in
private theorem sqNorm_ge_one {μ : Measure (TorusField L)} [IsProbabilityMeasure μ]
    {F : TorusField L → ℂ} (hF : MemLp F 2 μ) (hm : meanC μ F = 1) :
    1 ≤ (sqNorm μ F).toReal := by
  have hi := OneForm.integrableNormSq hF
  have hLin : Integrable (fun z => 2 * ‖F z‖) μ := ((hF.integrable (by norm_num)).norm).const_mul _
  have hor : 0 ≤ ∫ z, (‖F z‖ - 1) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have hEq : (fun z => (‖F z‖ - 1) ^ 2) = fun z => ‖F z‖ ^ 2 - 2 * ‖F z‖ + 1 := by
    funext z
    ring
  have hsub : Integrable (fun z => ‖F z‖ ^ 2 - 2 * ‖F z‖) μ :=
    (hi.sub hLin).congr (ae_of_all _ fun z => Pi.sub_apply ..)
  rw [hEq, integral_add hsub (integrable_const _), integral_sub hi hLin,
    integral_const_mul, integral_const, probReal_univ, one_smul] at hor
  rw [sqNorm, OneForm.sqNormReal hF]
  linarith only [hor, mean_modulus_ge_one hm]

private theorem domain_constant (m g : ℝ) (hg : 0 < g) :
    HpFormDomain L (torusGibbs L m g) (fun _ => 1) (fun _ _ => 0) := by
  let μ := gibbsLaw (gibbsEnergy L m g)
  change HpFormDomain L μ (fun _ => 1) (fun _ _ => 0)
  have hd := Bridge.torus_density (L := L) m g hg
  have : IsProbabilityMeasure μ := hd.isProbabilityMeasure
  have hX : MemLp (fun z : TorusField L => z 0) 2 μ := by
    change MemLp (fun z : TorusField L => z 0) 2 (torusGibbs L m g)
    simpa only [pow_one] using S12Exist.torusPower_memLp m g hg hd (0 : TorusSite L) 1
  have hpart (i : TorusSite L) : partialAt (fun _ : TorusField L => (1 : ℂ)) i = fun _ => 0 := by
    funext z
    rw [partialAt, fderiv_const_apply, zero_apply]
  have hGrad : classicalGrad (fun _ : TorusField L => (1 : ℂ)) = fun _ _ => 0 := by
    funext z i
    exact congrFun (hpart i) z
  refine ⟨?_, ?_⟩
  · rw [← hGrad]
    exact Lift.weakGradOfDifferentiable (S12Exist.smoothEnergy m g).continuous hd
      (differentiable_const _) (memLp_const (μ := μ) _) (fun i => by
        rw [hpart i]
        exact memLp_const (μ := μ) _)
  · have hh := Complex.ofRealCLM.comp_memLp' hX
    change MemLp (fun z : TorusField L => (z 0 : ℂ)) 2 μ at hh
    simpa only [mul_one] using hh

omit [NeZero L] in
private theorem sqNorm_const_one {μ : Measure (TorusField L)} [IsProbabilityMeasure μ] :
    (sqNorm μ (fun _ => (1 : ℂ))).toReal = 1 := by
  rw [sqNorm, OneForm.sqNormReal (memLp_const (1 : ℂ))]
  simp only [norm_one, one_pow, integral_const, probReal_univ, one_smul]

private theorem phase_difference_sq (p : ℝ) :
    ‖(1 : ℂ) - Complex.exp (Complex.I * (p : ℂ))‖ ^ 2 = 2 * (1 - Real.cos p) := by
  have h := Complex.norm_exp (Complex.I * (p : ℂ))
  have hm : (Complex.I * (p : ℂ)).re = 0 := by simp
  have hn : ‖Complex.exp (Complex.I * (p : ℂ))‖ ^ 2 = 1 := by
    rw [h, hm, Real.exp_zero, one_pow]
  have hRe : (Complex.exp (Complex.I * (p : ℂ))).re = Real.cos p := by
    rw [mul_comm, Complex.exp_mul_I]
    simp [Complex.cos_ofReal_re]
  have he (z : ℂ) : ‖(1 : ℂ) - z‖ ^ 2 = 1 + ‖z‖ ^ 2 - 2 * z.re := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im]
    ring
  rw [he, hn, hRe]
  ring

private theorem hpForm_const_one (m g : ℝ) (hg : 0 < g) (p : Fin 4 → ℝ) :
    hpForm L (torusGibbs L m g) m g p (fun _ => 1) (fun _ _ => 0) =
      latticeSymbol p + m + 3 * g * ∫ z, z 0 ^ 2 ∂torusGibbs L m g := by
  let μ := torusGibbs L m g
  have hd := Bridge.torus_density (L := L) m g hg
  have : IsProbabilityMeasure μ := hd.isProbabilityMeasure
  have hi : Integrable (fun z : TorusField L => z 0 ^ 2) μ :=
    (S12Exist.torusPower_memLp m g hg hd (0 : TorusSite L) 2).integrable (by norm_num)
  have he (k : Fin 4) :
      (sqNorm μ (fun _ => 1 - Complex.exp (Complex.I * (p k : ℂ)))).toReal =
        2 * (1 - Real.cos (p k)) := by
    rw [sqNorm, OneForm.sqNormReal (memLp_const _), phase_difference_sq, integral_const,
      probReal_univ, one_smul]
  change hpForm L μ m g p (fun _ => 1) (fun _ _ => 0) = _
  unfold hpForm
  simp only [sqNormField, enorm_zero, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero,
    lintegral_zero, ENNReal.toReal_zero, norm_one, one_pow, mul_one, zero_add, torusShift]
  simp_rw [he]
  have hp : (∫ z, m + 3 * g * z 0 ^ 2 ∂μ) = m + 3 * g * ∫ z, z 0 ^ 2 ∂μ := by
    rw [integral_add (integrable_const _) (hi.const_mul _), integral_const_mul, integral_const,
      probReal_univ, one_smul]
  rw [hp, latticeSymbol, Finset.mul_sum]
  ring

omit [NeZero L] in
private theorem sqNorm_scale {μ : Measure (TorusField L)} {F : TorusField L → ℂ}
    (hF : MemLp F 2 μ) (a : ℂ) :
    (sqNorm μ (fun z => a * F z)).toReal = ‖a‖ ^ 2 * (sqNorm μ F).toReal := by
  rw [sqNorm, OneForm.sqNormReal (hF.const_mul a), sqNorm, OneForm.sqNormReal hF]
  simp only [norm_mul, mul_pow, integral_const_mul]

private theorem scale_formDomain {μ : Measure (TorusField L)} {F G}
    (h : HpFormDomain L μ F G) (a : ℂ) :
    HpFormDomain L μ (fun z => a * F z) (fun z i => a * G z i) :=
  ⟨locality_weakGrad_mul h.1 a, (h.2.const_mul a).ae_eq (ae_of_all _ fun z => mul_left_comm a (z 0 : ℂ) (F z))⟩

private theorem hpForm_scale (m g : ℝ) (p : Fin 4 → ℝ) {F G}
    (h : HpFormDomain L (torusGibbs L m g) F G) (a : ℂ) :
    hpForm L (torusGibbs L m g) m g p (fun z => a * F z) (fun z i => a * G z i) =
      ‖a‖ ^ 2 * hpForm L (torusGibbs L m g) m g p F G := by
  let μ := torusGibbs L m g
  have hGr : (sqNormField μ (fun z i => a * G z i)).toReal = ‖a‖ ^ 2 * (sqNormField μ G).toReal := by
    rw [Columns.site_norm_sq (fun i => (h.1.2.1 i).const_mul a), Columns.site_norm_sq h.1.2.1]
    simp_rw [sqNorm_scale (h.1.2.1 _), Finset.mul_sum]
  have hB (k : Fin 4) : (sqNorm μ (fun z =>
      a * F z - Complex.exp (Complex.I * (p k : ℂ)) *
        torusShift L (unitSite k) (fun w => a * F w) z)).toReal =
      ‖a‖ ^ 2 * (sqNorm μ (fun z => F z - Complex.exp (Complex.I * (p k : ℂ)) *
        torusShift L (unitSite k) F z)).toReal := by
    have hF : MemLp (fun z => F z - Complex.exp (Complex.I * (p k : ℂ)) *
        torusShift L (unitSite k) F z) 2 μ :=
      h.1.1.sub ((h.1.1.comp_measurePreserving
        (measurePreserving_torusGibbs_shift m g (unitSite k))).const_mul _)
    have hz : (fun z => a * F z - Complex.exp (Complex.I * (p k : ℂ)) *
        torusShift L (unitSite k) (fun w => a * F w) z) = fun z => a *
          (F z - Complex.exp (Complex.I * (p k : ℂ)) * torusShift L (unitSite k) F z) := by
      funext z
      simp only [torusShift]
      ring
    rw [hz, sqNorm_scale hF a]
  have hp : (∫ z, (m + 3 * g * z 0 ^ 2) * ‖a * F z‖ ^ 2 ∂μ) =
      ‖a‖ ^ 2 * ∫ z, (m + 3 * g * z 0 ^ 2) * ‖F z‖ ^ 2 ∂μ := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with z
    rw [norm_mul, mul_pow, mul_left_comm]
  change hpForm L μ m g p _ _ = ‖a‖ ^ 2 * hpForm L μ m g p F G
  simp only [hpForm, hGr, hB, hp, ← Finset.mul_sum]
  ring

@[expose] noncomputable def formValues (m g s : ℝ) (p : Fin 4 → ℝ) : Set ℝ :=
  {v | ∃ F G, HpFormDomain L (torusGibbs L m g) F G ∧ meanC (torusGibbs L m g) F = 1 ∧
     v = hpForm L (torusGibbs L m g) m g p F G + s * (sqNorm (torusGibbs L m g) F).toReal}

theorem torus_formMinimum_bounds (hOne : OneFormIdentity.Stmt) (m g : ℝ) (hg : 0 < g)
    {s A : ℝ} (hs : 0 ≤ s) (p : Fin 4 → ℝ)
    (hA : IsLeast (formValues (L := L) m g s p) A) :
    s ≤ A ∧ A ≤ s + latticeSymbol p + m + 3 * g * ∫ z, z 0 ^ 2 ∂torusGibbs L m g := by
  let μ := torusGibbs L m g
  have : IsProbabilityMeasure μ := (Bridge.torus_density (L := L) m g hg).isProbabilityMeasure
  obtain ⟨F, G, hF, hm, hmin⟩ := hA.1
  have hn := sqNorm_ge_one hF.1.1 hm
  obtain ⟨_, _, hle, hpos⟩ := hpForm_absFun_le hOne m g hg p hF
  have hdom := domain_constant (L := L) m g hg
  have hmean : meanC μ (fun _ => 1) = 1 := by
    rw [meanC, integral_const, probReal_univ, one_smul]
  have hu := hA.2 ⟨_, _, hdom, hmean, rfl⟩
  rw [hpForm_const_one m g hg p, sqNorm_const_one, mul_one] at hu
  constructor
  · have hh := mul_le_mul_of_nonneg_left hn hs
    linarith only [hmin, hh, hle, hpos]
  · linarith only [hu]

theorem torus_formMinimum_le_momentum (hOne : OneFormIdentity.Stmt) (m g : ℝ) (hg : 0 < g)
    {s A₀ A : ℝ} (hs : 0 ≤ s) (p : Fin 4 → ℝ)
    (h₀ : IsLeast (formValues (L := L) m g s 0) A₀)
    (hA : IsLeast (formValues (L := L) m g s p) A) :
    A₀ ≤ A := by
  let μ := torusGibbs L m g
  obtain ⟨F, G, hF, hm, hmin⟩ := hA.1
  obtain ⟨V, hV, hle, hpos⟩ := hpForm_absFun_le hOne m g hg p hF
  let b := ∫ z, ‖F z‖ ∂μ
  have hb : 1 ≤ b := mean_modulus_ge_one hm
  let c : ℂ := ((b⁻¹ : ℝ) : ℂ)
  have hc : ‖c‖ ^ 2 ≤ 1 := by
    have hbi := inv_le_one_of_one_le₀ hb
    rw [show ‖c‖ = b⁻¹ by
      rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (zero_le_one.trans hb))]]
    exact (pow_le_pow_left₀ (inv_nonneg.mpr (zero_le_one.trans hb)) hbi 2).trans_eq (one_pow _)
  have hv := scale_formDomain hV c
  have hmean : meanC μ (fun z => c * absFun F z) = 1 := by
    rw [meanC, integral_const_mul]
    simp only [absFun, integral_complex_ofReal, c, ← Complex.ofReal_mul]
    change ((b⁻¹ * b : ℝ) : ℂ) = 1
    rw [inv_mul_cancel₀ (zero_lt_one.trans_le hb).ne', Complex.ofReal_one]
  have hnorm : (sqNorm μ (absFun F)).toReal = (sqNorm μ F).toReal := by
    rw [sqNorm, OneForm.sqNormReal hV.1.1, sqNorm, OneForm.sqNormReal hF.1.1]
    simp only [absFun, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  have he := h₀.2 ⟨_, _, hv, hmean, rfl⟩
  rw [hpForm_scale m g 0 hV c, sqNorm_scale hV.1.1 c, hnorm] at he
  have hq : 0 ≤ hpForm L μ m g 0 (absFun F) V + s * (sqNorm μ F).toReal :=
    add_nonneg hpos (mul_nonneg hs ENNReal.toReal_nonneg)
  have hh := mul_le_mul_of_nonneg_right hc hq
  rw [one_mul, mul_add, mul_left_comm (‖c‖ ^ 2) s] at hh
  linarith only [he, hh, hle, hmin]

theorem torus_formMinimum_mono_rate (m g : ℝ) {s s' A A' : ℝ} (h : s' ≤ s)
    (p : Fin 4 → ℝ) (hA : IsLeast (formValues (L := L) m g s p) A)
    (hA' : IsLeast (formValues (L := L) m g s' p) A') : A' ≤ A := by
  obtain ⟨F, G, hF, hm, hmin⟩ := hA.1
  have hf := hA'.2 ⟨F, G, hF, hm, rfl⟩
  rw [hmin]
  exact hf.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right h ENNReal.toReal_nonneg))

end Phi44.Proofs.KTorus
