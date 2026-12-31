module

public import Phi44.Statements.S1314.Kernel
public import Phi44.Statements.S12.Integration
public import Phi44.Defs.S1314.Corrector
import Phi44.Proofs.S1314.Analytic.TorusForm
import Phi44.Proofs.S1314.KTorus.WeakModulus
import Phi44.Proofs.S1314.Bridge.Intertwine
import Phi44.Proofs.S12.Exist.GibbsData
import Phi44.Proofs.S1314.Analytic.FormPermutation
import Phi44.Proofs.S1314.Columns.Energy
import Phi44.Proofs.S1314.Columns.Bonds
import Phi44.Proofs.S1314.HRes.Form
import Phi44.Proofs.S12.Locality.Weak
import Phi44.Proofs.S12.OneForm.L2Calculus

/-! The form of the one-form Witten Laplacian on a momentum sector,
as in paper lines 4502–4507. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal ComplexConjugate

namespace Phi44.Proofs.KTorus

variable {L : ℕ} [NeZero L]

/-- Lift a scalar function on the fields to a vector field with a Bloch phase. -/
noncomputable def sectorLift (χ : TorusSite L → ℂ) (F : TorusField L → ℂ) :
    TorusField L → TorusSite L → ℂ := fun z x => χ x * torusShift L x F z

/-- Weak derivatives of the lifted field, transported by the site shifts. -/
noncomputable def sectorLiftGrad (χ : TorusSite L → ℂ) (G : TorusField L → TorusSite L → ℂ) :
    TorusSite L → TorusField L → TorusSite L → ℂ :=
  fun x z y => χ x * torusShift L x G z (y - x)

theorem sectorLift_domain (m g : ℝ) (χ : TorusSite L → ℂ)
    {F G} (h : HpFormDomain L (torusGibbs L m g) F G) :
    HVecDomain (torusGibbs L m g) (sectorLift χ F) (sectorLiftGrad χ G) := by
  intro x
  have hp := measurePreserving_torusGibbs_shift m g x
  let e := (Equiv.addRight x).symm
  have he (y : TorusSite L) : e y = y - x := by
    simp only [e, Equiv.addRight_symm_apply, sub_eq_add_neg]
  have hE (y : TorusSite L) : e.symm y = y + x := rfl
  have hw := isWeakGrad_comp_fieldPerm e (by simpa only [hE] using hp) h.1
  refine ⟨?_, ?_⟩
  · change IsWeakGrad (torusGibbs L m g) (fun z => χ x * F (fun y => z (y + x)))
      (fun z y => χ x * G (fun j => z (j + x)) (y - x))
    simpa only [he, hE] using locality_weakGrad_mul hw (χ x)
  · have hh := (h.2.comp_measurePreserving hp).const_mul (χ x)
    refine hh.ae_eq (ae_of_all _ fun z => ?_)
    change χ x * ((z (0 + x) : ℂ) * torusShift L x F z) =
      (z x : ℂ) * sectorLift χ F z x
    rw [zero_add, sectorLift, mul_left_comm]

private theorem integral_shift {β : Type*} [NormedAddCommGroup β] [NormedSpace ℝ β]
    (m g : ℝ) (x : TorusSite L) {f : TorusField L → β}
    (hf : AEStronglyMeasurable f (torusGibbs L m g)) :
    (∫ z, torusShift L x f z ∂torusGibbs L m g) = ∫ z, f z ∂torusGibbs L m g := by
  let μ := torusGibbs L m g
  let e (z : TorusField L) y := z (y + x)
  have he : MeasurePreserving e μ μ := measurePreserving_torusGibbs_shift m g x
  exact (integral_map he.measurable.aemeasurable (he.map_eq.symm ▸ hf)).symm.trans
    (by rw [he.map_eq])

private theorem phase_norm (p : ℝ) : ‖Complex.exp (Complex.I * (p : ℂ))‖ = 1 := by
  rw [Complex.norm_exp, Complex.mul_re]
  simp only [Complex.I_re, Complex.ofReal_im, zero_mul, mul_zero, sub_zero, Real.exp_zero]

theorem sectorLift_mass (m g : ℝ) {χ : TorusSite L → ℂ} (hχ : ∀ x, ‖χ x‖ = 1)
    {F G} (h : HpFormDomain L (torusGibbs L m g) F G) :
    (l2InnerField (torusGibbs L m g) (sectorLift χ F) (sectorLift χ F)).re =
      (Fintype.card (TorusSite L) : ℝ) * (sqNorm (torusGibbs L m g) F).toReal := by
  let μ := torusGibbs L m g
  have hu := sectorLift_domain m g χ h
  rw [Columns.field_self_re (fun x => (hu x).1.1), Columns.site_norm_sq (fun x => (hu x).1.1)]
  have he (x : TorusSite L) :
      (sqNorm μ (fun z => sectorLift χ F z x)).toReal = (sqNorm μ F).toReal := by
    rw [sqNorm, OneForm.sqNormReal (hu x).1.1, sqNorm, OneForm.sqNormReal h.1.1]
    have hEq (z : TorusField L) : ‖sectorLift χ F z x‖ ^ 2 =
        torusShift L x (fun y => ‖F y‖ ^ 2) z := by
      simp only [sectorLift, norm_mul, hχ x, one_mul, torusShift]
    simp_rw [hEq]
    exact integral_shift m g x (OneForm.integrableNormSq h.1.1).aestronglyMeasurable
  change (∑ x, (sqNorm μ (fun z => sectorLift χ F z x)).toReal) = _
  simp only [he, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, μ]

theorem sectorLift_energy (m g : ℝ) {χ : TorusSite L → ℂ} (p : Fin 4 → ℝ)
    (hχ : ∀ x, ‖χ x‖ = 1)
    (hphase : ∀ x k, χ (x + unitSite k) = χ x * Complex.exp (Complex.I * (p k : ℂ)))
    {F G} (h : HpFormDomain L (torusGibbs L m g) F G) :
    (hForm (torusGibbs L m g) m g (sectorLift χ F) (sectorLiftGrad χ G)
      (sectorLift χ F) (sectorLiftGrad χ G)).re =
      (Fintype.card (TorusSite L) : ℝ) * hpForm L (torusGibbs L m g) m g p F G := by
  let μ := torusGibbs L m g
  let u := sectorLift χ F
  let U := sectorLiftGrad χ G
  have hdom : HVecDomain μ u U := sectorLift_domain m g χ h
  have hGr (x y : TorusSite L) :
      (∫ z, ‖U x z y‖ ^ 2 ∂μ) = ∫ z, ‖G z (y - x)‖ ^ 2 ∂μ := by
    have he (z : TorusField L) : ‖U x z y‖ ^ 2 =
        torusShift L x (fun a => ‖G a (y - x)‖ ^ 2) z := by
      simp only [U, sectorLiftGrad, norm_mul, hχ x, one_mul, torusShift]
    simp_rw [he]
    exact integral_shift m g x (OneForm.integrableNormSq (h.1.2.1 (y - x))).aestronglyMeasurable
  have hGr' (x : TorusSite L) : (l2InnerField μ (U x) (U x)).re = (sqNormField μ G).toReal := by
    rw [Columns.field_self_re (hdom x).1.2.1, Columns.site_norm_sq (hdom x).1.2.1,
      Columns.site_norm_sq h.1.2.1]
    simp only [sqNorm, OneForm.sqNormReal ((hdom x).1.2.1 _), OneForm.sqNormReal (h.1.2.1 _), hGr]
    exact Equiv.sum_comp (Equiv.subRight x) (fun y => ∫ z, ‖G z y‖ ^ 2 ∂μ)
  let M (z : TorusField L) (x : TorusSite L) := (m + 3 * g * z x ^ 2) * ‖u z x‖ ^ 2
  let D (z : TorusField L) (x : TorusSite L) (k : Fin 4) := ‖u z (x + unitSite k) - u z x‖ ^ 2
  let fpot (z : TorusField L) := (m + 3 * g * z 0 ^ 2) * ‖F z‖ ^ 2
  let B (k : Fin 4) (z : TorusField L) :=
    F z - Complex.exp (Complex.I * (p k : ℂ)) * torusShift L (unitSite k) F z
  have hpot : Integrable fpot μ := by
    have hi := ((OneForm.integrableNormSq h.1.1).const_mul m).add
      ((OneForm.integrableNormSq h.2).const_mul (3 * g))
    refine hi.congr (ae_of_all _ fun z => ?_)
    simp only [Pi.add_apply, fpot, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    ring
  have hB (k : Fin 4) : MemLp (B k) 2 μ :=
    h.1.1.sub ((h.1.1.comp_measurePreserving (measurePreserving_torusGibbs_shift m g (unitSite k))).const_mul _)
  have hM (x : TorusSite L) (z : TorusField L) : M z x = torusShift L x fpot z := by
    simp only [M, fpot, u, sectorLift, norm_mul, hχ x, one_mul, torusShift, zero_add]
  have hD (x : TorusSite L) (k : Fin 4) (z : TorusField L) : D z x k =
      torusShift L x (fun a => ‖B k a‖ ^ 2) z := by
    have hz : u z (x + unitSite k) - u z x =
        -(χ x * torusShift L x (B k) z) := by
      simp only [u, sectorLift, hphase, B, torusShift, ← add_assoc]
      have harg : (fun y => z (y + x + unitSite k)) = fun y => z (y + unitSite k + x) := by
        funext y
        rw [add_right_comm]
      rw [harg]
      ring
    simp only [D, hz, norm_neg, norm_mul, hχ x, one_mul, torusShift]
  have hiM (x : TorusSite L) : Integrable (fun z => M z x) μ :=
    ((measurePreserving_torusGibbs_shift m g x).integrable_comp_of_integrable hpot).congr
      (ae_of_all _ fun z => (hM x z).symm)
  have hiD (x : TorusSite L) (k : Fin 4) : Integrable (fun z => D z x k) μ :=
    ((measurePreserving_torusGibbs_shift m g x).integrable_comp_of_integrable
      (OneForm.integrableNormSq (hB k))).congr (ae_of_all _ fun z => (hD x k z).symm)
  have hMat (z : TorusField L) :
      (∑ x, ∑ y, conj (u z x) * (gibbsHessian L m g z x y : ℂ) * u z y).re =
        (∑ x, M z x) + ∑ x, ∑ k, D z x k := by
    rw [Columns.hessian_bond_form, Complex.add_re, Complex.re_sum, Complex.re_sum]
    congr 1
    · refine Finset.sum_congr rfl fun x _ => ?_
      rw [mul_comm (conj (u z x)) _, mul_assoc, Complex.conj_mul', ← Complex.ofReal_pow,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_re, zero_mul, sub_zero]
    · refine Finset.sum_congr rfl fun x _ => ?_
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hMi (x : TorusSite L) : (∫ z, M z x ∂μ) = ∫ z, fpot z ∂μ := by
    simp_rw [hM x]
    exact integral_shift m g x hpot.aestronglyMeasurable
  have hDi (x : TorusSite L) (k : Fin 4) :
      (∫ z, D z x k ∂μ) = (sqNorm μ (B k)).toReal := by
    rw [sqNorm, OneForm.sqNormReal (hB k)]
    simp_rw [hD x k]
    exact integral_shift m g x (OneForm.integrableNormSq (hB k)).aestronglyMeasurable
  change (hForm μ m g u U u U).re = _
  have hRe : (∫ z, ∑ x, ∑ y, conj (u z x) * (gibbsHessian L m g z x y : ℂ) * u z y ∂μ).re =
      ∫ z, (∑ x, ∑ y, conj (u z x) * (gibbsHessian L m g z x y : ℂ) * u z y).re ∂μ :=
    (integral_re (𝕜 := ℂ) (HRes.hres_hessian_integrable m g hdom hdom)).symm
  rw [hForm, Complex.add_re, Complex.re_sum, hRe]
  simp_rw [hGr', hMat]
  rw [integral_add (integrable_finsetSum _ fun x _ => hiM x)
    (integrable_finsetSum _ fun x _ => integrable_finsetSum _ fun k _ => hiD x k),
    integral_finsetSum _ (fun x _ => hiM x),
    integral_finsetSum _ (fun x _ => integrable_finsetSum _ fun k _ => hiD x k)]
  have hS (x : TorusSite L) := integral_finsetSum Finset.univ (fun k _ => hiD x k)
  simp_rw [hS, hMi, hDi]
  simp only [hpForm, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  change _ = _ * ((sqNormField μ G).toReal + (∫ z, fpot z ∂μ) +
    ∑ k, (sqNorm μ (B k)).toReal)
  ring

theorem hpForm_nonneg_of_sector (hOne : OneFormIdentity.Stmt) (m g : ℝ) (hg : 0 < g)
    {χ : TorusSite L → ℂ} (p : Fin 4 → ℝ)
    (hχ : ∀ x, ‖χ x‖ = 1)
    (hphase : ∀ x k, χ (x + unitSite k) = χ x * Complex.exp (Complex.I * (p k : ℂ)))
    {F G} (h : HpFormDomain L (torusGibbs L m g) F G) :
    0 ≤ hpForm L (torusGibbs L m g) m g p F G := by
  have hn := Columns.hForm_nonneg hOne m g hg (sectorLift_domain m g χ h)
  rw [sectorLift_energy m g p hχ hphase h] at hn
  exact nonneg_of_mul_nonneg_right hn (Nat.cast_pos.mpr Fintype.card_pos)

omit [NeZero L] in
private theorem sqNorm_le_of_norm_le {μ : Measure (TorusField L)}
    {F F' : TorusField L → ℂ} (hF : MemLp F 2 μ) (hF' : MemLp F' 2 μ)
    (hle : ∀ z, ‖F' z‖ ≤ ‖F z‖) : (sqNorm μ F').toReal ≤ (sqNorm μ F).toReal := by
  rw [sqNorm, sqNorm, OneForm.sqNormReal hF, OneForm.sqNormReal hF']
  exact integral_mono (OneForm.integrableNormSq hF') (OneForm.integrableNormSq hF)
    (fun z => pow_le_pow_left₀ (norm_nonneg _) (hle z) 2)

/-- The torus diamagnetic inequality, (e.absF), for all real momenta. -/
theorem hpForm_absFun_le (hOne : OneFormIdentity.Stmt) (m g : ℝ) (hg : 0 < g)
    (p : Fin 4 → ℝ) {F G} (h : HpFormDomain L (torusGibbs L m g) F G) :
    ∃ V, HpFormDomain L (torusGibbs L m g) (absFun F) V ∧
      hpForm L (torusGibbs L m g) m g 0 (absFun F) V ≤ hpForm L (torusGibbs L m g) m g p F G ∧
      0 ≤ hpForm L (torusGibbs L m g) m g 0 (absFun F) V := by
  let μ := torusGibbs L m g
  obtain ⟨V, hV, hVle⟩ := weakGrad_absFun (S12Exist.smoothEnergy (L := L) m g).continuous
    (Bridge.torus_density m g hg) h.1
  change IsWeakGrad μ (absFun F) V at hV
  have hn (z : TorusField L) : ‖absFun F z‖ = ‖F z‖ := by
    simp only [absFun, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  have hw : HpFormDomain L μ (absFun F) V := by
    refine ⟨hV, h.2.mono ?_ ?_⟩
    · exact (((continuous_apply (0 : TorusSite L)).measurable.aemeasurable.complex_ofReal).mul
        hV.1.aemeasurable).aestronglyMeasurable
    · exact ae_of_all _ fun z => by simp only [norm_mul, hn, le_refl]
  refine ⟨V, hw, ?_, hpForm_nonneg_of_sector hOne m g hg (χ := fun _ => 1) 0
    (fun _ => norm_one) (by simp) hw⟩
  have hGr : (sqNormField μ V).toReal ≤ (sqNormField μ G).toReal := by
    rw [Columns.site_norm_sq hV.2.1, Columns.site_norm_sq h.1.2.1]
    exact Finset.sum_le_sum fun i _ => sqNorm_le_of_norm_le (h.1.2.1 i) (hV.2.1 i) (fun z => hVle z i)
  have hB (k : Fin 4) :
      (sqNorm μ (fun z => absFun F z - torusShift L (unitSite k) (absFun F) z)).toReal ≤
        (sqNorm μ (fun z => F z - Complex.exp (Complex.I * (p k : ℂ)) *
          torusShift L (unitSite k) F z)).toReal := by
    have hs := measurePreserving_torusGibbs_shift (L := L) m g (unitSite k)
    refine sqNorm_le_of_norm_le (h.1.1.sub ((h.1.1.comp_measurePreserving hs).const_mul _))
      (hV.1.sub (hV.1.comp_measurePreserving hs)) fun z => ?_
    have he := abs_norm_sub_norm_le (F z)
      (Complex.exp (Complex.I * (p k : ℂ)) * torusShift L (unitSite k) F z)
    simp only [norm_mul, phase_norm, one_mul] at he
    simpa only [torusShift, absFun, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using he
  have hs := Finset.sum_le_sum (s := Finset.univ) fun k _ => hB k
  unfold hpForm
  simp only [Pi.zero_apply, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, hn]
  exact add_le_add (add_le_add hGr le_rfl) hs

end Phi44.Proofs.KTorus
