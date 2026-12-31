module

public import Phi44.Defs.S8a.StepObjects
public import Phi44.Defs.S8a.Coords
import Phi44.Proofs.S7.Entry.Jets
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Ring

/-! # Averaging the Hessian in the one-step expansion

The four terms of the differentiated expansion are integrated using
their respective integrability witnesses (paper lines 2033 and 2053).
-/

open Finset Matrix MeasureTheory
open scoped ContDiff

namespace Phi44.Proofs

variable {N : ℕ} [NeZero N]

/-- The Hessian of the quadratic form with a symmetric matrix. -/
private theorem stepCCont_quadratic_hessian (A : Matrix (TorusSite N) (TorusSite N) ℝ)
    (hA : A.IsSymm) (φ : TorusField N) (x y : TorusSite N) :
    hessian (fun z : TorusField N => 1 / 2 * (z ⬝ᵥ (A *ᵥ z))) φ x y = A x y := by
  have he : (fun z : TorusField N => 1 / 2 * (z ⬝ᵥ (A *ᵥ z))) = Entry.siteEnergy A (fun _ => 0) := by
    funext z
    simp [Entry.siteEnergy, div_eq_mul_inv, mul_comm]
  rw [he]
  change iteratedFDeriv ℝ 2 (Entry.siteEnergy A (fun _ => 0)) φ
    (fun i => Pi.single (![x, y] i) 1) = _
  rw [Entry.siteEnergy_second A contDiff_const]
  simp [dotProduct, mulVec, Pi.single_apply, hA.apply y x]

public theorem stepCCont_quadratic_smooth
    (A : Matrix (TorusSite N) (TorusSite N) ℝ) :
    ContDiff ℝ ∞ (fun z : TorusField N => 1 / 2 * (z ⬝ᵥ (A *ᵥ z))) := by
  have he : (fun z : TorusField N => 1 / 2 * (z ⬝ᵥ (A *ᵥ z))) =
      Entry.siteEnergy A (fun _ => 0) := by
    funext z
    simp [Entry.siteEnergy, div_eq_mul_inv, mul_comm]
  rw [he]
  exact Entry.siteEnergy_contDiff A contDiff_const

/-- Average the second derivative of the four-term expansion. -/
private theorem stepCCont_average_hessian {μ : Measure (TorusField N)} [IsProbabilityMeasure μ]
    {H Q M V E : TorusField N → ℝ} (hQ : ContDiff ℝ 2 Q) (hM : ContDiff ℝ 2 M)
    (hV : ContDiff ℝ 2 V) (hE : ContDiff ℝ 2 E)
    (hexp : H = fun z => Q z + M z - (1 / 2 : ℝ) * V z + E z)
    (x y : TorusSite N) {q : ℝ} (hq : ∀ φ, hessian Q φ x y = q)
    (hMi : Integrable (fun φ => hessian M φ x y) μ)
    (hVi : Integrable (fun φ => hessian V φ x y) μ)
    (hEi : Integrable (fun φ => hessian E φ x y) μ) :
    (∫ φ, hessian H φ x y ∂μ) - q =
      (∫ φ, hessian M φ x y ∂μ) - (1 / 2 : ℝ) * (∫ φ, hessian V φ x y ∂μ) +
        ∫ φ, hessian E φ x y ∂μ := by
  have hpoint (φ : TorusField N) :
      hessian H φ x y = q + hessian M φ x y -
        (1 / 2 : ℝ) * hessian V φ x y + hessian E φ x y := by
    rw [← hq φ, hexp]
    simp only [hessian, Matrix.of_apply, derivEntry]
    have hV' := hV.const_smul (1 / 2 : ℝ)
    simp only [← smul_eq_mul] at hV' ⊢
    rw [fun_iteratedFDeriv_add_apply ((hQ.add hM).sub hV').contDiffAt hE.contDiffAt,
      _root_.add_apply,
      fun_iteratedFDeriv_sub_apply (hQ.add hM).contDiffAt hV'.contDiffAt,
      _root_.sub_apply,
      fun_iteratedFDeriv_add_apply hQ.contDiffAt hM.contDiffAt,
      _root_.add_apply,
      iteratedFDeriv_const_smul_apply' hV.contDiffAt, _root_.smul_apply]
  simp_rw [hpoint]
  have hqi : Integrable (fun _ : TorusField N => q) μ := integrable_const _
  have hVi' := hVi.const_mul (1 / 2 : ℝ)
  have ha := integral_add ((hqi.add hMi).sub hVi') hEi
  have hb := integral_sub (hqi.add hMi) hVi'
  have hc := integral_add hqi hMi
  simp only [Pi.add_apply, Pi.sub_apply] at ha hb hc
  rw [ha, hb, hc, integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul, integral_const_mul]
  ring

/-- A two-slot transport is the corresponding matrix congruence. -/
public theorem stepCCont_contract_two {P : ℕ} [NeZero P]
    (J : Matrix (TorusSite N) (TorusSite P) ℝ)
    (F : Matrix (TorusSite N) (TorusSite N) ℝ) (x y : TorusSite P) :
    contract (fun _ : Fin 2 => J) (fun zs => F (zs 0) (zs 1)) ![x, y] =
      (Jᵀ * F * J) x y := by
  unfold contract
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← Equiv.sum_comp (finTwoArrowEquiv (TorusSite N)).symm]
  simp only [Fintype.sum_prod_type, Matrix.mul_apply, Matrix.transpose_apply]
  rw [sum_comm]
  simp_rw [sum_mul]
  apply sum_congr rfl
  intro v _
  apply sum_congr rfl
  intro u _
  change F u v * (J u x * J v y) = J u x * F u v * J v y
  ring

variable {b m : ℕ} [NeZero b] {ν t : ℝ}

public theorem stepCCont_refLaw_probability :
    IsProbabilityMeasure (refLaw b m N ν t) := by
  unfold refLaw
  exact (Measure.isProbabilityMeasure_map_iff (PiLp.continuous_ofLp 2 _).measurable.aemeasurable).2 inferInstance

/-- Subtracting the reference quadratic subtracts its matrix from the average
under the same reference law. -/
private theorem stepCCont_avg_stepV {H : TorusField N → ℝ} (hH : ContDiff ℝ 2 H)
    (hC : (refCov b m N ν t).PosDef) (x y : TorusSite N)
    (hi : Integrable (fun z => hessian H z x y) (refLaw b m N ν t)) :
    refAvgHessian b m N ν t (stepV b m N ν t H) x y = coordB b m N t H ν x y := by
  let A := (refCov b m N ν t)⁻¹
  have hA : A.IsSymm := (Matrix.isHermitian_iff_isSymm.mp hC.isHermitian).inv
  have hQ : ContDiff ℝ 2 (refQuad b m N ν t) :=
    (stepCCont_quadratic_smooth A).of_le (by simp)
  have he (z : TorusField N) : hessian (stepV b m N ν t H) z x y =
      hessian H z x y - A x y := by
    unfold stepV
    simp only [hessian, of_apply, derivEntry]
    rw [fun_iteratedFDeriv_sub_apply (hH.sub (contDiff_const (c := H 0))).contDiffAt hQ.contDiffAt,
      _root_.sub_apply, fun_iteratedFDeriv_sub_apply hH.contDiffAt (contDiffAt_const (c := H 0)),
      _root_.sub_apply, iteratedFDeriv_succ_const]
    simp only [Pi.zero_apply, _root_.zero_apply, sub_zero]
    exact congrArg (hessian H z x y - ·) (stepCCont_quadratic_hessian A hA z x y)
  let := stepCCont_refLaw_probability (b := b) (m := m) (N := N) (ν := ν) (t := t)
  simp only [coordB, refAvgHessian, Matrix.sub_apply, of_apply, he]
  have hsub := integral_sub hi (integrable_const (A x y))
  rw [hsub, integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]

/-- The averaged Hessian at the original stiffness, with the conditional
mean treated as a single perturbation in Lemma 8.6 (iii).
The last two terms are the Wick variance and the error of line 2033. -/
public theorem stepCCont_averaged_expansion {P : ℕ} [NeZero P]
    {H : TorusField N → ℝ} {H' U V E : TorusField P → ℝ}
    (J : Matrix (TorusSite N) (TorusSite P) ℝ) {t' γ : ℝ}
    (hC : (refCov b m N ν t).PosDef) (hC' : (refCov b (m + 1) P ν t').PosDef)
    (hH : ContDiff ℝ 2 H)
    (hU : ContDiff ℝ 2 U) (hV : ContDiff ℝ 2 V) (hE : ContDiff ℝ 2 E)
    (hexp : H' = fun z => refQuad b (m + 1) P ν t' z + U z - (1 / 2 : ℝ) * V z + E z)
    (hiH : ∀ x y, Integrable (fun z => hessian H z x y) (refLaw b m N ν t))
    (hiU : ∀ x y, Integrable (fun z => hessian U z x y) (refLaw b (m + 1) P ν t'))
    (hiV : ∀ x y, Integrable (fun z => hessian V z x y) (refLaw b (m + 1) P ν t'))
    (hiE : ∀ x y, Integrable (fun z => hessian E z x y) (refLaw b (m + 1) P ν t'))
    (hMean : ∀ xy, refAvgDeriv b (m + 1) P ν t' 2 U xy =
      contract (fun _ : Fin 2 => J) (refAvgDeriv b m N ν t 2 (stepV b m N ν t H)) xy)
    (S : Matrix (TorusSite P) (TorusSite P) ℝ)
    (hVar : ∀ x y, refAvgHessian b (m + 1) P ν t' V x y = γ * (12 * S x y)) :
    coordB b (m + 1) P t' H' ν =
      Jᵀ * coordB b m N t H ν * J - (6 * γ) • S + refAvgHessian b (m + 1) P ν t' E := by
  have hAv : (refAvgDeriv b m N ν t 2 (stepV b m N ν t H)) =
      (fun zs => coordB b m N t H ν (zs 0) (zs 1)) := by
    funext zs
    have hz : ![zs 0, zs 1] = zs := by ext i; fin_cases i <;> rfl
    simpa only [refAvgHessian, hessian, of_apply, hz, refAvgDeriv] using
      stepCCont_avg_stepV hH hC (zs 0) (zs 1) (hiH (zs 0) (zs 1))
  let := stepCCont_refLaw_probability (b := b) (m := m + 1) (N := P) (ν := ν) (t := t')
  let A := (refCov b (m + 1) P ν t')⁻¹
  have hA : A.IsSymm := (Matrix.isHermitian_iff_isSymm.mp hC'.isHermitian).inv
  ext x y
  have hm := hMean ![x, y]
  rw [hAv, stepCCont_contract_two] at hm
  have hh := stepCCont_average_hessian ((stepCCont_quadratic_smooth A).of_le (by simp))
    hU hV hE hexp x y (stepCCont_quadratic_hessian A hA · x y)
    (hiU x y) (hiV x y) (hiE x y)
  change coordB b (m + 1) P t' H' ν x y =
      (Jᵀ * coordB b m N t H ν * J) x y - (6 * γ) * S x y +
        refAvgHessian b (m + 1) P ν t' E x y
  change coordB b (m + 1) P t' H' ν x y =
    refAvgDeriv b (m + 1) P ν t' 2 U ![x, y] -
      (1 / 2 : ℝ) * refAvgHessian b (m + 1) P ν t' V x y +
      refAvgHessian b (m + 1) P ν t' E x y at hh
  rw [hh, hm, hVar]
  ring

/-- The averaged Hessian of a scaled quadratic, with its additive
constant retained in the function and annihilated by differentiation. -/
public theorem stepCCont_avg_quad {P : ℕ} [NeZero P] {ℓ : ℕ} {u : ℝ}
    (A : Matrix (TorusSite P) (TorusSite P) ℝ) (hA : A.IsSymm) (a c : ℝ) :
    refAvgDeriv b ℓ P ν u 2 (fun z => a * (1 / 2 * (z ⬝ᵥ (A *ᵥ z))) + c) =
      fun xs => a * A (xs 0) (xs 1) := by
  funext xs
  have hQ : ContDiff ℝ 2 (fun z : TorusField P => 1 / 2 * (z ⬝ᵥ (A *ᵥ z))) :=
    (stepCCont_quadratic_smooth A).of_le (by simp)
  have he (z : TorusField P) :
      derivEntry 2 (fun z => a * (1 / 2 * (z ⬝ᵥ (A *ᵥ z))) + c) z xs =
        a * A (xs 0) (xs 1) := by
    have hz : ![xs 0, xs 1] = xs := by ext i; fin_cases i <;> rfl
    have hh := stepCCont_quadratic_hessian A hA z (xs 0) (xs 1)
    simp only [hessian, of_apply, derivEntry, hz] at hh
    unfold derivEntry
    change iteratedFDeriv ℝ 2 (fun z : TorusField P => a • (1 / 2 * (z ⬝ᵥ (A *ᵥ z))) + c) z
      (fun i => Pi.single (xs i) 1) = _
    rw [fun_iteratedFDeriv_add_apply (hQ.const_smul a).contDiffAt (contDiffAt_const (c := c)),
      _root_.add_apply, iteratedFDeriv_succ_const]
    simp only [Pi.zero_apply, _root_.zero_apply, add_zero]
    rw [iteratedFDeriv_const_smul_apply' hQ.contDiffAt, _root_.smul_apply, hh, smul_eq_mul]
  let := stepCCont_refLaw_probability (b := b) (m := ℓ) (N := P) (ν := ν) (t := u)
  unfold refAvgDeriv
  simp_rw [he]
  rw [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]

/-- Proposition 7.1 supplies the Gram matrix formula, which gives symmetry
of the mass derivative used in the Wick mass identity. -/
public theorem stepCCont_massDerivative_symm {P : ℕ} [NeZero P] {ℓ : ℕ} {u : ℝ}
    (h : ∀ x y, HasDerivAt (fun v => (refCov b ℓ P ν v)⁻¹ x y)
      ((((b : ℝ) ^ ℓ) ^ 2)⁻¹ * ((condMean b 0 ℓ P ν u)ᵀ * condMean b 0 ℓ P ν u) x y) u) :
    (refInvDerivT b ℓ P ν u).IsSymm := by
  ext x y
  simp only [transpose_apply, refInvDerivT, of_apply, (h x y).deriv, (h y x).deriv,
    Matrix.mul_apply]
  congr 1
  apply sum_congr rfl
  intro z _
  simp only [mul_comm]

end Phi44.Proofs
