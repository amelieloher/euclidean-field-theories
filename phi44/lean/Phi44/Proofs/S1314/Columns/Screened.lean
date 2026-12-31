module

public import Phi44.Proofs.S1314.Columns.Energy
import Phi44.Proofs.S1314.HRes.Form
import Phi44.Proofs.S1314.HRes.Hessian
import Phi44.Proofs.S12.Testing.Calculus

/-!
# The screened sesquilinear form for Lemma 14.2
-/

noncomputable section

open MeasureTheory
open scoped ComplexConjugate

namespace Phi44.Proofs.Columns

variable {L : ℕ} [NeZero L] {μ : Measure (TorusField L)}

public theorem domain_sub {u v : SiteField L} {Gu Gv : SiteGrad L}
    (hu : HVecDomain μ u Gu) (hv : HVecDomain μ v Gv) :
    HVecDomain μ (u - v) (Gu - Gv) := by
  intro x
  constructor
  · have h := S12Testing.weakGrad_sub_smul (hu x).1 (hv x).1 1
    simpa only [one_smul, Pi.sub_def] using h
  · simpa only [Pi.sub_def, mul_sub] using (hu x).2.sub (hv x).2

@[expose] public def screened (mass g R : ℝ) (v : SiteField L) (Gv : SiteGrad L)
    (u : SiteField L) (Gu : SiteGrad L) : ℂ :=
  l2InnerField μ v u + (R ^ 2 : ℝ) * hForm μ mass g v Gv u Gu

public theorem screened_diag (mass g R : ℝ) {u : SiteField L} {Gu : SiteGrad L}
    (hu : HVecDomain μ u Gu) :
    (screened (μ := μ) mass g R u Gu u Gu).re = rNormSq μ mass g R u Gu := by
  simp only [screened, rNormSq, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, field_self_re (fun x => (hu x).1.1)]

public theorem screened_test (mass g R : ℝ) {f u v : SiteField L} {Gu Gv : SiteGrad L}
    (h : IsHResolvent μ mass g R f u Gu) (hv : HVecDomain μ v Gv) :
    screened (μ := μ) mass g R v Gv u Gu = l2InnerField μ v f := by
  have he := h.2.2.2 _ _ hv
  have hR : ((R ^ 2 : ℝ) : ℂ) * (((R ^ 2)⁻¹ : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ (pow_ne_zero _ h.1.ne')]
    norm_cast
  have hh := congrArg (fun z : ℂ => ((R ^ 2 : ℝ) : ℂ) * z) he
  simp only [mul_add, ← mul_assoc, hR, one_mul] at hh
  rw [screened, add_comm, hh]

private theorem hForm_sub_right (mass g : ℝ) {a b c : SiteField L} {Ga Gb Gc : SiteGrad L}
    (ha : HVecDomain μ a Ga) (hb : HVecDomain μ b Gb) (hc : HVecDomain μ c Gc) :
    hForm μ mass g a Ga (b - c) (Gb - Gc) =
      hForm μ mass g a Ga b Gb - hForm μ mass g a Ga c Gc := by
  have hi := HRes.hres_hessian_integrable mass g ha hb
  have hj := HRes.hres_hessian_integrable mass g ha hc
  simp only [hForm, Pi.sub_apply]
  simp_rw [S12Testing.field_sub (ha _).1.2.1 (hb _).1.2.1 (hc _).1.2.1,
    mul_sub, Finset.sum_sub_distrib]
  rw [integral_sub hi hj]
  ring

public theorem screened_sub_right (mass g R : ℝ) {a b c : SiteField L} {Ga Gb Gc : SiteGrad L}
    (ha : HVecDomain μ a Ga) (hb : HVecDomain μ b Gb) (hc : HVecDomain μ c Gc) :
    screened (μ := μ) mass g R a Ga (b - c) (Gb - Gc) =
      screened (μ := μ) mass g R a Ga b Gb - screened (μ := μ) mass g R a Ga c Gc := by
  rw [screened, screened, screened,
    S12Testing.field_sub (fun x => (ha x).1.1) (fun x => (hb x).1.1) (fun x => (hc x).1.1),
    hForm_sub_right mass g ha hb hc]
  ring

private theorem hForm_symm (mass g : ℝ) (u v : SiteField L) (Gu Gv : SiteGrad L) :
    hForm μ mass g u Gu v Gv = conj (hForm μ mass g v Gv u Gu) := by
  rw [hForm, hForm, map_add, map_sum, ← integral_conj]
  congr 1
  · exact Finset.sum_congr rfl fun x _ => S12Testing.field_symm (Gu x) (Gv x)
  · apply integral_congr_ae (ae_of_all _ fun φ => ?_)
    rw [Finset.sum_comm]
    simp only [map_sum, map_mul, Complex.conj_conj, Complex.conj_ofReal]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    have hxy : gibbsHessian L mass g φ y x = gibbsHessian L mass g φ x y := by
      by_cases he : x = y
      · rw [he]
      · simp only [gibbsHessian, Matrix.add_apply, Matrix.neg_apply,
          Matrix.diagonal_apply_ne _ he, Matrix.diagonal_apply_ne _ (Ne.symm he), add_zero,
          HRes.hres_laplacian_transpose y x]
    rw [hxy]
    ring

public theorem screened_symm (mass g R : ℝ) (u v : SiteField L) (Gu Gv : SiteGrad L) :
    screened (μ := μ) mass g R u Gu v Gv = conj (screened (μ := μ) mass g R v Gv u Gu) := by
  rw [screened, screened, map_add, map_mul, Complex.conj_ofReal, S12Testing.field_symm u v,
    hForm_symm mass g u v Gu Gv]

/-- Reciprocity of the resolvent tested against a second datum. -/
public theorem resolvent_pair (mass g R : ℝ) {f h u v : SiteField L} {Gu Gv : SiteGrad L}
    (hu : IsHResolvent μ mass g R f u Gu) (hv : IsHResolvent μ mass g R h v Gv) :
    l2InnerField μ h u = l2InnerField μ v f := by
  calc
    _ = conj (l2InnerField μ u h) := S12Testing.field_symm h u
    _ = conj (screened (μ := μ) mass g R u Gu v Gv) := by
      rw [screened_test mass g R hv hu.2.2.1]
    _ = screened (μ := μ) mass g R v Gv u Gu := (screened_symm mass g R v u Gv Gu).symm
    _ = _ := screened_test mass g R hu hv.2.2.1

end Phi44.Proofs.Columns
