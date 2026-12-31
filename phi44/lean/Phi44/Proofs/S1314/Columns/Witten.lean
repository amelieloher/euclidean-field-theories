module

public import Phi44.Proofs.S1314.Columns.Arrays
public import Phi44.Proofs.S1314.Columns.Screened
import Phi44.Proofs.S1314.HRes.Form
import Phi44.Proofs.S1314.HRes.Hessian

/-!
# Hilbert space representation of the screened one-form energy

The value, adjoint-divergence, and curl terms in paper line 5172.
-/

noncomputable section

open MeasureTheory InnerProductSpace
open scoped ENNReal ComplexConjugate

namespace Phi44.Proofs.Columns

variable {L : ℕ} [NeZero L]

public abbrev OneFormIndex (L : ℕ) := TorusSite L ⊕ Unit ⊕ (TorusSite L × TorusSite L)

@[expose] public def divergence (mass g : ℝ) (u : SiteField L) (Gu : SiteGrad L)
    (φ : TorusField L) : ℂ :=
  ∑ x, (-Gu x φ x + (sitePartial x (gibbsEnergy L mass g) φ : ℂ) * u φ x)

@[expose] public def oneForm (mass g R : ℝ) (u : SiteField L) (Gu : SiteGrad L)
    (φ : TorusField L) : OneFormIndex L → ℂ :=
  Sum.elim (u φ) (Sum.elim (fun _ : Unit => (R : ℂ) * divergence mass g u Gu φ)
    (fun p : TorusSite L × TorusSite L => (Complex.ofReal (R / Real.sqrt 2)) *
      (Gu p.2 φ p.1 - Gu p.1 φ p.2)))

public theorem oneForm_mem (h : OneFormIdentity.Stmt) (mass g R : ℝ) (hg : 0 < g)
    {u : SiteField L} {Gu : SiteGrad L} (hu : HVecDomain (torusGibbs L mass g) u Gu) :
    ∀ i, MemLp (fun φ => oneForm mass g R u Gu φ i) 2 (torusGibbs L mass g) := by
  obtain ⟨hd, _, _⟩ := h L mass g hg Finset.univ u (fun φ x y => Gu x φ y)
    (by simp) (fun x => (hu x).1)
  rintro (x | ⟨⟩ | ⟨x, y⟩)
  · exact (hu x).1.1
  · exact (memLp_finsetSum _ fun x _ => ((hu x).1.2.1 x).neg.add (hd x)).const_mul _
  · exact (((hu y).1.2.1 x).sub ((hu x).1.2.1 y)).const_mul _

@[expose] public def witten (h : OneFormIdentity.Stmt) (mass g R : ℝ) (hg : 0 < g)
    (u : SiteField L) (Gu : SiteGrad L) (hu : HVecDomain (torusGibbs L mass g) u Gu) :
    Arrays (torusGibbs L mass g) (OneFormIndex L) :=
  toArray (oneForm mass g R u Gu) (oneForm_mem h mass g R hg hu)

private theorem div_sq_norm (R : ℝ) : (R / Real.sqrt 2) ^ 2 = R ^ 2 / 2 := by
  rw [div_pow, Real.sq_sqrt (by norm_num)]

omit [NeZero L] in
private theorem integral_complex_re {μ : Measure (TorusField L)}
    {f : TorusField L → ℂ} (hf : Integrable f μ) :
    (∫ φ, f φ ∂μ).re = ∫ φ, (f φ).re ∂μ :=
  (integral_re (𝕜 := ℂ) hf).symm

private theorem witten_form (h : OneFormIdentity.Stmt) (mass g : ℝ) (hg : 0 < g)
    {u : SiteField L} {Gu : SiteGrad L} (hu : HVecDomain (torusGibbs L mass g) u Gu) :
    (hForm (torusGibbs L mass g) mass g u Gu u Gu).re =
      (sqNorm (torusGibbs L mass g) (divergence mass g u Gu)).toReal +
      (1 / 2) * ∑ x, ∑ y,
        (sqNorm (torusGibbs L mass g) fun φ => Gu x φ y - Gu y φ x).toReal := by
  obtain ⟨_, _, hi⟩ := h L mass g hg Finset.univ u (fun φ x y => Gu x φ y)
    (by simp) (fun x => (hu x).1)
  simp_rw [← HRes.hres_gibbsHessian_eq] at hi
  rw [hForm, Complex.add_re, integral_complex_re (HRes.hres_hessian_integrable mass g hu hu)]
  have he : (∑ x, l2InnerField (torusGibbs L mass g) (Gu x) (Gu x)).re =
      ∑ x, ∑ y, (∫⁻ φ, ‖Gu x φ y‖ₑ ^ 2 ∂torusGibbs L mass g).toReal := by
    rw [Complex.re_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [field_self_re (hu x).1.2.1, site_norm_sq (hu x).1.2.1]
    rfl
  rw [he, hi]
  rfl

omit [NeZero L] in
private theorem integral_mul_norm_sq {μ : Measure (TorusField L)} {F : TorusField L → ℂ}
    (hF : MemLp F 2 μ) (r : ℝ) :
    (∫ φ, ‖(r : ℂ) * F φ‖ ^ 2 ∂μ) = r ^ 2 * (sqNorm μ F).toReal := by
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
    integral_const_mul, sq_integral hF]

public theorem witten_norm_sq (h : OneFormIdentity.Stmt) (mass g R : ℝ) (hg : 0 < g)
    {u : SiteField L} {Gu : SiteGrad L} (hu : HVecDomain (torusGibbs L mass g) u Gu) :
    ‖witten h mass g R hg u Gu hu‖ ^ 2 = rNormSq (torusGibbs L mass g) mass g R u Gu := by
  let μ := torusGibbs L mass g
  obtain ⟨hd, _, _⟩ := h L mass g hg Finset.univ u (fun φ x y => Gu x φ y)
    (by simp) (fun x => (hu x).1)
  have hdiv : MemLp (divergence mass g u Gu) 2 μ :=
    memLp_finsetSum _ fun x _ => ((hu x).1.2.1 x).neg.add (hd x)
  rw [witten, array_norm_sq, integral_finsetSum]
  · rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
    rw [Fintype.sum_unique (ι := Unit)]
    change (∑ x, ∫ φ, ‖u φ x‖ ^ 2 ∂μ) +
      ((∫ φ, ‖(R : ℂ) * divergence mass g u Gu φ‖ ^ 2 ∂μ) +
        ∑ x, ∑ y, ∫ φ, ‖Complex.ofReal (R / Real.sqrt 2) * (Gu y φ x - Gu x φ y)‖ ^ 2 ∂μ) =
      rNormSq μ mass g R u Gu
    have hval : (∑ x, ∫ φ, ‖u φ x‖ ^ 2 ∂μ) =
        ∑ x, (sqNorm μ (fun φ => u φ x)).toReal :=
      Finset.sum_congr rfl fun x _ => sq_integral (hu x).1.1
    have hcurl : (∑ x, ∑ y, ∫ φ, ‖Complex.ofReal (R / Real.sqrt 2) *
        (Gu y φ x - Gu x φ y)‖ ^ 2 ∂μ) =
        (R / Real.sqrt 2) ^ 2 * ∑ x, ∑ y, (sqNorm μ (fun φ => Gu y φ x - Gu x φ y)).toReal := by
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
        integral_mul_norm_sq (((hu y).1.2.1 x).sub ((hu x).1.2.1 y)) _
    rw [hval, integral_mul_norm_sq hdiv, hcurl, div_sq_norm]
    rw [rNormSq, witten_form h mass g hg hu, site_norm_sq (fun x => (hu x).1.1)]
    rw [Finset.sum_comm (f := fun x y => (sqNorm μ fun φ => Gu y φ x - Gu x φ y).toReal)]
    ring
  · intro i _
    have hi := oneForm_mem h mass g R hg hu i
    exact (memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable).mp hi

private theorem oneForm_sub_apply (mass g R : ℝ) (u v : SiteField L) (Gu Gv : SiteGrad L)
    (φ : TorusField L) (i : OneFormIndex L) :
    oneForm mass g R (u - v) (Gu - Gv) φ i =
      oneForm mass g R u Gu φ i - oneForm mass g R v Gv φ i := by
  rcases i with x | ⟨⟩ | ⟨x, y⟩
  · rfl
  · simp only [oneForm, Sum.elim_inr, Sum.elim_inl, divergence, Pi.sub_apply]
    have he (x : TorusSite L) :
        -(Gu x φ x - Gv x φ x) + (sitePartial x (gibbsEnergy L mass g) φ : ℂ) * (u φ x - v φ x) =
        (-Gu x φ x + (sitePartial x (gibbsEnergy L mass g) φ : ℂ) * u φ x) -
          (-Gv x φ x + (sitePartial x (gibbsEnergy L mass g) φ : ℂ) * v φ x) := by ring
    simp only [he, Finset.sum_sub_distrib]
    rw [mul_sub]
  · simp only [oneForm, Sum.elim_inr, Pi.sub_apply]
    ring

public theorem witten_sub (h : OneFormIdentity.Stmt) (mass g R : ℝ) (hg : 0 < g)
    {u v : SiteField L} {Gu Gv : SiteGrad L} (hu : HVecDomain (torusGibbs L mass g) u Gu)
    (hv : HVecDomain (torusGibbs L mass g) v Gv) :
    witten h mass g R hg (u - v) (Gu - Gv) (domain_sub hu hv) =
      witten h mass g R hg u Gu hu - witten h mass g R hg v Gv hv := by
  rw [witten, witten, witten, ← array_sub]
  apply PiLp.ext
  intro i
  exact MemLp.toLp_congr (oneForm_mem h mass g R hg (domain_sub hu hv) i)
    ((oneForm_mem h mass g R hg hu i).sub (oneForm_mem h mass g R hg hv i))
    (ae_of_all _ fun φ => oneForm_sub_apply mass g R u v Gu Gv φ i)

public theorem witten_inner_re (h : OneFormIdentity.Stmt) (mass g R : ℝ) (hg : 0 < g)
    {u v : SiteField L} {Gu Gv : SiteGrad L} (hu : HVecDomain (torusGibbs L mass g) u Gu)
    (hv : HVecDomain (torusGibbs L mass g) v Gv) :
    (inner ℂ (witten h mass g R hg u Gu hu) (witten h mass g R hg v Gv hv)).re =
      (screened (μ := torusGibbs L mass g) mass g R u Gu v Gv).re := by
  let μ := torusGibbs L mass g
  have hre (a b : SiteField L) (Ga Gb : SiteGrad L) :
      (screened (μ := μ) mass g R a Ga b Gb).re = (screened (μ := μ) mass g R b Gb a Ga).re := by
    rw [screened_symm mass g R a b Ga Gb, Complex.conj_re]
  have hb := screened_diag mass g R (domain_sub hu hv)
  rw [screened_sub_right mass g R (domain_sub hu hv) hu hv, Complex.sub_re,
    hre (u - v) u (Gu - Gv) Gu, hre (u - v) v (Gu - Gv) Gv,
    screened_sub_right mass g R hu hu hv, screened_sub_right mass g R hv hu hv,
    Complex.sub_re, Complex.sub_re, hre v u Gv Gu,
    screened_diag mass g R hu, screened_diag mass g R hv] at hb
  have he := norm_sub_sq (𝕜 := ℂ) (witten h mass g R hg u Gu hu) (witten h mass g R hg v Gv hv)
  rw [← witten_sub h mass g R hg hu hv, witten_norm_sq, witten_norm_sq, witten_norm_sq] at he
  change _ = _ - 2 * (inner ℂ _ _).re + _ at he
  linarith only [he, hb]

end Phi44.Proofs.Columns
