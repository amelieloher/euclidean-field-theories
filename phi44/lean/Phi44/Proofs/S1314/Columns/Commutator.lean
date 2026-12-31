module

public import Phi44.Proofs.S1314.Columns.Witten
import Phi44.Proofs.S1314.Columns.Exterior
import Phi44.Proofs.S1314.Analytic.TorusSolutions

/-!
# The scalar multiplier commutator

The estimates of paper lines 5172–5181 in the screened form norm.
-/

noncomputable section

open MeasureTheory InnerProductSpace
open scoped ENNReal

namespace Phi44.Proofs.Columns

variable {L : ℕ} [NeZero L]

private def mulOneForm (mass g R : ℝ) (θ : TorusField L → ℝ) (u : SiteField L) (Gu : SiteGrad L)
    (φ : TorusField L) (i : OneFormIndex L) : ℂ :=
  (θ φ : ℂ) * oneForm mass g R u Gu φ i

private def commutator (mass g R : ℝ) (θ : TorusField L → ℝ) (u : SiteField L) (Gu : SiteGrad L)
    (φ : TorusField L) (i : OneFormIndex L) : ℂ :=
  oneForm mass g R (fieldMul θ u) (fieldMulGrad θ u Gu) φ i -
    mulOneForm mass g R θ u Gu φ i

private theorem commutator_apply (mass g R : ℝ) (θ : TorusField L → ℝ)
    (u : SiteField L) (Gu : SiteGrad L) (φ : TorusField L) :
    commutator mass g R θ u Gu φ =
      Sum.elim (fun _ => 0) (Sum.elim (fun _ : Unit =>
        -(R : ℂ) * ∑ x, Complex.ofReal (partialAt θ x φ) * u φ x)
        (fun p : TorusSite L × TorusSite L => Complex.ofReal (R / Real.sqrt 2) *
          (Complex.ofReal (partialAt θ p.1 φ) * u φ p.2 -
            Complex.ofReal (partialAt θ p.2 φ) * u φ p.1))) := by
  funext i
  rcases i with x | ⟨⟩ | ⟨x, y⟩
  · simp only [commutator, oneForm, mulOneForm, Sum.elim_inl, fieldMul, sub_self]
  · simp only [commutator, oneForm, mulOneForm, Sum.elim_inr, Sum.elim_inl, divergence,
      fieldMul, fieldMulGrad]
    have he (x : TorusSite L) :
        -((θ φ : ℂ) * Gu x φ x + Complex.ofReal (partialAt θ x φ) * u φ x) +
            (sitePartial x (gibbsEnergy L mass g) φ : ℂ) * ((θ φ : ℂ) * u φ x) =
          (θ φ : ℂ) * (-Gu x φ x + (sitePartial x (gibbsEnergy L mass g) φ : ℂ) * u φ x) -
            Complex.ofReal (partialAt θ x φ) * u φ x := by ring
    simp_rw [he, Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  · simp only [commutator, oneForm, mulOneForm, Sum.elim_inr, fieldMulGrad]
    ring

private theorem commutator_sq (mass g R : ℝ) (θ : TorusField L → ℝ) (u : SiteField L)
    (Gu : SiteGrad L) (φ : TorusField L) :
    ∑ i, ‖commutator mass g R θ u Gu φ i‖ ^ 2 =
      R ^ 2 * ((∑ x, partialAt θ x φ ^ 2) * ∑ x, ‖u φ x‖ ^ 2) := by
  simp only [commutator_apply, Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_prod_type,
    Sum.elim_inl, Sum.elim_inr, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
    Finset.sum_const_zero, zero_add]
  simp only [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
    div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  simp_rw [← Finset.mul_sum]
  have hw := wedge_complex (fun x => partialAt θ x φ) (u φ)
  linear_combination R ^ 2 * hw

private theorem value_sum_le (mass g R : ℝ) (u : SiteField L) (Gu : SiteGrad L)
    (φ : TorusField L) : ∑ x, ‖u φ x‖ ^ 2 ≤ ∑ i, ‖oneForm mass g R u Gu φ i‖ ^ 2 := by
  rw [Fintype.sum_sum_type]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)

variable (h : OneFormIdentity.Stmt) (mass g R : ℝ) (hg : 0 < g)

include h hg in
private theorem mul_mem {θ : TorusField L → ℝ} (hθ : Differentiable ℝ θ)
    {a : ℝ} (ha : ∀ φ, |θ φ| ≤ a) {u : SiteField L} {Gu : SiteGrad L} (hu : HVecDomain (torusGibbs L mass g) u Gu)
    (i : OneFormIndex L) :
    MemLp (fun φ => mulOneForm mass g R θ u Gu φ i) 2 (torusGibbs L mass g) :=
  memLp_bounded_mul (Complex.continuous_ofReal.measurable.comp hθ.continuous.measurable)
    (fun φ => by simpa only [Function.comp_apply, Complex.norm_real, Real.norm_eq_abs] using ha φ)
    (oneForm_mem h mass g R hg hu i)

include h hg in
private theorem comm_mem {θ : TorusField L → ℝ} (hθ : Differentiable ℝ θ)
    {a : ℝ} (ha : ∀ φ, |θ φ| ≤ a) {u : SiteField L} {Gu : SiteGrad L}
    (hu : HVecDomain (torusGibbs L mass g) u Gu) (hθu : HVecDomain (torusGibbs L mass g) (fieldMul θ u) (fieldMulGrad θ u Gu))
    (i : OneFormIndex L) :
    MemLp (fun φ => commutator mass g R θ u Gu φ i) 2 (torusGibbs L mass g) :=
  (oneForm_mem h mass g R hg hθu i).sub (mul_mem h mass g R hg hθ ha hu i)

private theorem witten_mul_eq {θ : TorusField L → ℝ} (hθ : Differentiable ℝ θ)
    {a : ℝ} (ha : ∀ φ, |θ φ| ≤ a) {u : SiteField L} {Gu : SiteGrad L}
    (hu : HVecDomain (torusGibbs L mass g) u Gu) (hθu : HVecDomain (torusGibbs L mass g) (fieldMul θ u) (fieldMulGrad θ u Gu)) :
    witten h mass g R hg (fieldMul θ u) (fieldMulGrad θ u Gu) hθu =
      toArray (mulOneForm mass g R θ u Gu) (mul_mem h mass g R hg hθ ha hu) +
      toArray (commutator mass g R θ u Gu) (comm_mem h mass g R hg hθ ha hu hθu) := by
  rw [witten, ← array_add]
  apply PiLp.ext
  intro i
  exact MemLp.toLp_congr (oneForm_mem h mass g R hg hθu i)
    ((mul_mem h mass g R hg hθ ha hu i).add (comm_mem h mass g R hg hθ ha hu hθu i))
    (ae_of_all _ fun φ => by dsimp only [Pi.add_apply, commutator]; ring)

private theorem mul_norm {θ : TorusField L → ℝ} (hθ : Differentiable ℝ θ)
    {a : ℝ} (ha : ∀ φ, |θ φ| ≤ a) {u : SiteField L} {Gu : SiteGrad L}
    (hu : HVecDomain (torusGibbs L mass g) u Gu) :
    ‖toArray (mulOneForm mass g R θ u Gu) (mul_mem h mass g R hg hθ ha hu)‖ ≤
      a * ‖witten h mass g R hg u Gu hu‖ := by
  have ha₀ : 0 ≤ a := (abs_nonneg _).trans (ha 0)
  rw [witten]
  apply array_norm_le _ _ ha₀
  intro φ
  simp only [mulOneForm, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
    ← Finset.mul_sum]
  have hh : θ φ ^ 2 ≤ a ^ 2 := by
    simpa only [sq_abs] using (pow_le_pow_left₀ (abs_nonneg _) (ha φ) 2)
  exact mul_le_mul_of_nonneg_right hh (Finset.sum_nonneg fun _ _ => sq_nonneg _)

private theorem comm_norm {θ : TorusField L → ℝ} (hθ : Differentiable ℝ θ)
    {a a' : ℝ} (ha : ∀ φ, |θ φ| ≤ a) (ha' : ∀ φ, ∑ x, partialAt θ x φ ^ 2 ≤ a' ^ 2)
    (ha'₀ : 0 ≤ a') (hR : 0 ≤ R) {u : SiteField L} {Gu : SiteGrad L}
    (hu : HVecDomain (torusGibbs L mass g) u Gu) (hθu : HVecDomain (torusGibbs L mass g) (fieldMul θ u) (fieldMulGrad θ u Gu)) :
    ‖toArray (commutator mass g R θ u Gu) (comm_mem h mass g R hg hθ ha hu hθu)‖ ≤
      (R * a') * ‖witten h mass g R hg u Gu hu‖ := by
  rw [witten]
  apply array_norm_le _ _ (mul_nonneg hR ha'₀)
  intro φ
  rw [commutator_sq, mul_pow, mul_assoc]
  gcongr
  · exact ha' φ
  · exact value_sum_le mass g R u Gu φ

public theorem witten_mul_norm {θ : TorusField L → ℝ} (hθ : Differentiable ℝ θ)
    {a a' : ℝ} (ha : ∀ φ, |θ φ| ≤ a) (ha' : ∀ φ, ∑ x, partialAt θ x φ ^ 2 ≤ a' ^ 2)
    (ha'₀ : 0 ≤ a') (hR : 0 ≤ R) {u : SiteField L} {Gu : SiteGrad L}
    (hu : HVecDomain (torusGibbs L mass g) u Gu) (hθu : HVecDomain (torusGibbs L mass g) (fieldMul θ u) (fieldMulGrad θ u Gu)) :
    ‖witten h mass g R hg (fieldMul θ u) (fieldMulGrad θ u Gu) hθu‖ ≤
      (a + R * a') * ‖witten h mass g R hg u Gu hu‖ := by
  rw [witten_mul_eq h mass g R hg hθ ha hu hθu, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (mul_norm h mass g R hg hθ ha hu)
    (comm_norm h mass g R hg hθ ha ha' ha'₀ hR hu hθu))

private theorem witten_value_le {u : SiteField L} {Gu : SiteGrad L} (hu : HVecDomain (torusGibbs L mass g) u Gu) :
    ‖toArray u (fun x => (hu x).1.1)‖ ≤ ‖witten h mass g R hg u Gu hu‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [witten, array_norm_sq, array_norm_sq]
  exact integral_mono (array_integrable (fun x => (hu x).1.1))
    (array_integrable (oneForm_mem h mass g R hg hu)) (value_sum_le mass g R u Gu)

private theorem witten_resolvent_norm (hdata : TorusSite L → ℝ)
    {u : SiteField L} {Gu : SiteGrad L}
    (hu : IsHResolvent (torusGibbs L mass g) mass g R (fun _ x => (hdata x : ℂ)) u Gu) :
    ‖witten h mass g R hg u Gu hu.2.2.1‖ ≤ Real.sqrt (normSqSites hdata) := by
  let _ : IsProbabilityMeasure (torusGibbs L mass g) := analytic_torusGibbs_probability L mass g hg
  let z := witten h mass g R hg u Gu hu.2.2.1
  let U := toArray u (fun x => (hu.2.2.1 x).1.1)
  let F : Arrays (torusGibbs L mass g) (TorusSite L) :=
    toArray (fun (_ : TorusField L) x => (hdata x : ℂ)) (fun _ => memLp_const _)
  have hF : ‖F‖ = Real.sqrt (normSqSites hdata) := by
    have he : ‖F‖ ^ 2 = normSqSites hdata := by
      rw [array_norm_sq]
      simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, integral_const, probReal_univ,
        one_smul, normSqSites]
    rw [← he, Real.sqrt_sq (norm_nonneg _)]
  have he : ‖z‖ ^ 2 = (inner ℂ U F).re := by
    rw [array_inner, witten_norm_sq, ← screened_diag mass g R hu.2.2.1,
      screened_test mass g R hu hu.2.2.1]
  have hc : ‖z‖ ^ 2 ≤ ‖z‖ * ‖F‖ := by
    rw [he]
    exact ((Complex.re_le_norm _).trans (norm_inner_le_norm U F)).trans
      (mul_le_mul_of_nonneg_right (witten_value_le h mass g R hg hu.2.2.1) (norm_nonneg _))
  rw [← hF]
  nlinarith only [hc, norm_nonneg z, norm_nonneg F]

/-- Difference between multiplication after and before applying the resolvent. -/
public theorem corrector_commutator {θ : TorusField L → ℝ} (hθ : Differentiable ℝ θ)
    {a a' : ℝ} (ha : ∀ φ, |θ φ| ≤ a) (ha' : ∀ φ, ∑ x, partialAt θ x φ ^ 2 ≤ a' ^ 2)
    (ha'₀ : 0 ≤ a') (hR : 0 ≤ R) (k : TorusSite L → ℝ)
    {u v : SiteField L} {Gu Gv : SiteGrad L}
    (hu : IsHResolvent (torusGibbs L mass g) mass g R (fun _ x => (k x : ℂ)) u Gu)
    (hv : IsHResolvent (torusGibbs L mass g) mass g R (fun φ x => Complex.ofReal (θ φ * k x)) v Gv) :
    let hθu := domain_fieldMul mass g hg hθ ha ha' ha'₀ hu.2.2.1
    let he := domain_sub hθu hv.2.2.1
    ‖witten h mass g R hg (fieldMul θ u - v) (fieldMulGrad θ u Gu - Gv) he‖ ≤
      2 * R * a' * Real.sqrt (normSqSites k) := by
  dsimp only
  let e := fieldMul θ u - v
  let Ge := fieldMulGrad θ u Gu - Gv
  have hθu := domain_fieldMul mass g hg hθ ha ha' ha'₀ hu.2.2.1
  have he : HVecDomain (torusGibbs L mass g) e Ge := domain_sub hθu hv.2.2.1
  have hθe := domain_fieldMul mass g hg hθ ha ha' ha'₀ he
  let E := witten h mass g R hg e Ge he
  let U := witten h mass g R hg u Gu hu.2.2.1
  let Cₑ := toArray (commutator mass g R θ e Ge) (comm_mem h mass g R hg hθ ha he hθe)
  let Cᵤ := toArray (commutator mass g R θ u Gu) (comm_mem h mass g R hg hθ ha hu.2.2.1 hθu)
  have hpair : l2InnerField (torusGibbs L mass g) e (fun φ x => Complex.ofReal (θ φ * k x)) =
      l2InnerField (torusGibbs L mass g) (fieldMul θ e) (fun _ x => (k x : ℂ)) := by
    exact integral_congr_ae (ae_of_all _ fun φ => Finset.sum_congr rfl fun x _ => by
      simp only [fieldMul, Complex.ofReal_mul, map_mul, Complex.conj_ofReal]
      ring)
  have htest : ‖E‖ ^ 2 =
      (screened (μ := (torusGibbs L mass g)) mass g R e Ge (fieldMul θ u) (fieldMulGrad θ u Gu)).re -
        (screened (μ := (torusGibbs L mass g)) mass g R (fieldMul θ e) (fieldMulGrad θ e Ge) u Gu).re := by
    rw [witten_norm_sq, ← screened_diag mass g R he]
    change (screened (μ := (torusGibbs L mass g)) mass g R e Ge (fieldMul θ u - v) (fieldMulGrad θ u Gu - Gv)).re = _
    rw [screened_sub_right mass g R he hθu hv.2.2.1, Complex.sub_re, screened_test mass g R hv he,
      screened_test mass g R hu hθe, hpair]
  let Mₑ := toArray (mulOneForm mass g R θ e Ge) (mul_mem h mass g R hg hθ ha he)
  let Mᵤ := toArray (mulOneForm mass g R θ u Gu) (mul_mem h mass g R hg hθ ha hu.2.2.1)
  have hcancel : inner ℂ E Mᵤ = inner ℂ Mₑ U := array_mul_symm θ
    (oneForm_mem h mass g R hg he) (oneForm_mem h mass g R hg hu.2.2.1)
    (mul_mem h mass g R hg hθ ha he) (mul_mem h mass g R hg hθ ha hu.2.2.1)
  have hid : ‖E‖ ^ 2 = (inner ℂ E Cᵤ).re - (inner ℂ Cₑ U).re := by
    rw [htest, ← witten_inner_re h mass g R hg he hθu,
      ← witten_inner_re h mass g R hg hθe hu.2.2.1,
      witten_mul_eq h mass g R hg hθ ha hu.2.2.1 hθu, witten_mul_eq h mass g R hg hθ ha he hθe]
    change (inner ℂ E (Mᵤ + Cᵤ)).re - (inner ℂ (Mₑ + Cₑ) U).re = _
    rw [inner_add_right, inner_add_left, hcancel, Complex.add_re, Complex.add_re]
    ring
  have hcu := comm_norm h mass g R hg hθ ha ha' ha'₀ hR hu.2.2.1 hθu
  have hce := comm_norm h mass g R hg hθ ha ha' ha'₀ hR he hθe
  have h₁ : (inner ℂ E Cᵤ).re ≤ ‖E‖ * ((R * a') * ‖U‖) :=
    ((Complex.re_le_norm _).trans (norm_inner_le_norm E Cᵤ)).trans
      (mul_le_mul_of_nonneg_left hcu (norm_nonneg _))
  have h₂ : -(inner ℂ Cₑ U).re ≤ ((R * a') * ‖E‖) * ‖U‖ := by
    calc
      _ = (-(inner ℂ Cₑ U)).re := by rw [Complex.neg_re]
      _ ≤ ‖inner ℂ Cₑ U‖ := by rw [← norm_neg]; exact Complex.re_le_norm _
      _ ≤ ‖Cₑ‖ * ‖U‖ := norm_inner_le_norm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right hce (norm_nonneg _)
  have hsum : ‖E‖ ^ 2 ≤ ‖E‖ * (2 * R * a' * ‖U‖) := by
    rw [hid]
    linarith only [h₁, h₂]
  have hc : 0 ≤ 2 * R * a' * ‖U‖ := by positivity
  have hbound : ‖E‖ ≤ 2 * R * a' * ‖U‖ := by nlinarith only [hsum, hc, norm_nonneg E]
  exact hbound.trans (mul_le_mul_of_nonneg_left (witten_resolvent_norm h mass g R hg k hu)
    (by positivity))

end Phi44.Proofs.Columns
