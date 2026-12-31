module

public import SigmaModel.Statements.Del.Reverse
public import SigmaModel.Proofs.Hist.InverseExists.Closed.HistoryInverseExists
public import SigmaModel.Proofs.Hist.InverseEnergy.Proof

/-!
# `DelTiltCovariance` (P2:L3820–3823)

The weighted deletion covariance. Let `G` be the inverse of minus the generator applied to the
centred test `f`. The generator balance writes `Cov(h, f)` as the deletion form of `h` and `G`.
Cauchy–Schwarz with the weights `t⁻¹` and `t`, and the weighted bound for the inverse
(`HistoryInverseEnergy`), give the estimate.
-/

public section

open MeasureTheory
open scoped ENNReal ComplexConjugate

namespace SigmaModel

open Compact Hist Stiff Grad Del HistoryInverseEnergy

namespace DelTiltCovariance

/-- Cauchy–Schwarz for two families indexed by a finite set, integrated. -/
private theorem sq_integral_sum_mul_le {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} [IsFiniteMeasure μ] {a b : ι → Ω → ℝ}
    (ha : ∀ i, BoundedMeasurable (a i)) (hb : ∀ i, BoundedMeasurable (b i)) :
    (∫ x, ∑ i, a i x * b i x ∂μ) ^ 2 ≤
      (∫ x, ∑ i, a i x ^ 2 ∂μ) * ∫ x, ∑ i, b i x ^ 2 ∂μ := by
  have hint (p q : ι → Ω → ℝ) (hp : ∀ i, BoundedMeasurable (p i))
      (hq : ∀ i, BoundedMeasurable (q i)) : Integrable (fun x => ∑ i, p i x * q i x) μ :=
    integrable_finsetSum _ fun i _ => ((hp i).mul (hq i)).integrable μ
  have haa : Integrable (fun x => ∑ i, a i x ^ 2) μ := by
    simpa only [sq] using hint a a ha ha
  have hbb : Integrable (fun x => ∑ i, b i x ^ 2) μ := by
    simpa only [sq] using hint b b hb hb
  have hab := hint a b ha hb
  have hquad (s : ℝ) : 0 ≤ (∫ x, ∑ i, a i x ^ 2 ∂μ) * (s * s) +
      (-2 * ∫ x, ∑ i, a i x * b i x ∂μ) * s + ∫ x, ∑ i, b i x ^ 2 ∂μ := by
    have h0 : 0 ≤ ∫ x, ∑ i, (s * a i x - b i x) ^ 2 ∂μ :=
      integral_nonneg fun x => Finset.sum_nonneg fun i _ => sq_nonneg _
    have he : (fun x => ∑ i, (s * a i x - b i x) ^ 2) = fun x =>
        ((s * s) * (∑ i, a i x ^ 2) - (2 * s) * (∑ i, a i x * b i x)) + ∑ i, b i x ^ 2 := by
      funext x
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have h1 : Integrable (fun x => (s * s) * (∑ i, a i x ^ 2)) μ := haa.const_mul _
    have h2 : Integrable (fun x => (2 * s) * (∑ i, a i x * b i x)) μ := hab.const_mul _
    have h3 : Integrable (fun x => (s * s) * (∑ i, a i x ^ 2) -
        (2 * s) * (∑ i, a i x * b i x)) μ := h1.sub h2
    rw [he, integral_add h3 hbb, integral_sub h1 h2, integral_const_mul,
      integral_const_mul] at h0
    linarith only [h0]
  have hd := discrim_le_zero hquad
  unfold discrim at hd
  nlinarith only [hd]

section

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
  {d : StepData X Y (Site R R) J n}

/-- The change of a test under the deletion of the label `j`. -/
private def del (F : d.Collection → ℂ) (j : J) (γ : d.Collection) : ℂ :=
  F γ - F (Collection.erase γ j)

/-- The weight of the history at a label, and zero at an empty label. -/
private def slotWeight (t : d.Word → ℝ) (j : J) (γ : d.Collection) : ℝ :=
  Sum.elim (fun _ => 0) t (γ j)

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [NeZero R] in
private theorem del_eq_zero (F : d.Collection → ℂ) {j : J} {γ : d.Collection}
    (h : (γ j).isRight = false) : del F j γ = 0 := by
  have he : Collection.erase γ j = γ := by
    cases hj : γ j with
    | inl a =>
        unfold Collection.erase
        rw [Function.update_eq_self_iff, hj]
    | inr g => simp [hj] at h
  simp [del, he]

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [LinearOrder J] [NeZero R] in
private theorem sum_members {M : Type*} [AddCommMonoid M] (γ : d.Collection) (f : J → M)
    (hf : ∀ j, (γ j).isRight = false → f j = 0) : ∑ j ∈ members γ, f j = ∑ j, f j := by
  refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => hf j ?_
  simpa [members] using hj

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [NeZero R] in
private theorem bounded_del {F : d.Collection → ℂ} (hF : BoundedMeasurable F) (j : J) :
    BoundedMeasurable (del F j) :=
  hF.sub (hF.comp (measurable_erase j))

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
private theorem bounded_slotWeight {t : d.Word → ℝ} (ht : BoundedMeasurable t) (j : J) :
    BoundedMeasurable (slotWeight t j) := by
  obtain ⟨C, hC⟩ := ht.bound
  refine ⟨(measurable_const.sumElim ht.measurable).comp (measurable_pi_apply j),
    max C 0, fun γ => ?_⟩
  unfold slotWeight
  cases γ j with
  | inl a => simp
  | inr g => exact (hC g).trans (le_max_left _ _)

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
private theorem form_eq_sum (E : Set d.Word) (r : State X Y n) (t : d.Word → ℝ)
    (F : d.Collection → ℂ) :
    d.form E r t F = ∫ γ, ∑ j, slotWeight t j γ * ‖del F j γ‖ ^ 2 ∂d.π E r := by
  unfold StepData.form
  refine integral_congr_ae (.of_forall fun γ => ?_)
  dsimp only
  rw [← sum_members γ (fun j => slotWeight t j γ * ‖del F j γ‖ ^ 2)
    (fun j hj => by simp [del_eq_zero F hj])]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold slotWeight del
  cases γ j <;> simp

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
/-- Weighted Cauchy–Schwarz for the deletion form, with reciprocal weights. -/
private theorem norm_sq_bilinear_le (E : Set d.Word) (r : State X Y n)
    [IsFiniteMeasure (d.π E r)] {t : d.Word → ℝ} (ht₀ : ∀ g, 0 < t g)
    (ht : BoundedMeasurable t) (ht' : BoundedMeasurable (fun g => (t g)⁻¹))
    {H G : d.Collection → ℂ} (hH : BoundedMeasurable H) (hG : BoundedMeasurable G) :
    ‖∫ γ, ∑ j ∈ members γ, conj (H γ - H (Collection.erase γ j)) *
        (G γ - G (Collection.erase γ j)) ∂d.π E r‖ ^ 2 ≤
      d.form E r (fun g => (t g)⁻¹) H * d.form E r t G := by
  let a (j : J) (γ : d.Collection) : ℝ :=
    Real.sqrt (slotWeight (fun g => (t g)⁻¹) j γ) * ‖del H j γ‖
  let b (j : J) (γ : d.Collection) : ℝ := Real.sqrt (slotWeight t j γ) * ‖del G j γ‖
  have hsqrt {s : d.Word → ℝ} (hs : BoundedMeasurable s) (j : J) :
      BoundedMeasurable (fun γ => Real.sqrt (slotWeight s j γ)) := by
    obtain ⟨C, hC⟩ := (bounded_slotWeight hs j).bound
    refine ⟨(bounded_slotWeight hs j).measurable.sqrt, Real.sqrt C, fun γ => ?_⟩
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt ((le_abs_self _).trans (hC γ))
  have ha (j : J) : BoundedMeasurable (a j) := (hsqrt ht' j).mul (bounded_del hH j).norm
  have hb (j : J) : BoundedMeasurable (b j) := (hsqrt ht j).mul (bounded_del hG j).norm
  have hslot (s : d.Word → ℝ) (hs : ∀ g, 0 ≤ s g) (j : J) (γ : d.Collection) :
      0 ≤ slotWeight s j γ := by
    unfold slotWeight
    cases γ j with
    | inl _ => exact le_rfl
    | inr g => exact hs g
  have hsqa (j : J) (γ : d.Collection) :
      a j γ ^ 2 = slotWeight (fun g => (t g)⁻¹) j γ * ‖del H j γ‖ ^ 2 := by
    simp only [a, mul_pow, Real.sq_sqrt (hslot _ (fun g => (inv_pos.2 (ht₀ g)).le) j γ)]
  have hsqb (j : J) (γ : d.Collection) :
      b j γ ^ 2 = slotWeight t j γ * ‖del G j γ‖ ^ 2 := by
    simp only [b, mul_pow, Real.sq_sqrt (hslot t (fun g => (ht₀ g).le) j γ)]
  have hab (j : J) (γ : d.Collection) : a j γ * b j γ = ‖conj (del H j γ) * del G j γ‖ := by
    rw [norm_mul, Complex.norm_conj]
    cases hj : γ j with
    | inl u =>
        have h0 : (γ j).isRight = false := by simp [hj]
        simp [a, b, del_eq_zero H h0, del_eq_zero G h0]
    | inr g =>
        simp only [a, b, slotWeight, hj, Sum.elim_inr, Real.sqrt_inv]
        have hs : Real.sqrt (t g) ≠ 0 := (Real.sqrt_pos.2 (ht₀ g)).ne'
        field_simp
  have hCS := sq_integral_sum_mul_le (μ := d.π E r) ha hb
  simp only [hsqa, hsqb] at hCS
  rw [← form_eq_sum E r (fun g => (t g)⁻¹) H, ← form_eq_sum E r t G] at hCS
  refine le_trans ?_ hCS
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  have he (γ : d.Collection) : ∑ j ∈ members γ, conj (H γ - H (Collection.erase γ j)) *
      (G γ - G (Collection.erase γ j)) = ∑ j, conj (del H j γ) * del G j γ :=
    sum_members γ (fun j => conj (del H j γ) * del G j γ)
      (fun j hj => by simp [del_eq_zero G hj])
  simp only [he]
  refine norm_integral_le_of_norm_le ?_ (.of_forall fun γ => ?_)
  · exact integrable_finsetSum _ fun j _ => ((ha j).mul (hb j)).integrable _
  · exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => (hab j γ).ge)

end

end DelTiltCovariance

open DelTiltCovariance in
theorem DelTiltCovariance.proof : DelTiltCovariance.Stmt := by
  classical
  intro n hn α hα C P c₀ cPath sStar hC hc₀ hcPath
  obtain ⟨bEx, hbEx, hEx⟩ :=
    HistoryInverseExists.proof n hn α hα C P c₀ cPath sStar hC hc₀ hcPath
  obtain ⟨bEn, _, hEn⟩ :=
    HistoryInverseEnergy.proof n hn α hα C P c₀ cPath sStar hC hc₀ hcPath
  refine ⟨max bEx bEn, hbEx.trans (le_max_left _ _), ?_⟩
  intro R hR _ X Y J _ _ _ _ _ _ d hb hRules hSmooth hIncoming E hE r hr f h hfm hhm hfb hhb
    o u hu hu'
  obtain ⟨_, _, _, _, _, hnormal⟩ :=
    HistoryNormalisation.proof n hn C P c₀ cPath hC hc₀ hcPath R hR X Y J d hRules hSmooth E hE
  obtain ⟨_, _, hprob, hact⟩ := hnormal r hr
  obtain ⟨G, hG, -⟩ := (hEx R hR X Y J d ((le_max_left _ _).trans hb) hRules hSmooth hIncoming
    E hE).1 r hr f hfm hfb
  have hf := BoundedMeasurable.of_test hfm hfb
  have hh := BoundedMeasurable.of_test hhm hhb
  have hg := BoundedMeasurable.of_test hG.1 hG.2.1
  have hform := (hEn R hR X Y J d ((le_max_right _ _).trans hb) hRules hSmooth hIncoming
    E hE r hr f G hfm hfb hG).1 o u hu hu'
  have hbal := ((HistoryGeneratorBalance.proof n hn C P c₀ cPath hC hc₀ hcPath R hR X Y J d
    hRules hSmooth E hE r hr).2 G h hG.1 hhm hG.2.1 hhb).2.2.2
  have ht := bounded_spatialWeight (d := d) o u
  have ht₀ (g : d.Word) : 0 < spatialWeight d o u g := Real.exp_pos _
  have ht' : BoundedMeasurable (fun g => (spatialWeight d o u g)⁻¹) := by
    have he : (fun g => (spatialWeight d o u g)⁻¹) = spatialWeight d o (-u) := by
      funext g
      simp only [spatialWeight, neg_neg, neg_mul, Real.exp_neg, inv_inv]
    rw [he]
    exact bounded_spatialWeight o (-u)
  -- The covariance is the pairing of `h` with minus the generator of the inverse.
  have hcov : histCov (d.π E r) h f = ∫ γ, conj (h γ) * (-d.generator E r G γ) ∂d.π E r := by
    let mh := ∫ y, h y ∂d.π E r
    let mf := ∫ y, f y ∂d.π E r
    have hcf : BoundedMeasurable (fun γ => f γ - mf) := hf.sub (.const mf)
    have hch : BoundedMeasurable (fun γ => conj (h γ)) := by
      obtain ⟨K, hK⟩ := hh.bound
      exact ⟨Complex.continuous_conj.measurable.comp hh.measurable, K,
        fun γ => (Complex.norm_conj _).trans_le (hK γ)⟩
    have h0 : ∫ γ, (f γ - mf) ∂d.π E r = 0 := by
      rw [integral_sub (hf.integrable _) (integrable_const _), integral_const,
        probReal_univ, one_smul, sub_self]
    calc histCov (d.π E r) h f
        = ∫ γ, (conj (h γ) * (f γ - mf) - conj mh * (f γ - mf)) ∂d.π E r := by
          unfold histCov
          exact integral_congr_ae (.of_forall fun γ => by simp only [mh, mf, map_sub, sub_mul])
      _ = ∫ γ, conj (h γ) * (f γ - mf) ∂d.π E r := by
          rw [integral_sub ((hch.mul hcf).integrable _)
            (((BoundedMeasurable.const (conj mh)).mul hcf).integrable _), integral_const_mul,
            h0, mul_zero, sub_zero]
      _ = ∫ γ, conj (h γ) * (-d.generator E r G γ) ∂d.π E r := by
          refine integral_congr_ae ?_
          filter_upwards [hact] with γ ha
          rw [hG.2.2.2.1 γ ha]
  rw [hcov, hbal]
  refine (norm_sq_bilinear_le E r ht₀ ht ht' hh hg).trans ?_
  have hA : 0 ≤ d.form E r (fun g => (spatialWeight d o u g)⁻¹) h := by
    refine integral_nonneg fun γ => Finset.sum_nonneg fun j _ => ?_
    cases γ j with
    | inl _ => exact le_rfl
    | inr g => exact mul_nonneg (inv_pos.2 (ht₀ g)).le (sq_nonneg _)
  calc _ ≤ d.form E r (fun g => (spatialWeight d o u g)⁻¹) h *
        (4 * d.form E r (spatialWeight d o u) f) := mul_le_mul_of_nonneg_left hform hA
    _ = _ := by ring

end SigmaModel
