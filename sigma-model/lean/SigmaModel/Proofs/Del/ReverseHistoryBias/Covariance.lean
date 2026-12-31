module

public import SigmaModel.Defs.Hist.Deletion
import SigmaModel.Proofs.Hist.InverseEnergy.Proof
import SigmaModel.Proofs.Hist.InverseExists.Closed.HistoryInverseExists
import SigmaModel.Proofs.Hist.Balance.Generator
import SigmaModel.Proofs.Hist.Balance.Insertion
import SigmaModel.Proofs.Hist.Normalisation.Proof

/-!
# The weighted deletion covariance (for `DelReverseHistoryBias`)
P2:L3820–3823. For the history law at a fixed state: the covariance of two bounded tests is
bounded by the weighted deletion form of one of them and a pointwise bound for the reciprocally
weighted deletion differences of the other. Also: a property which holds almost surely under the
history law holds almost surely after the deletion of any member.
-/

public section

namespace SigmaModel.DelReverseHistoryBias

open MeasureTheory Compact Hist
open scoped ComplexConjugate ENNReal

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R] {d : StepData X Y (Site R R) J n}

/-- The sum over the members of a collection. -/
@[expose] def memberSum {V : Type*} [AddCommMonoid V] (Φ : d.Word → J → d.Collection → V)
    (γ : d.Collection) : V :=
  ∑ j : J, Sum.elim (fun _ => 0) (fun g => Φ g j γ) (γ j)

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] [LinearOrder J] in
theorem sum_members_eq {V : Type*} [AddCommMonoid V] (Φ : d.Word → J → d.Collection → V)
    (γ : d.Collection) :
    ∑ j ∈ members γ, Sum.elim (fun _ => 0) (fun g => Φ g j γ) (γ j) = memberSum Φ γ := by
  refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
  cases h : γ j with
  | inl _ => rfl
  | inr g => exact (hj (by simp [members, h])).elim

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] [LinearOrder J] in
theorem measurable_memberSum {V : Type*} [AddCommMonoid V] [MeasurableSpace V]
    [MeasurableAdd₂ V] {Φ : d.Word → J → d.Collection → V}
    (hΦ : ∀ j, Measurable fun z : d.Word × d.Collection => Φ z.1 j z.2) :
    Measurable (memberSum Φ) := by
  refine Finset.measurable_sum _ fun j _ => ?_
  have h : Measurable fun z : (Unit ⊕ d.Word) × d.Collection =>
      Sum.elim (fun _ => 0) (fun g => Φ g j z.2) z.1 := by
    have hm := ((measurable_const : Measurable fun _ : Unit × d.Collection => (0 : V)).sumElim
      (hΦ j)).comp (MeasurableEquiv.sumProdDistrib Unit d.Word d.Collection).measurable
    convert hm using 1
    funext ⟨z, γ⟩
    cases z <;> rfl
  exact h.comp ((measurable_pi_apply j).prodMk
    (measurable_id : Measurable (id : d.Collection → d.Collection)))

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] [LinearOrder J] in
theorem norm_memberSum_le {V : Type*} [SeminormedAddCommGroup V]
    {Φ : d.Word → J → d.Collection → V} {K : ℝ} (hK : 0 ≤ K) (h : ∀ g j γ, ‖Φ g j γ‖ ≤ K)
    (γ : d.Collection) : ‖memberSum Φ γ‖ ≤ Fintype.card J * K := by
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ K fun j _ => ?_).trans_eq
    (by rw [nsmul_eq_mul, Finset.card_univ]))
  cases γ j with
  | inl _ => simpa using hK
  | inr g => exact h g j γ

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] [LinearOrder J] in
theorem integrable_memberSum {V : Type*} [NormedAddCommGroup V] [MeasurableSpace V]
    [OpensMeasurableSpace V] [SecondCountableTopology V] [MeasurableAdd₂ V]
    {Φ : d.Word → J → d.Collection → V}
    (hΦ : ∀ j, Measurable fun z : d.Word × d.Collection => Φ z.1 j z.2)
    {K : ℝ} (hK : 0 ≤ K) (h : ∀ g j γ, ‖Φ g j γ‖ ≤ K)
    (μ : Measure d.Collection) [IsFiniteMeasure μ] : Integrable (memberSum Φ) μ :=
  Integrable.of_bound (measurable_memberSum hΦ).aestronglyMeasurable _
    (.of_forall (norm_memberSum_le hK h))

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] [Fintype J] in
/-- The squared deletion difference is a measurable function of the word and the collection. -/
theorem measurable_diff {F : d.Collection → ℂ} (hF : Measurable F) (j : J) :
    Measurable fun z : d.Word × d.Collection => F z.2 - F (Collection.erase z.2 j) :=
  (hF.comp measurable_snd).sub
    (hF.comp ((HistoryInverseEnergy.measurable_erase j).comp measurable_snd))

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] [LinearOrder J]
  [Fintype J] in
theorem measurable_spatialWeight (o : Site R R) (u : ℝ) :
    Measurable fun g : d.Word => spatialWeight d o u g :=
  HistoryInverseEnergy.measurable_shape_fun (fun s : Shape J d.budget =>
    Real.exp (-u * ((s.1.biUnion fun j => (d.rules j).patch).sup (siteDist o) : ℕ)))

/-- A property which holds almost surely under the history law holds almost surely after
the deletion of any member (the insertion balance). -/
theorem ae_erase {C c₀ cPath : ℝ} {P : ℕ} (hn : 3 ≤ n) (hC : 1 ≤ C) (hc : 0 < c₀)
    (hcP : 0 < cPath) (hR : 3 ≤ R) (hRules : RuleProperties d C P c₀ cPath)
    (hSmooth : RuleSmooth d C P) {r : State X Y n} (hr : r ∈ d.chart)
    {Q : d.Collection → Prop} (hQ : ∀ᵐ γ ∂d.π ∅ r, Q γ) :
    ∀ᵐ γ ∂d.π ∅ r, ∀ j g, γ j = Sum.inr g → Q (Collection.erase γ j) := by
  classical
  set N := toMeasurable (d.π ∅ r) {γ | ¬Q γ} with hNdef
  have hN : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN0 : d.π ∅ r N = 0 := by
    rw [hNdef, measure_toMeasurable]
    exact ae_iff.1 hQ
  have hbal := HistoryInsertionBalance.proof n hn C P c₀ cPath hC hc hcP R hR X Y J d hRules
    hSmooth ∅ MeasurableSet.empty r hr (fun z => N.indicator 1 z.1)
    ((measurable_one.indicator hN).comp measurable_fst)
  have hright : (∫⁻ γ, ∫⁻ g, ENNReal.ofReal (d.rate ∅ r γ g) * N.indicator 1 γ
      ∂historyReference (rules := d.rules) (budget := d.budget) d.cap ∂d.π ∅ r) = 0 := by
    refine (lintegral_congr_ae (g := fun _ => 0) ?_).trans lintegral_zero
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN0] with γ hγ
    simp [Set.indicator_of_notMem hγ]
  rw [hright] at hbal
  have hm : Measurable fun γ : d.Collection => ∑ j : J, match γ j with
      | Sum.inl _ => 0
      | Sum.inr _ => N.indicator (1 : d.Collection → ℝ≥0∞) (Collection.erase γ j) :=
    HistoryInverseEnergy.measurable_member_sum (d := d)
      (f := fun z => N.indicator 1 z.1) ((measurable_one.indicator hN).comp measurable_fst)
  have hzero : ∫⁻ γ, ∑ j : J, (match γ j with
      | Sum.inl _ => 0
      | Sum.inr _ => N.indicator (1 : d.Collection → ℝ≥0∞) (Collection.erase γ j)) ∂d.π ∅ r
      = 0 := by
    refine (lintegral_congr fun γ => Finset.sum_congr rfl fun j _ => ?_).trans hbal
    cases γ j <;> rfl
  filter_upwards [(lintegral_eq_zero_iff hm).1 hzero] with γ hγ j g hj
  have h0 := (Finset.sum_eq_zero_iff.1 hγ) j (Finset.mem_univ j)
  rw [hj] at h0
  by_contra hcon
  have hmem : Collection.erase γ j ∈ N := subset_toMeasurable _ _ hcon
  simp [Set.indicator_of_mem hmem] at h0

/-- From a quadratic family of bounds to the product bound. -/
theorem sq_le_of_forall_young {x A B : ℝ} (hx : 0 ≤ x) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : ∀ l : ℝ, 0 < l → x ≤ (l * A + B / l) / 2) : x ^ 2 ≤ A * B := by
  rcases hx.eq_or_lt with rfl | hx'
  · simpa using mul_nonneg hA hB
  rcases hA.eq_or_lt with rfl | hA'
  · have hl : 0 < (B + 1) / x := div_pos (by linarith) hx'
    have h' := h _ hl
    rw [mul_zero, zero_add, div_div_eq_mul_div, le_div_iff₀ two_pos,
      le_div_iff₀ (by linarith)] at h'
    nlinarith
  · have h' := h (x / A) (div_pos hx' hA')
    rw [div_mul_cancel₀ _ hA'.ne', div_div_eq_mul_div] at h'
    have h2 : x ≤ B * A / x := by linarith
    rw [le_div_iff₀ hx'] at h2
    nlinarith

private theorem young_weighted {a b w l : ℝ} (hw : 0 < w) (hl : 0 < l) :
    a * b ≤ (l * (w⁻¹ * a ^ 2) + w * b ^ 2 / l) / 2 := by
  have h : l * (w⁻¹ * a ^ 2) + w * b ^ 2 / l - 2 * (a * b) =
      (l * a - w * b) ^ 2 / (w * l) := by
    field_simp
    ring
  have h0 : 0 ≤ (l * a - w * b) ^ 2 / (w * l) := by positivity
  linarith

/-- P2:L3820–3823. The covariance is bounded by the form of `F` with the spatial weights and
the reciprocally weighted deletion differences of `h`. -/
theorem cov_le_form : ∀ n : ℕ, 3 ≤ n → ∀ α : ℝ, 0 < α →
    ∀ (C : ℝ) (P : ℕ) (c₀ cPath : ℝ) (sStar : ℕ), 1 ≤ C → 0 < c₀ → 0 < cPath →
    ∃ b₀ : ℝ, 1 ≤ b₀ ∧
    ∀ R : ℕ, 3 ≤ R → ∀ [NeZero R],
    ∀ (X Y J : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
      [Fintype J] [LinearOrder J],
    ∀ d : StepData X Y (Site R R) J n, b₀ ≤ d.b →
      RuleProperties d C P c₀ cPath → RuleSmooth d C P → Incoming d C P α sStar →
    ∀ r ∈ d.chart, ∀ h F : d.Collection → ℂ, Measurable h → Measurable F →
      boundedTest h → boundedTest F → ∀ (o : Site R R) (u : ℝ), 0 ≤ u → u ≤ α / 16 →
    ∀ Φ : d.Collection → ℝ, Integrable Φ (d.π ∅ r) →
      (∀ᵐ γ ∂d.π ∅ r, memberSum (d := d) (fun g j γ => (spatialWeight d o u g)⁻¹ *
        ‖h γ - h (Collection.erase γ j)‖ ^ 2) γ ≤ Φ γ) →
    ∀ M : ℝ, 0 ≤ M → ∫ γ, Φ γ ∂d.π ∅ r ≤ M →
      ‖histCov (d.π ∅ r) h F‖ ^ 2 ≤ M * (4 * d.form ∅ r (spatialWeight d o u) F) := by
  intro n hn α hα C P c₀ cPath sStar hC hc₀ hcP
  obtain ⟨b₁, hb₁, hExists⟩ :=
    HistoryInverseExists.proof n hn α hα C P c₀ cPath sStar hC hc₀ hcP
  obtain ⟨b₂, _, hEnergy⟩ :=
    HistoryInverseEnergy.proof n hn α hα C P c₀ cPath sStar hC hc₀ hcP
  refine ⟨max b₁ b₂, hb₁.trans (le_max_left _ _), ?_⟩
  intro R hR _ X Y J _ _ _ _ _ _ d hb hRules hSmooth hInc r hr h F hhm hFm hhb hFb o u hu huα
    Φ hΦ hle M hM hΦM
  obtain ⟨G, hG, -⟩ := (hExists R hR X Y J d ((le_max_left _ _).trans hb) hRules hSmooth hInc
    ∅ MeasurableSet.empty).1 r hr F hFm hFb
  have hform := (hEnergy R hR X Y J d ((le_max_right _ _).trans hb) hRules hSmooth hInc
    ∅ MeasurableSet.empty r hr F G hFm hFb hG).1 o u hu huα
  obtain ⟨-, -, -, -, -, hnormal⟩ := HistoryNormalisation.proof n hn C P c₀ cPath hC hc₀ hcP
    R hR X Y J d hRules hSmooth ∅ MeasurableSet.empty
  obtain ⟨-, -, hprob, hact⟩ := hnormal r hr
  have hbal := ((HistoryGeneratorBalance.proof n hn C P c₀ cPath hC hc₀ hcP R hR X Y J d
    hRules hSmooth ∅ MeasurableSet.empty r hr).2 G h hG.1 hhm hG.2.1 hhb)
  obtain ⟨Kh, hKh0, hKh⟩ := hhb
  obtain ⟨KF, hKF0, hKF⟩ := hFb
  obtain ⟨KG, hKG0, hKG⟩ := hG.2.1
  set π := d.π ∅ r with hπ
  set t : d.Word → ℝ := spatialWeight d o u with ht
  have htpos : ∀ g, 0 < t g := fun g => Real.exp_pos _
  have ht1 : ∀ g, t g ≤ 1 := by
    intro g
    refine Real.exp_le_one_iff.2 ?_
    have : (0 : ℝ) ≤ ((g.sites.sup (siteDist o) : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have htinv : ∀ g, (t g)⁻¹ ≤
      Real.exp (u * ((Finset.univ.sup (siteDist o) : ℕ) : ℝ)) := by
    intro g
    rw [ht]
    unfold spatialWeight
    rw [← Real.exp_neg, neg_mul, neg_neg]
    gcongr
    exact Finset.subset_univ _
  have htm : Measurable t := measurable_spatialWeight o u
  have hdiff : ∀ {E : d.Collection → ℂ} {K : ℝ}, (∀ γ, ‖E γ‖ ≤ K) → ∀ γ j,
      ‖E γ - E (Collection.erase γ j)‖ ≤ 2 * K := fun hE γ j =>
    (norm_sub_le _ _).trans (by linarith [hE γ, hE (Collection.erase γ j)])
  -- the covariance as the deletion form
  have hF : Integrable F π := Integrable.of_bound hFm.aestronglyMeasurable KF (.of_forall hKF)
  have hh : Integrable h π := Integrable.of_bound hhm.aestronglyMeasurable Kh (.of_forall hKh)
  set mF := ∫ γ, F γ ∂π with hmF
  have hFc : Integrable (fun γ => F γ - mF) π := hF.sub (integrable_const _)
  have hhF : Integrable (fun γ => conj (h γ) * (F γ - mF)) π := by
    refine hFc.bdd_mul (c := Kh)
      (Complex.continuous_conj.measurable.comp hhm).aestronglyMeasurable
      (.of_forall fun γ => ?_)
    rw [Complex.norm_conj]
    exact hKh γ
  have hcov : histCov π h F = ∫ γ, conj (h γ) * (F γ - mF) ∂π := by
    unfold histCov
    set mh := ∫ γ, h γ ∂π
    have e : ∀ γ, conj (h γ - mh) * (F γ - mF) =
        conj (h γ) * (F γ - mF) - conj mh * (F γ - mF) := fun γ => by
      rw [map_sub, sub_mul]
    simp only [← hmF, e]
    have h0 : ∫ γ, (F γ - mF) ∂π = 0 := by
      rw [integral_sub hF (integrable_const _), integral_const, probReal_univ, one_smul, hmF,
        sub_self]
    rw [integral_sub hhF (hFc.const_mul _), integral_const_mul, h0, mul_zero, sub_zero]
  have heq : histCov π h F = ∫ γ, memberSum (d := d) (fun _ j γ =>
      conj (h γ - h (Collection.erase γ j)) * (G γ - G (Collection.erase γ j))) γ ∂π := by
    rw [hcov]
    have h1 : ∫ γ, conj (h γ) * (F γ - mF) ∂π =
        ∫ γ, conj (h γ) * (-d.generator ∅ r G γ) ∂π := by
      refine integral_congr_ae ?_
      filter_upwards [hact] with γ hγ
      rw [hG.2.2.2.1 γ hγ, hmF, hπ]
    rw [h1, hbal.2.2.2]
    refine integral_congr_ae (.of_forall fun γ => ?_)
    dsimp only
    rw [← sum_members_eq]
    refine Finset.sum_congr rfl fun j hj => ?_
    cases hc : γ j with
    | inl _ => simp [members, hc] at hj
    | inr g => rfl
  -- the two weighted sums
  set A : d.Collection → ℝ := memberSum (d := d) (fun g j γ =>
    (t g)⁻¹ * ‖h γ - h (Collection.erase γ j)‖ ^ 2) with hAdef
  set B : d.Collection → ℝ := memberSum (d := d) (fun g j γ =>
    t g * ‖G γ - G (Collection.erase γ j)‖ ^ 2) with hBdef
  have hAi : Integrable A π := by
    refine integrable_memberSum (fun j => ?_)
      (K := Real.exp (u * ((Finset.univ.sup (siteDist o) : ℕ) : ℝ)) * (2 * Kh) ^ 2)
      (by positivity) (fun g j γ => ?_) π
    · exact ((htm.comp measurable_fst).inv).mul ((measurable_diff hhm j).norm.pow_const 2)
    · rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.2 (htpos g).le) (sq_nonneg _))]
      exact mul_le_mul (htinv g) (pow_le_pow_left₀ (norm_nonneg _) (hdiff hKh γ j) 2)
        (sq_nonneg _) (Real.exp_pos _).le
  have hBi : Integrable B π := by
    refine integrable_memberSum (fun j => ?_) (K := 1 * (2 * KG) ^ 2)
      (by positivity) (fun g j γ => ?_) π
    · exact (htm.comp measurable_fst).mul ((measurable_diff hG.1 j).norm.pow_const 2)
    · rw [Real.norm_of_nonneg (mul_nonneg (htpos g).le (sq_nonneg _))]
      exact mul_le_mul (ht1 g) (pow_le_pow_left₀ (norm_nonneg _) (hdiff hKG γ j) 2)
        (sq_nonneg _) zero_le_one
  have hformG : d.form ∅ r t G = ∫ γ, B γ ∂π := by
    unfold StepData.form
    refine integral_congr_ae (.of_forall fun γ => ?_)
    dsimp only
    rw [hBdef, ← sum_members_eq]
    refine Finset.sum_congr rfl fun j _ => ?_
    cases γ j <;> rfl
  have hformF : 0 ≤ d.form ∅ r t F := by
    unfold StepData.form
    refine integral_nonneg fun γ => Finset.sum_nonneg fun j _ => ?_
    cases γ j with
    | inl _ => exact le_rfl
    | inr g => exact mul_nonneg (htpos g).le (sq_nonneg _)
  have hA0 : ∫ γ, A γ ∂π ≤ M := (integral_mono_ae hAi hΦ hle).trans hΦM
  refine sq_le_of_forall_young (norm_nonneg _) hM (by positivity) fun l hl => ?_
  have hpoint : ∀ γ, ‖memberSum (d := d) (fun _ j γ => conj (h γ - h (Collection.erase γ j)) *
      (G γ - G (Collection.erase γ j))) γ‖ ≤ (l * A γ + B γ / l) / 2 := by
    intro γ
    rw [hAdef, hBdef]
    unfold memberSum
    rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib, Finset.sum_div]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    cases γ j with
    | inl _ => simp
    | inr g =>
      simp only [Sum.elim_inr, norm_mul, Complex.norm_conj]
      exact young_weighted (htpos g) hl
  have hsum : Integrable (fun γ => (l * A γ + B γ / l) / 2) π :=
    ((hAi.const_mul l).add (hBi.div_const l)).div_const 2
  have hbound : ‖histCov π h F‖ ≤ ∫ γ, (l * A γ + B γ / l) / 2 ∂π := by
    rw [heq]
    exact norm_integral_le_of_norm_le hsum (.of_forall hpoint)
  rw [integral_div, integral_add (hAi.const_mul l) (hBi.div_const l), integral_const_mul,
    integral_div, ← hformG] at hbound
  refine hbound.trans ?_
  gcongr

end SigmaModel.DelReverseHistoryBias
