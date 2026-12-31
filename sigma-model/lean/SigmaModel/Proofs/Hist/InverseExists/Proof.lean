module

public import SigmaModel.Statements.Hist.Inverse
public import SigmaModel.Statements.Hist.Law
public import SigmaModel.Statements.Hist.Rates
public import SigmaModel.Proofs.Hist.InverseExists.Inverse

/-!
# HistoryInverseExists (P2:L2082–2087)

At a fixed strength and volume the generator has bounded rates, so
`1 + ε 𝒢` is a Markov kernel for one `ε` which depends only on the volume and
the budget. The centred inverse is the resolvent series of this discrete chain,
which replaces the semigroup `e^{s𝒢}` of L2082–2087. Each term is jointly
measurable in the field and the collection.

The law, the birth rates, the rows of L2079 and the stationarity of `π_r` are
taken from their statements.
-/

public section

open MeasureTheory SigmaModel.Compact SigmaModel.Hist
open scoped ENNReal ComplexConjugate

namespace SigmaModel

namespace HistoryInverseExists

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
  {d : StepData X Y (Site R R) J n} {E : Set d.Word} {r : State X Y n}

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
/-- The generator of a test which is `u + i v` on the active states. -/
lemma generator_split (S : Setting d E) {γ : d.Collection} (hγ : d.active E r γ)
    {G : d.Collection → ℂ} {u v : d.Collection → ℝ} (hu : Measurable u) (hv : Measurable v)
    {M N : ℝ} (hM : ∀ x, |u x| ≤ M) (hN : ∀ x, |v x| ≤ N)
    (hG : ∀ x, d.active E r x → G x = u x + Complex.I * v x) :
    d.generator E r G γ = gen d E r u γ + Complex.I * gen d E r v γ := by
  classical
  have hI : ∀ (f : d.Collection → ℝ), Measurable f → ∀ K : ℝ, (∀ x, |f x| ≤ K) →
      Integrable (fun g => d.rate E r γ g * (f (Collection.insert γ g) - f γ)) (ref d) :=
    fun f hf K hK => integrable_rate_mul S r γ
      ((hf.comp (measurable_insert_word γ)).sub_const _) (M := K + K)
      fun g => (abs_sub _ _).trans (add_le_add (hK _) (hK _))
  have hsum : (∑ j ∈ members γ, (G (Collection.erase γ j) - G γ)) =
      ((∑ j ∈ members γ, (u (Collection.erase γ j) - u γ) : ℝ) : ℂ) +
        Complex.I * ((∑ j ∈ members γ, (v (Collection.erase γ j) - v γ) : ℝ) : ℂ) := by
    push_cast
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hG _ (active_erase hγ j), hG _ hγ]
    ring
  have hint : (∫ g, (d.rate E r γ g : ℂ) * d.delta E r G γ g ∂ref d) =
      ((∫ g, d.rate E r γ g * (u (Collection.insert γ g) - u γ) ∂ref d : ℝ) : ℂ) +
        Complex.I *
          ((∫ g, d.rate E r γ g * (v (Collection.insert γ g) - v γ) ∂ref d : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal, ← integral_complex_ofReal, ← integral_const_mul,
      ← integral_add (hI u hu M hM).ofReal ((hI v hv N hN).ofReal.const_mul _)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
    by_cases had : d.admits E r γ g
    · have h : d.delta E r G γ g = G (Collection.insert γ g) - G γ := by
        unfold StepData.delta
        exact ite_eq_left had
      simp only [h, hG _ (active_of_admits had), hG _ hγ]
      push_cast
      ring
    · simp [rate_of_not had]
  have h : d.generator E r G γ = (∑ j ∈ members γ, (G (Collection.erase γ j) - G γ)) +
      ∫ g, (d.rate E r γ g : ℂ) * d.delta E r G γ g ∂ref d := by
    unfold StepData.generator
    exact ite_eq_left hγ
  rw [h, hsum, hint]
  unfold gen
  push_cast
  ring

/-- The mean of a test against the law, written on the fixed reference measure. -/
@[expose] noncomputable def mean (d : StepData X Y (Site R R) J n) (E : Set d.Word)
    (Φ : State X Y n × d.Collection → ℝ) (r : State X Y n) : ℝ :=
  ∫ γ, d.weight E r γ / d.Z E r * Φ (r, γ) ∂(d.weights E).reference

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
lemma measurable_mean (S : Setting d E) [SFinite (d.weights E).reference]
    {Φ : State X Y n × d.Collection → ℝ} (hΦ : Measurable Φ) : Measurable (mean d E Φ) := by
  have hw : Measurable (fun z : State X Y n × d.Collection => d.weight E z.1 z.2) := S.weight
  have hZ : Measurable (fun r => d.Z E r) :=
    (hw.stronglyMeasurable.integral_prod_right'
      (ν := (d.weights E).reference)).measurable
  have h : Measurable (fun z : State X Y n × d.Collection =>
      d.weight E z.1 z.2 / d.Z E z.1 * Φ z) :=
    (hw.div (hZ.comp measurable_fst)).mul hΦ
  exact (h.stronglyMeasurable.integral_prod_right'
    (ν := (d.weights E).reference)).measurable

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
lemma mean_eq (S : Setting d E) (hw0 : ∀ γ, 0 ≤ d.weight E r γ) (hZ : 0 ≤ d.Z E r)
    (Φ : State X Y n × d.Collection → ℝ) :
    mean d E Φ r = ∫ γ, Φ (r, γ) ∂d.π E r := by
  have hw : Measurable (d.weight E r) :=
    Measurable.comp (g := fun z : State X Y n × d.Collection => d.weight E z.1 z.2)
      (f := Prod.mk r) S.weight measurable_prodMk_left
  have h : d.π E r = (d.weights E).reference.withDensity
      (fun γ => ENNReal.ofReal (d.weight E r γ / d.Z E r)) := rfl
  rw [h, integral_withDensity_eq_integral_toReal_smul (hw.div_const _).ennreal_ofReal
    (Filter.Eventually.of_forall fun γ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun γ => ?_)
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (div_nonneg (hw0 γ) hZ)]

omit [DecidableEq X] [DecidableEq Y] in
/-- Two solutions of the inverse equation coincide. -/
lemma unique (S : Setting d E) (hA : AtPoint d E r) {F G₁ G₂ : d.Collection → ℂ}
    (h₁ : d.inverseEquation E r F G₁) (h₂ : d.inverseEquation E r F G₂) : G₁ = G₂ := by
  have := hA.prob
  have := markov_kernel S
  obtain ⟨hm₁, ⟨K₁, -, hK₁⟩, h0₁, heq₁, hout₁⟩ := h₁
  obtain ⟨hm₂, ⟨K₂, -, hK₂⟩, h0₂, heq₂, hout₂⟩ := h₂
  have hre : ∀ {G : d.Collection → ℂ} {K : ℝ}, (∀ x, ‖G x‖ ≤ K) → ∀ x, |(G x).re| ≤ K :=
    fun h x => (Complex.abs_re_le_norm _).trans (h x)
  have him : ∀ {G : d.Collection → ℂ} {K : ℝ}, (∀ x, ‖G x‖ ≤ K) → ∀ x, |(G x).im| ≤ K :=
    fun h x => (Complex.abs_im_le_norm _).trans (h x)
  have split : ∀ {G : d.Collection → ℂ} {K : ℝ}, Measurable G → (∀ x, ‖G x‖ ≤ K) →
      ∀ γ, d.active E r γ → d.generator E r G γ =
        gen d E r (fun x => (G x).re) γ + Complex.I * gen d E r (fun x => (G x).im) γ :=
    fun hm hK γ hγ => generator_split S hγ (Complex.measurable_re.comp hm)
      (Complex.measurable_im.comp hm) (hre hK) (him hK)
      fun x _ => by rw [mul_comm, Complex.re_add_im]
  have gens : ∀ γ, d.active E r γ →
      gen d E r (fun x => (G₁ x).re) γ = gen d E r (fun x => (G₂ x).re) γ ∧
        gen d E r (fun x => (G₁ x).im) γ = gen d E r (fun x => (G₂ x).im) γ := by
    intro γ hγ
    have h : d.generator E r G₁ γ = d.generator E r G₂ γ :=
      neg_injective ((heq₁ γ hγ).trans (heq₂ γ hγ).symm)
    rw [split hm₁ hK₁ γ hγ, split hm₂ hK₂ γ hγ] at h
    exact ⟨by simpa using congrArg Complex.re h, by simpa using congrArg Complex.im h⟩
  have zero : ∀ (u₁ u₂ : d.Collection → ℝ), Measurable u₁ → Measurable u₂ →
      (∀ x, |u₁ x| ≤ K₁) → (∀ x, |u₂ x| ≤ K₂) →
      (∀ γ, d.active E r γ → gen d E r u₁ γ = gen d E r u₂ γ) →
      (∫ γ, u₁ γ ∂d.π E r) = (∫ γ, u₂ γ ∂d.π E r) →
      ∀ γ, d.active E r γ → u₁ γ = u₂ γ := by
    intro u₁ u₂ hu₁ hu₂ hb₁ hb₂ hg hmean γ hγ
    have hi : ∀ (ν : Measure d.Collection) [IsFiniteMeasure ν],
        Integrable u₁ ν ∧ Integrable u₂ ν := fun ν _ =>
      ⟨Integrable.of_bound hu₁.aestronglyMeasurable K₁ (Filter.Eventually.of_forall hb₁),
        Integrable.of_bound hu₂.aestronglyMeasurable K₂ (Filter.Eventually.of_forall hb₂)⟩
    have h := harmonic_zero S hA (h := fun x => u₁ x - u₂ x) (hu₁.sub hu₂)
      (M := K₁ + K₂) (fun x => (abs_sub _ _).trans (add_le_add (hb₁ x) (hb₂ x)))
      (fun γ hγ => by
        rw [integral_sub (hi _).1 (hi _).2, integral_kernel S hγ hu₁ hb₁,
          integral_kernel S hγ hu₂ hb₂, hg γ hγ]
        ring)
      (by rw [integral_sub (hi _).1 (hi _).2, hmean, sub_self]) hγ
    exact sub_eq_zero.mp h
  have hint : ∀ {G : d.Collection → ℂ} {K : ℝ}, Measurable G → (∀ x, ‖G x‖ ≤ K) →
      Integrable G (d.π E r) := fun hm hK =>
    Integrable.of_bound hm.aestronglyMeasurable _ (Filter.Eventually.of_forall hK)
  have mre : ∫ γ, (G₁ γ).re ∂d.π E r = ∫ γ, (G₂ γ).re ∂d.π E r := by
    have a := integral_re (hint hm₁ hK₁)
    have b := integral_re (hint hm₂ hK₂)
    simp only [RCLike.re_to_complex] at a b
    rw [a, b, h0₁, h0₂]
  have mim : ∫ γ, (G₁ γ).im ∂d.π E r = ∫ γ, (G₂ γ).im ∂d.π E r := by
    have a := integral_im (hint hm₁ hK₁)
    have b := integral_im (hint hm₂ hK₂)
    simp only [RCLike.im_to_complex] at a b
    rw [a, b, h0₁, h0₂]
  funext γ
  by_cases hγ : d.active E r γ
  · refine Complex.ext ?_ ?_
    · exact zero _ _ (Complex.measurable_re.comp hm₁) (Complex.measurable_re.comp hm₂)
        (hre hK₁) (hre hK₂) (fun γ hγ => (gens γ hγ).1) mre γ hγ
    · exact zero _ _ (Complex.measurable_im.comp hm₁) (Complex.measurable_im.comp hm₂)
        (him hK₁) (him hK₂) (fun γ hγ => (gens γ hγ).2) mim γ hγ
  · rw [hout₁ γ hγ, hout₂ γ hγ]

omit [DecidableEq X] [DecidableEq Y] in
/-- The common inverse, jointly measurable in the field and the collection. -/
lemma exists_joint (S : Setting d E) [SFinite (d.weights E).reference]
    (hA : ∀ r ∈ d.chart, AtPoint d E r)
    (hw : ∀ r ∈ d.chart, (∀ γ, 0 ≤ d.weight E r γ) ∧ 0 ≤ d.Z E r)
    {F : State X Y n × d.Collection → ℂ} (hF : Measurable F) (hb : boundedTest F) :
    ∃ G : State X Y n × d.Collection → ℂ, Measurable G ∧
      ∀ r ∈ d.chart, d.inverseEquation E r (fun γ => F (r, γ)) (fun γ => G (r, γ)) := by
  classical
  obtain ⟨K, -, hK⟩ := hb
  have hFr : Measurable (fun z => (F z).re) := Complex.measurable_re.comp hF
  have hFi : Measurable (fun z => (F z).im) := Complex.measurable_im.comp hF
  let u := series S (fun z => (F z).re - mean d E (fun w => (F w).re) z.1)
  let v := series S (fun z => (F z).im - mean d E (fun w => (F w).im) z.1)
  have hum : Measurable u :=
    measurable_series S (hFr.sub ((measurable_mean S hFr).comp measurable_fst))
  have hvm : Measurable v :=
    measurable_series S (hFi.sub ((measurable_mean S hFi).comp measurable_fst))
  let G : State X Y n × d.Collection → ℂ := fun z =>
    if d.active E z.1 z.2 then u z + Complex.I * v z else 0
  have hGm : Measurable G :=
    Measurable.ite (measurableSet_active S)
      ((Complex.measurable_ofReal.comp hum).add
        ((Complex.measurable_ofReal.comp hvm).const_mul _)) measurable_const
  refine ⟨G, hGm, fun r hr => ?_⟩
  have hAr := hA r hr
  have := hAr.prob
  obtain ⟨⟨Ku, hKu⟩, hu0, hueq⟩ := real_inverse S hAr hFr
    (M := K) (fun γ => (Complex.abs_re_le_norm _).trans (hK _))
    (m := mean d E (fun w => (F w).re))
    (mean_eq S (hw r hr).1 (hw r hr).2 (fun w => (F w).re))
  obtain ⟨⟨Kv, hKv⟩, hv0, hveq⟩ := real_inverse S hAr hFi
    (M := K) (fun γ => (Complex.abs_im_le_norm _).trans (hK _))
    (m := mean d E (fun w => (F w).im))
    (mean_eq S (hw r hr).1 (hw r hr).2 (fun w => (F w).im))
  have humr : Measurable (fun γ => u (r, γ)) := hum.comp measurable_prodMk_left
  have hvmr : Measurable (fun γ => v (r, γ)) := hvm.comp measurable_prodMk_left
  have hKu0 : 0 ≤ Ku := (abs_nonneg _).trans (hKu empty)
  have hKv0 : 0 ≤ Kv := (abs_nonneg _).trans (hKv empty)
  have hui : Integrable (fun γ => u (r, γ)) (d.π E r) :=
    Integrable.of_bound humr.aestronglyMeasurable Ku (Filter.Eventually.of_forall hKu)
  have hvi : Integrable (fun γ => v (r, γ)) (d.π E r) :=
    Integrable.of_bound hvmr.aestronglyMeasurable Kv (Filter.Eventually.of_forall hKv)
  have hGa : ∀ γ, d.active E r γ → G (r, γ) = u (r, γ) + Complex.I * v (r, γ) :=
    fun γ hγ => ite_eq_left hγ
  refine ⟨hGm.comp measurable_prodMk_left, ⟨Ku + Kv, add_nonneg hKu0 hKv0, fun γ => ?_⟩,
    ?_, fun γ hγ => ?_, fun γ hγ => ite_eq_right hγ⟩
  · change ‖if d.active E r γ then
      (u (r, γ) : ℂ) + Complex.I * v (r, γ) else 0‖ ≤ Ku + Kv
    split_ifs
    · refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real]
      exact add_le_add (hKu γ) (hKv γ)
    · rw [norm_zero]
      exact add_nonneg hKu0 hKv0
  · rw [integral_congr_ae (hAr.ae.mono hGa),
      integral_add hui.ofReal (hvi.ofReal.const_mul _), integral_const_mul]
    have a : ∫ γ, ((u (r, γ) : ℝ) : ℂ) ∂d.π E r = 0 := by
      rw [integral_complex_ofReal, show (∫ γ, u (r, γ) ∂d.π E r) = 0 from hu0,
        Complex.ofReal_zero]
    have b : ∫ γ, ((v (r, γ) : ℝ) : ℂ) ∂d.π E r = 0 := by
      rw [integral_complex_ofReal, show (∫ γ, v (r, γ) ∂d.π E r) = 0 from hv0,
        Complex.ofReal_zero]
    change (∫ γ, ((u (r, γ) : ℝ) : ℂ) ∂d.π E r) +
      Complex.I * (∫ γ, ((v (r, γ) : ℝ) : ℂ) ∂d.π E r) = 0
    rw [a, b, mul_zero, add_zero]
  · have hgen := generator_split S (G := fun x => G (r, x)) hγ humr hvmr hKu hKv hGa
    have hFint : Integrable (fun γ => F (r, γ)) (d.π E r) :=
      Integrable.of_bound (hF.comp measurable_prodMk_left).aestronglyMeasurable K
        (Filter.Eventually.of_forall fun γ => hK _)
    have hFmean : ∫ γ, F (r, γ) ∂d.π E r =
        (mean d E (fun w => (F w).re) r : ℂ) +
          (mean d E (fun w => (F w).im) r : ℂ) * Complex.I := by
      have a := integral_re hFint
      have b := integral_im hFint
      simp only [RCLike.re_to_complex] at a
      simp only [RCLike.im_to_complex] at b
      rw [mean_eq S (hw r hr).1 (hw r hr).2, mean_eq S (hw r hr).1 (hw r hr).2, a, b,
        Complex.re_add_im]
    have a := congrArg (fun x : ℝ => (x : ℂ)) (hueq γ hγ)
    have b := congrArg (fun x : ℝ => (x : ℂ)) (hveq γ hγ)
    simp only [Complex.ofReal_neg, Complex.ofReal_sub] at a b
    rw [hgen, hFmean]
    change -(_ + Complex.I * _) = F (r, γ) - (_ + _)
    linear_combination a + Complex.I * b + Complex.re_add_im (F (r, γ))

end HistoryInverseExists

open HistoryInverseExists in
/-- u.hist.inverseexists, P2:L2082–2087, from the law of L1876–1878, the rates of L2044,
the rows of L2079 and the stationarity of L2089–2094, all taken as statements. -/
theorem HistoryInverseExists.proof_of (hNorm : HistoryNormalisation.Stmt)
    (hRates : HistoryBirthRates.Stmt) (hRows : HistoryRateRows.Stmt)
    (hBalance : HistoryGeneratorBalance.Stmt) : HistoryInverseExists.Stmt := by
  intro n hn α hα C P c₀ cPath sStar hC hc₀ hcPath
  obtain ⟨B, c, b₁, -, hc, hb₁, rates⟩ :=
    hRates n hn α hα C P c₀ cPath sStar hC hc₀ hcPath
  obtain ⟨b₂, -, rows⟩ := hRows n hn α hα C P c₀ cPath sStar hC hc₀ hcPath
  refine ⟨max b₁ b₂, hb₁.trans (le_max_left _ _), ?_⟩
  intro R hR _ X Y J _ _ _ _ _ _ d hd hP hS hI E hE
  have h₁ : b₁ ≤ d.b := (le_max_left _ _).trans hd
  have h₂ : b₂ ≤ d.b := (le_max_right _ _).trans hd
  obtain ⟨hfin, -, hwm, -, hw0, hlaw⟩ :=
    hNorm n hn C P c₀ cPath hC hc₀ hcPath R hR X Y J d hP hS E hE
  have rate_le : ∀ r γ g, d.rate E r γ g ≤ 1 := by
    intro r γ g
    by_cases had : d.admits E r γ g
    · have h := ((rates R hR X Y J d h₁ hP hS hI E hE r had.1.1).1 γ g).2
      refine h.trans (Real.exp_le_one_iff.mpr ?_)
      have hb : 0 ≤ d.b := zero_le_one.trans hP.positive.2.1
      have hk : (0 : ℝ) ≤ g.1.count := Nat.cast_nonneg _
      have := mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hc.le) hb) hk
      linarith
    · rw [rate_of_not had]
      exact zero_le_one
  have S : Setting d E := ⟨hwm, rate_le, fun j => (hP.normalized j).1⟩
  have := S.finite
  have : IsFiniteMeasure (d.weights E).reference := hfin
  have at_point : ∀ r ∈ d.chart, AtPoint d E r := by
    intro r hr
    obtain ⟨-, -, hprob, hae⟩ := hlaw r hr
    refine ⟨hr, hprob, hae, fun g hg => ?_, fun γ g had => ?_, fun f hf hfb => ?_⟩
    · have h := sites_nonempty (rules := d.rules) (budget := d.budget) hg hP.locality
        (fun j => (hP.moving j).1)
      exact Nat.one_le_cast.mpr (Finset.card_pos.mpr h)
    · have hsize : ∀ h : d.Word, size h = coverWeight d Finset.univ 0 h := by
        intro h
        simp [size, coverWeight]
      have h := rows R hR X Y J d h₂ hP hS hI E hE r hr γ g had 0 le_rfl
        (by positivity) (coverWeight d Finset.univ 0)
        (Or.inl ⟨Finset.univ, Finset.univ_nonempty, rfl⟩)
      simp only [← hsize] at h
      exact h
    · obtain ⟨M, hM⟩ := hfb
      let F : d.Collection → ℂ := fun x => (f x : ℂ)
      have hFm : Measurable F := Complex.measurable_ofReal.comp hf
      have hFb : boundedTest F := ⟨|M|, abs_nonneg _, fun x => by
        rw [show ‖F x‖ = |f x| from Complex.norm_real _]
        exact (hM x).trans (le_abs_self _)⟩
      obtain ⟨-, hbal⟩ := hBalance n hn C P c₀ cPath hC hc₀ hcPath R hR X Y J d hP hS E hE
        r hr
      obtain ⟨-, hint, hzero, -⟩ := hbal F F hFm hFm hFb hFb
      have hae' : ∀ᵐ γ ∂d.π E r, d.generator E r F γ = (gen d E r f γ : ℂ) := by
        refine hae.mono fun γ hγ => ?_
        rw [generator_split S (G := F) (u := f) (v := fun _ => 0) hγ hf measurable_const
          (M := M) (N := 0) hM (by simp) (fun x _ => by simp [F])]
        have h0 : gen d E r (fun _ => 0) γ = 0 := by simp [gen]
        rw [h0, Complex.ofReal_zero, mul_zero, add_zero]
      have hint' : Integrable (fun γ => (gen d E r f γ : ℂ)) (d.π E r) := hint.congr hae'
      refine ⟨by simpa using hint'.re, ?_⟩
      rw [integral_congr_ae hae', integral_complex_ofReal] at hzero
      exact_mod_cast hzero
  have hw : ∀ r ∈ d.chart, (∀ γ, 0 ≤ d.weight E r γ) ∧ 0 ≤ d.Z E r := fun r hr =>
    ⟨hw0 r hr, zero_le_one.trans (hlaw r hr).2.1⟩
  refine ⟨fun r hr F hF hFb => ?_, fun F hF hFb => exists_joint S at_point hw hF hFb⟩
  have hF' : Measurable (fun z : State X Y n × d.Collection => F z.2) := hF.comp measurable_snd
  obtain ⟨K, hK0, hK⟩ := hFb
  obtain ⟨G, -, hG⟩ := exists_joint S at_point hw hF' ⟨K, hK0, fun z => hK z.2⟩
  exact ⟨_, hG r hr, fun G' hG' => unique S (at_point r hr) hG' (hG r hr)⟩

end SigmaModel
