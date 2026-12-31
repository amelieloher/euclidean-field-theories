module

public import SigmaModel.Proofs.Spin.Grouped.Derivative
public import SigmaModel.Proofs.Spin.Grouped.Weak
public import SigmaModel.Proofs.Spin.Grouped.Lp

/-!
# Multiplying a weak divergence
L5222–L5225. Multipliers whose input derivatives vanish along the current field
can be moved through the weak divergence, including products of the other factors.
-/

public section

open MeasureTheory
open scoped RealInnerProductSpace ENNReal NNReal

namespace SigmaModel

theorem SpinCOne.mul {G : Type} [Fintype G] {n : ℕ}
    {F H : (G → Amb n) → ℝ} (hF : SpinCOne F) (hH : SpinCOne H) :
    SpinCOne (fun q => F q * H q) := by
  obtain ⟨S, hS, hFs, hqS⟩ := hF
  obtain ⟨T, hT, hHt, hqT⟩ := hH
  exact ⟨S ∩ T, hS.inter hT, (hFs.mono Set.inter_subset_left).mul
    (hHt.mono Set.inter_subset_right), fun q => ⟨hqS q, hqT q⟩⟩

/-- Multiplying a weak divergence by a smooth function constant along the field. -/
theorem SpinWeakDivergence.mul_of_deriv_eq_zero {G : Type} [Fintype G] {n : ℕ}
    {μ : Measure (Config G n)} {U : Config G n → G → Amb n} {f : Config G n → ℝ}
    (h : SpinWeakDivergence μ U f) {H : (G → Amb n) → ℝ} (hH : SpinCOne H)
    (hzero : ∀ q : Config G n, fderiv ℝ H (Bg.ambientConfig q) (U q) = 0) :
    SpinWeakDivergence μ (fun q => H (Bg.ambientConfig q) • U q)
      (fun q => H (Bg.ambientConfig q) * f q) := by
  obtain ⟨S, hS, hHs, hqS⟩ := hH
  have hH : SpinCOne H := ⟨S, hS, hHs, hqS⟩
  have hcont : Continuous (fun q : Config G n => H (Bg.ambientConfig q)) :=
    hHs.continuousOn.comp_continuous LocFreeMoment.continuous_ambientConfig hqS
  refine ⟨hcont.stronglyMeasurable.smul h.1, ?_, ?_, ?_⟩
  · obtain ⟨_, ht, _⟩ := h.2.2.2 H hH
    simpa only [mul_comm] using ht
  · intro q y
    simp [real_inner_smul_right, h.2.2.1 q y]
  · intro F hF
    obtain ⟨hd, ht, he⟩ := h.2.2.2 (fun q => H q * F q) (hH.mul hF)
    have hder (q : Config G n) :
        fderiv ℝ (fun v => H v * F v) (Bg.ambientConfig q) (U q) =
          fderiv ℝ F (Bg.ambientConfig q) (H (Bg.ambientConfig q) • U q) := by
      have hH' := (SpinGrouped.cOne_diff hH q).hasFDerivAt
      have hF' := (SpinGrouped.cOne_diff hF q).hasFDerivAt
      change fderiv ℝ (H * F) (Bg.ambientConfig q) (U q) = _
      rw [(hH'.mul hF').fderiv]
      simp [hzero q, mul_comm]
    have heq : (fun q : Config G n => f q * (H (Bg.ambientConfig q) *
        F (Bg.ambientConfig q))) =
        fun q => (H (Bg.ambientConfig q) * f q) * F (Bg.ambientConfig q) := by
      funext q
      ring
    simp only [hder] at hd he
    rw [heq] at ht he
    exact ⟨hd, ht, he⟩

/-- A test read through a set of labels has zero derivative along any field
vanishing on those labels. -/
theorem derivative_restrict_eq_zero {G S E : Type} [Fintype G] [Fintype S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    (ι : S → G) {F : (S → Amb n) → E} (hF : SpinCOne F)
    (q : Config G n) (u : G → Amb n) (hu : ∀ x, u (ι x) = 0) :
    fderiv ℝ (fun v : G → Amb n => F (fun x => v (ι x)))
      (Bg.ambientConfig q) u = 0 := by
  let R : (G → Amb n) →L[ℝ] (S → Amb n) :=
    ContinuousLinearMap.pi fun x => ContinuousLinearMap.proj (ι x)
  have hR : R u = 0 := by
    ext x i
    simp [R, hu]
  have hdiff : DifferentiableAt ℝ F (R (Bg.ambientConfig q)) :=
    SpinGrouped.cOne_diff hF (fun x => q (ι x))
  change fderiv ℝ (F ∘ R) (Bg.ambientConfig q) u = 0
  rw [fderiv_comp (Bg.ambientConfig q) hdiff R.differentiableAt, R.fderiv,
    ContinuousLinearMap.comp_apply, hR, map_zero]

/-- One product replacement, L5222: the multiplier on the input is unchanged
along the first field, whereas the first output is fixed during differentiation. -/
theorem SpinWeakDivergence.product_defect {G : Type} [Fintype G] {n : ℕ}
    {μ : Measure (Config G n)} {U V : Config G n → G → Amb n}
    {F H : (G → Amb n) → ℝ} {a b : ℝ} {err err' : Config G n → ℝ}
    (hH : SpinCOne H)
    (hzero : ∀ q : Config G n, fderiv ℝ H (Bg.ambientConfig q) (U q) = 0)
    (h₁ : SpinWeakDivergence μ U (fun q => F (Bg.ambientConfig q)-a-err q))
    (h₂ : SpinWeakDivergence μ V (fun q => H (Bg.ambientConfig q)-b-err' q)) :
    SpinWeakDivergence μ (fun q => H (Bg.ambientConfig q) • U q + a • V q)
      (fun q => F (Bg.ambientConfig q)*H (Bg.ambientConfig q) - a*b -
        (H (Bg.ambientConfig q)*err q + a*err' q)) := by
  convert (h₁.mul_of_deriv_eq_zero hH hzero).add (h₂.smul a) using 1
  funext q
  ring

/-- A finite product of C¹ tests remains C¹ near the spin product. -/
theorem SpinCOne.prod {G I : Type} [Fintype G] {n : ℕ}
    (s : Finset I) (F : I → (G → Amb n) → ℝ)
    (h : ∀ i ∈ s, SpinCOne (F i)) : SpinCOne (fun q => ∏ i ∈ s, F i q) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (show SpinCOne (fun _ : G → Amb n => (1:ℝ)) from
      ⟨Set.univ,isOpen_univ,contDiff_const.contDiffOn,fun _ => Set.mem_univ _⟩)
  | insert i s hi ih =>
    simpa only [Finset.prod_insert hi] using
      (h i (Finset.mem_insert_self _ _)).mul
        (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- For factors bounded by one, the derivative of their product costs at most
the sum of the individual site bounds. -/
theorem product_siteDeriv_le {G I : Type} [Fintype G] [DecidableEq G] {n : ℕ}
    (s : Finset I) (F : I → (G → Amb n) → ℝ)
    (hc : ∀ i ∈ s, SpinCOne (F i))
    (hF : ∀ i ∈ s, ∀ q : Config G n, |F i (Bg.ambientConfig q)| ≤ 1)
    (q : Config G n) (y : G) :
    (spinSiteDeriv (fun q => ∏ i ∈ s, F i q) q y).toReal ≤
      ∑ i ∈ s, (spinSiteDeriv (F i) q y).toReal := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [spinSiteDeriv]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    have hc' := SpinCOne.prod s F (fun j hj => hc j (Finset.mem_insert_of_mem hj))
    have hs : |∏ j ∈ s, F j (Bg.ambientConfig q)| ≤ 1 := by
      rw [Finset.abs_prod]
      exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _)
        (fun j hj => hF j (Finset.mem_insert_of_mem hj) q)
    apply SpinGrouped.siteDeriv_le _ _ _ _ (by positivity)
    intro v hv ht
    have h1 := (SpinGrouped.cOne_diff (hc i (Finset.mem_insert_self _ _)) q).hasFDerivAt
    have h2 := (SpinGrouped.cOne_diff hc' q).hasFDerivAt
    simp only [Finset.prod_insert hi]
    change ‖fderiv ℝ (F i * (fun q => ∏ j ∈ s, F j q)) (Bg.ambientConfig q)
      (Pi.single y v)‖ ≤ _
    rw [(h1.mul h2).fderiv, add_apply]
    simp only [smul_apply, smul_eq_mul]
    rw [Real.norm_eq_abs]
    refine (abs_add_le _ _).trans ?_
    simp only [abs_mul]
    have hder1 := SpinGrouped.site_value_le (F i) q y v hv ht
    have hder2 := SpinGrouped.site_value_le (fun q => ∏ j ∈ s, F j q) q y v hv ht
    have hder2' := hder2.trans (ih (fun j hj => hc j (Finset.mem_insert_of_mem hj))
      (fun j hj => hF j (Finset.mem_insert_of_mem hj)))
    rw [Real.norm_eq_abs] at hder1 hder2'
    calc
      _ ≤ 1 * (∑ j ∈ s, (spinSiteDeriv (F j) q y).toReal) +
          1 * (spinSiteDeriv (F i) q y).toReal := by
        exact add_le_add
          (mul_le_mul (hF i (Finset.mem_insert_self _ _) q) hder2' (abs_nonneg _) zero_le_one)
          (mul_le_mul hs hder1 (abs_nonneg _) zero_le_one)
      _ = _ := by ring

/-- A product is constant along a direction whenever each factor is. -/
theorem product_derivative_eq_zero {G I : Type} [Fintype G] {n : ℕ}
    (s : Finset I) (F : I → (G → Amb n) → ℝ) (hF : ∀ i ∈ s, SpinCOne (F i))
    (q : Config G n) (u : G → Amb n)
    (hu : ∀ i ∈ s, fderiv ℝ (F i) (Bg.ambientConfig q) u = 0) :
    fderiv ℝ (fun q => ∏ i ∈ s, F i q) (Bg.ambientConfig q) u = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have h₁ := (SpinGrouped.cOne_diff (hF i (Finset.mem_insert_self _ _)) q).hasFDerivAt
    have h₂ := (SpinGrouped.cOne_diff
      (SpinCOne.prod s F (fun j hj => hF j (Finset.mem_insert_of_mem hj))) q).hasFDerivAt
    simp only [Finset.prod_insert hi]
    change fderiv ℝ (F i * (fun q => ∏ j ∈ s, F j q)) (Bg.ambientConfig q) u = 0
    rw [(h₁.mul h₂).fderiv, add_apply]
    simp only [smul_apply, smul_eq_mul]
    rw [hu i (Finset.mem_insert_self _ _), ih (fun j hj => hF j (Finset.mem_insert_of_mem hj))
      (fun j hj => hu j (Finset.mem_insert_of_mem hj)), mul_zero, mul_zero, add_zero]

namespace MobRadialReduction

private theorem lp_mul_bounded {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} {p : ℝ≥0} {f g : Ω → ℝ} {E : ℝ}
    (hf : StronglyMeasurable f) (hb : ∀ q, |f q| ≤ 1) (hg : SpinLpLe μ p g E) :
    SpinLpLe μ p (fun q => f q*g q) E := by
  apply SpinGrouped.lp_mono (hf.mul hg.1) (SpinGrouped.lp_norm hg)
  intro q
  change ‖f q*g q‖ ≤ ‖g q‖
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (hb q)

/-- L5222–L5225 for an arbitrary finite product. The bound by one on each
factor is sufficient after a fixed rescaling of the initial tensor tests. -/
theorem product_weak_defect {G V I : Type} [Fintype G] [MeasurableSpace V] {n : ℕ}
    {μ : Measure (Config G n × V)} {π : V → Measure (Config G n)} {p : ℝ≥0}
    (hp : 1 ≤ p) (s : Finset I) (F : I → (G → Amb n) → ℝ) (Q : I → V → ℝ)
    (U : I → Config G n × V → G → Amb n) (err : I → Config G n × V → ℝ)
    (a : I → G → ℝ) (e : I → ℝ)
    (hc : ∀ i ∈ s, SpinCOne (F i))
    (hQ : ∀ i ∈ s, StronglyMeasurable (Q i))
    (hU : ∀ i ∈ s, StronglyMeasurable (U i))
    (hf : ∀ i ∈ s, ∀ q : Config G n, |F i (Bg.ambientConfig q)| ≤ 1)
    (hq : ∀ i ∈ s, ∀ v, |Q i v| ≤ 1)
    (hw : ∀ i ∈ s, ∀ v, SpinWeakDivergence (π v) (fun q => U i (q,v))
      (fun q => F i (Bg.ambientConfig q)-Q i v-err i (q,v)))
    (ha : ∀ i ∈ s, ∀ q y, ‖U i q y‖ ≤ a i y)
    (he : ∀ i ∈ s, 0 ≤ e i ∧ SpinLpLe μ p (err i) (e i))
    (hzero : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ q : Config G n, ∀ v,
      fderiv ℝ (F j) (Bg.ambientConfig q) (U i (q,v)) = 0) :
    ∃ (U' : Config G n × V → G → Amb n) (err' : Config G n × V → ℝ),
      StronglyMeasurable U' ∧ SpinLpLe μ p err' (∑ i ∈ s, e i) ∧
      (∀ v, SpinWeakDivergence (π v) (fun q => U' (q,v))
        (fun q => (∏ i ∈ s, F i (Bg.ambientConfig q)) - (∏ i ∈ s, Q i v) - err' (q,v))) ∧
      ∀ q y, ‖U' q y‖ ≤ ∑ i ∈ s, a i y := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0,0,stronglyMeasurable_const,?_,?_,?_⟩
    · exact ⟨stronglyMeasurable_const, by simp⟩
    · intro v
      simpa using (SpinWeakDivergence.sum (G := G) (n := n) (μ := π v)
        (U := fun _ : Unit => 0) (f := fun _ : Unit => 0) ∅ (by simp))
    · simp
  | insert i s hi ih =>
    have hs j (hj : j ∈ s) : j ∈ insert i s := Finset.mem_insert_of_mem hj
    have hi' : i ∈ insert i s := Finset.mem_insert_self _ _
    obtain ⟨U₀,err₀,hU₀,he₀,hw₀,ha₀⟩ := ih
      (fun j hj => hc j (hs j hj)) (fun j hj => hQ j (hs j hj))
      (fun j hj => hU j (hs j hj)) (fun j hj => hf j (hs j hj))
      (fun j hj => hq j (hs j hj)) (fun j hj => hw j (hs j hj))
      (fun j hj => ha j (hs j hj)) (fun j hj => he j (hs j hj))
      (fun j hj k hk hne => hzero j (hs j hj) k (hs k hk) hne)
    let H := fun q => ∏ j ∈ s, F j q
    let H₀ := fun q : Config G n × V => H (Bg.ambientConfig q.1)
    let a₀ := fun q : Config G n × V => Q i q.2
    have hH : SpinCOne H := SpinCOne.prod s F (fun j hj => hc j (hs j hj))
    have hHm : StronglyMeasurable H₀ :=
      (SpinPredictionBounds.continuous_config hH).stronglyMeasurable.comp_measurable
        measurable_fst
    have hHm' (q : Config G n × V) : |H₀ q| ≤ 1 := by
      dsimp [H₀,H]
      rw [Finset.abs_prod]
      exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun j hj => hf j (hs j hj) q.1)
    have ha₀m : StronglyMeasurable a₀ := (hQ i hi').comp_measurable measurable_snd
    have hzero' (q : Config G n) (v : V) :
        fderiv ℝ H (Bg.ambientConfig q) (U i (q,v)) = 0 :=
      product_derivative_eq_zero s F (fun j hj => hc j (hs j hj)) q _ (fun j hj =>
        hzero i hi' j (hs j hj) (by rintro rfl; contradiction) q v)
    refine ⟨fun q => H₀ q • U i q + a₀ q • U₀ q,
      fun q => H₀ q*err i q+a₀ q*err₀ q,
      (hHm.smul (hU i hi')).add (ha₀m.smul hU₀), ?_, ?_, ?_⟩
    · rw [Finset.sum_insert hi]
      exact SpinPredictionBounds.lp_sub_triangle hp (he i hi').1
        (Finset.sum_nonneg fun j hj => (he j (hs j hj)).1)
        (lp_mul_bounded hHm hHm' (he i hi').2)
        (lp_mul_bounded ha₀m (fun q => hq i hi' q.2) he₀)
    · intro v
      simp only [Finset.prod_insert hi]
      exact (hw i hi' v).product_defect hH (fun q => hzero' q v) (hw₀ v)
    · intro q y
      rw [Finset.sum_insert hi]
      refine (norm_add_le _ _).trans ?_
      simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs] at *
      exact add_le_add
        ((mul_le_of_le_one_left (norm_nonneg _) (hHm' q)).trans (ha i hi' q y))
        ((mul_le_of_le_one_left (norm_nonneg _) (hq i hi' q.2)).trans (ha₀ q y))

end MobRadialReduction

end SigmaModel
