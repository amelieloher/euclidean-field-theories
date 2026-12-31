module

public import SigmaModel.Proofs.Hist.Balance.Insertion

/-!
# `HistoryGeneratorBalance` (u.hist.balance, P2:L2089–2094, L2104–2107)

The rates commute in either order of two additions. Balance with the test one gives
the integrability of the rates against the law; the signed balance then gives
stationarity and identifies the bilinear form with the deletion form.
-/

public section

-- One variable block serves the whole file; several lemmas do not use every instance.
set_option linter.unusedSectionVars false

open MeasureTheory SigmaModel.Compact SigmaModel.Hist
open scoped ENNReal ComplexConjugate

namespace SigmaModel.HistBalance

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
  {d : StepData X Y (Site R R) J n} {E : Set d.Word} {r : State X Y n}

/-! ### Two additions -/

private theorem swap_additions {γ : d.Collection} {g h : d.Word} (hg : d.rate E r γ g ≠ 0)
    (hh : d.rate E r (Collection.insert γ g) h ≠ 0) :
    d.rate E r γ h ≠ 0 ∧ d.rate E r (Collection.insert γ h) g ≠ 0 ∧
      Collection.insert (Collection.insert γ g) h =
        Collection.insert (Collection.insert γ h) g := by
  have cg := rate_ne_zero_iff.1 hg
  obtain ⟨j, hj⟩ := exists_leastFail cg.2.1
  obtain ⟨k, hk⟩ := exists_leastFail (rate_ne_zero_iff.1 hh).2.1
  have hγj := slot_empty_of_rate_ne_zero hj hg
  have hinsg := insert_of_leastFail (γ := γ) hj
  rw [hinsg] at hh ⊢
  have hγk' := slot_empty_of_rate_ne_zero hk hh
  have hkj : k ≠ j := by
    intro e
    rw [e, Function.update_self] at hγk'
    exact nomatch hγk'
  have hγk : γ k = Sum.inl () := by rwa [Function.update_of_ne hkj] at hγk'
  obtain ⟨_, hhh, hhE, hha, hhc⟩ := rate_ne_zero_iff.1 hh
  rw [forall_memberList_update hγj] at hhc
  have hfirst : d.rate E r γ h ≠ 0 := rate_ne_zero_iff.2 ⟨cg.1, hhh, hhE, hha, hhc.2⟩
  rw [insert_of_leastFail (γ := γ) hk]
  refine ⟨hfirst, rate_ne_zero_iff.2
    ⟨(active_insert_iff hγk hhh hk).2 hfirst, cg.2.1, cg.2.2.1, cg.2.2.2.1, ?_⟩, ?_⟩
  · rw [forall_memberList_update hγk]
    exact ⟨(show Disjoint h.1.1 g.1.1 from hhc.1).symm, cg.2.2.2.2⟩
  · rw [insert_of_leastFail hk, insert_of_leastFail hj, Function.update_comm hkj.symm]

theorem rate_cocycle (γ : d.Collection) (g h : d.Word) :
    d.rate E r γ g * d.rate E r (Collection.insert γ g) h =
      d.rate E r γ h * d.rate E r (Collection.insert γ h) g := by
  by_cases hA : d.rate E r γ g ≠ 0 ∧ d.rate E r (Collection.insert γ g) h ≠ 0
  · obtain ⟨hh, hg, heq⟩ := swap_additions hA.1 hA.2
    rw [rate_eq_of_ne_zero hA.1, rate_eq_of_ne_zero hA.2, rate_eq_of_ne_zero hh,
      rate_eq_of_ne_zero hg, heq]
    rw [mul_mul_mul_comm, ← Real.exp_add,
      mul_mul_mul_comm (d.localWeight h r), ← Real.exp_add, mul_comm (d.localWeight h r)]
    congr 2
    ring
  · have hB : ¬(d.rate E r γ h ≠ 0 ∧ d.rate E r (Collection.insert γ h) g ≠ 0) := by
      intro hB
      obtain ⟨hg, hh, _⟩ := swap_additions hB.1 hB.2
      exact hA ⟨hg, hh⟩
    have zero : ∀ {x y : ℝ}, ¬(x ≠ 0 ∧ y ≠ 0) → x * y = 0 := fun hn =>
      by_contra fun hne => hn (mul_ne_zero_iff.1 hne)
    rw [zero hA, zero hB]

/-! ### Signed balance -/

theorem isFiniteMeasure_pi : IsFiniteMeasure (d.π E r) := by
  rw [pi_eq]
  refine isFiniteMeasure_withDensity_ofReal ?_
  by_cases h : Integrable (fun γ => d.weight E r γ) (collectionReference d.cap)
  · exact (h.div_const _).hasFiniteIntegral
  · have hZ : d.Z E r = 0 := integral_undef h
    simp only [hZ, div_zero]
    exact (integrable_zero _ _ _).hasFiniteIntegral

theorem ae_active (hd : Regular d) (hE : MeasurableSet E) :
    ∀ᵐ γ ∂d.π E r, d.active E r γ := by
  rw [pi_eq, ae_withDensity_iff ((measurable_weight hd hE r).div_const _).ennreal_ofReal]
  refine ae_of_all _ fun γ h => weight_ne_zero_active fun h0 => h ?_
  simp [h0]

private theorem norm_slotEval {M : Type*} [NormedAddCommGroup M]
    {f : d.Collection × d.Word → M} {K : ℝ} (hK : 0 ≤ K) (hf : ∀ p, ‖f p‖ ≤ K) (j : J)
    (γ : d.Collection) : ‖slotEval f j γ‖ ≤ K := by
  unfold slotEval
  rcases γ j with u | g
  · simpa using hK
  · exact hf _

private theorem integrable_slots [IsFiniteMeasure (d.π E r)] {M : Type*}
    [NormedAddCommGroup M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    {f : d.Collection × d.Word → M} (hf : Measurable f) {K : ℝ} (hK : 0 ≤ K)
    (hb : ∀ p, ‖f p‖ ≤ K) (j : J) : Integrable (slotEval f j) (d.π E r) :=
  Integrable.of_bound (measurable_slotEval hf j).aestronglyMeasurable K
    (ae_of_all _ fun γ => norm_slotEval hK hb j γ)

/-- Balance with the test one: the rates are integrable against the law. -/
theorem integrable_rate (hd : Regular d) (hE : MeasurableSet E) :
    Integrable (fun p : d.Collection × d.Word => d.rate E r p.1 p.2)
      ((d.π E r).prod (historyReference (rules := d.rules) (budget := d.budget) d.cap)) := by
  have := isFiniteMeasure_historyReference hd
  have := isFiniteMeasure_pi (d := d) (E := E) (r := r)
  have hm := measurable_rate hd hE r
  refine ⟨hm.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal
      (ae_of_all _ fun p : d.Collection × d.Word => rate_nonneg E r p.1 p.2)).2 ?_⟩
  have hb := lintegral_balance hd hE r (F := fun _ => 1) measurable_const
  simp only [mul_one] at hb
  rw [lintegral_prod _ hm.ennreal_ofReal.aemeasurable, ← hb]
  have hle : ∀ γ : d.Collection,
      ∑ j : J, slotEval (fun _ : d.Collection × d.Word => (1 : ℝ≥0∞)) j γ ≤
        ∑ _j : J, 1 := by
    intro γ
    refine Finset.sum_le_sum fun j _ => ?_
    unfold slotEval
    rcases γ j with u | g
    · exact zero_le
    · exact le_rfl
  refine lt_of_le_of_lt (lintegral_mono hle) ?_
  rw [lintegral_const]
  exact ENNReal.mul_lt_top (by simp) (measure_lt_top _ _)

private theorem signed_of_nonneg (hd : Regular d) (hE : MeasurableSet E)
    {f : d.Collection × d.Word → ℝ} (hf : Measurable f) {K : ℝ}
    (h0 : ∀ p, 0 ≤ f p) (hb : ∀ p, f p ≤ K) :
    ∫ γ, ∑ j, slotEval f j γ ∂d.π E r =
      ∫ p, d.rate E r p.1 p.2 * f p
        ∂(d.π E r).prod (historyReference (rules := d.rules) (budget := d.budget) d.cap) := by
  have := isFiniteMeasure_historyReference hd
  have := isFiniteMeasure_pi (d := d) (E := E) (r := r)
  have hm := measurable_rate hd hE r
  have hn : ∀ p, ‖f p‖ ≤ K := fun p => by
    rw [Real.norm_of_nonneg (h0 p)]
    exact hb p
  have hs : ∀ j γ, 0 ≤ slotEval f j γ := by
    intro j γ
    unfold slotEval
    rcases γ j with u | g
    · exact le_rfl
    · exact h0 _
  have hi : Integrable (fun p : d.Collection × d.Word => d.rate E r p.1 p.2 * f p)
      ((d.π E r).prod (historyReference (rules := d.rules) (budget := d.budget) d.cap)) :=
    (integrable_rate hd hE).mul_bdd hf.aestronglyMeasurable (ae_of_all _ hn)
  have h₁ : 0 ≤ᵐ[d.π E r] fun γ => ∑ j, slotEval f j γ :=
    ae_of_all _ fun γ => Finset.sum_nonneg fun j _ => hs j γ
  have h₂ : 0 ≤ᵐ[(d.π E r).prod (historyReference (rules := d.rules) (budget := d.budget) d.cap)]
      fun p => d.rate E r p.1 p.2 * f p :=
    ae_of_all _ fun p => mul_nonneg (rate_nonneg E r p.1 p.2) (h0 p)
  have hrf : AEMeasurable
      (fun p : d.Collection × d.Word => ENNReal.ofReal (d.rate E r p.1 p.2 * f p))
      ((d.π E r).prod (historyReference (rules := d.rules) (budget := d.budget) d.cap)) :=
    (hm.mul hf).ennreal_ofReal.aemeasurable
  rw [integral_eq_lintegral_of_nonneg_ae h₁
      (Finset.measurable_sum _ fun j _ => measurable_slotEval hf j).aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae h₂ hi.aestronglyMeasurable, lintegral_prod _ hrf]
  congr 1
  have e : ∀ γ : d.Collection, ENNReal.ofReal (∑ j, slotEval f j γ) =
      ∑ j, slotEval (fun p => ENNReal.ofReal (f p)) j γ := by
    intro γ
    rw [ENNReal.ofReal_sum_of_nonneg fun j _ => hs j γ]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold slotEval
    rcases γ j with u | g
    · exact ENNReal.ofReal_zero
    · rfl
  simp only [e, ENNReal.ofReal_mul (rate_nonneg E r _ _)]
  exact lintegral_balance hd hE r hf.ennreal_ofReal

private theorem signed_real (hd : Regular d) (hE : MeasurableSet E)
    {f : d.Collection × d.Word → ℝ} (hf : Measurable f) {K : ℝ} (hK : 0 ≤ K)
    (hb : ∀ p, ‖f p‖ ≤ K) :
    ∫ γ, ∑ j, slotEval f j γ ∂d.π E r =
      ∫ p, d.rate E r p.1 p.2 * f p
        ∂(d.π E r).prod (historyReference (rules := d.rules) (budget := d.budget) d.cap) := by
  have := isFiniteMeasure_historyReference hd
  have := isFiniteMeasure_pi (d := d) (E := E) (r := r)
  have hlow : ∀ p, 0 ≤ f p + K := fun p => by
    have := (abs_le.1 (hb p)).1
    linarith
  have hup : ∀ p, f p + K ≤ 2 * K := fun p => by
    have := (abs_le.1 (hb p)).2
    linarith
  have h₁ := signed_of_nonneg (r := r) hd hE (hf.add_const K) hlow hup
  have h₂ := signed_of_nonneg (r := r) hd hE (measurable_const (a := K)) (fun _ => hK)
    (fun _ => le_rfl)
  have hKn : ∀ _p : d.Collection × d.Word, ‖K‖ ≤ K := fun _ => (Real.norm_of_nonneg hK).le
  have hfK : ∀ p, ‖f p + K‖ ≤ 2 * K := fun p => by
    rw [Real.norm_of_nonneg (hlow p)]
    exact hup p
  have e : ∀ γ : d.Collection, ∑ j, slotEval f j γ =
      (∑ j, slotEval (fun p => f p + K) j γ) - ∑ j, slotEval (fun _ => K) j γ := by
    intro γ
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold slotEval
    rcases γ j with u | g
    · exact (sub_zero 0).symm
    · exact (add_sub_cancel_right _ _).symm
  have i₁ : Integrable (fun γ => ∑ j, slotEval (fun p => f p + K) j γ) (d.π E r) :=
    integrable_finsetSum _ fun j _ => integrable_slots (hf.add_const K) (by positivity) hfK j
  have i₂ : Integrable (fun γ => ∑ j, slotEval (fun _ : d.Collection × d.Word => K) j γ)
      (d.π E r) :=
    integrable_finsetSum _ fun j _ => integrable_slots measurable_const hK hKn j
  have k₁ : Integrable (fun p : d.Collection × d.Word => d.rate E r p.1 p.2 * (f p + K))
      ((d.π E r).prod (historyReference (rules := d.rules) (budget := d.budget) d.cap)) :=
    (integrable_rate hd hE).mul_bdd (hf.add_const K).aestronglyMeasurable (ae_of_all _ hfK)
  have k₂ : Integrable (fun p : d.Collection × d.Word => d.rate E r p.1 p.2 * K)
      ((d.π E r).prod (historyReference (rules := d.rules) (budget := d.budget) d.cap)) :=
    (integrable_rate hd hE).mul_const K
  simp only [e]
  rw [integral_sub i₁ i₂, h₁, h₂, ← integral_sub k₁ k₂]
  congr 1
  funext p
  ring

private theorem signed_complex (hd : Regular d) (hE : MeasurableSet E)
    {f : d.Collection × d.Word → ℂ} (hf : Measurable f) {K : ℝ} (hK : 0 ≤ K)
    (hb : ∀ p, ‖f p‖ ≤ K) :
    ∫ γ, ∑ j, slotEval f j γ ∂d.π E r =
      ∫ p, (d.rate E r p.1 p.2 : ℂ) * f p
        ∂(d.π E r).prod (historyReference (rules := d.rules) (budget := d.budget) d.cap) := by
  have := isFiniteMeasure_historyReference hd
  have := isFiniteMeasure_pi (d := d) (E := E) (r := r)
  have i : Integrable (fun γ => ∑ j, slotEval f j γ) (d.π E r) :=
    integrable_finsetSum _ fun j _ => integrable_slots hf hK hb j
  have k : Integrable (fun p : d.Collection × d.Word => (d.rate E r p.1 p.2 : ℂ) * f p)
      ((d.π E r).prod (historyReference (rules := d.rules) (budget := d.budget) d.cap)) :=
    (integrable_rate hd hE).ofReal.mul_bdd hf.aestronglyMeasurable (ae_of_all _ hb)
  have part : ∀ L : ℂ →L[ℝ] ℝ, (∀ z, ‖L z‖ ≤ ‖z‖) →
      L (∫ γ, ∑ j, slotEval f j γ ∂d.π E r) =
        L (∫ p, (d.rate E r p.1 p.2 : ℂ) * f p
          ∂(d.π E r).prod (historyReference (rules := d.rules) (budget := d.budget) d.cap)) := by
    intro L hL
    rw [← L.integral_comp_comm i, ← L.integral_comp_comm k]
    have e₁ : ∀ γ : d.Collection,
        L (∑ j, slotEval f j γ) = ∑ j, slotEval (fun p => L (f p)) j γ := by
      intro γ
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold slotEval
      rcases γ j with u | g
      · exact map_zero L
      · rfl
    have e₂ : ∀ p : d.Collection × d.Word,
        L ((d.rate E r p.1 p.2 : ℂ) * f p) = d.rate E r p.1 p.2 * L (f p) := by
      intro p
      rw [← Complex.real_smul, map_smul, smul_eq_mul]
    simp only [e₁, e₂]
    exact signed_real hd hE (L.measurable.comp hf) hK fun p => (hL _).trans (hb p)
  refine Complex.ext ?_ ?_
  · exact part Complex.reCLM fun z => Complex.abs_re_le_norm z
  · exact part Complex.imCLM fun z => Complex.abs_im_le_norm z

/-! ### The generator -/

theorem insert_erase_of_valid {cap : ℕ} {γ : d.Collection} (hv : Collection.Valid cap γ)
    {j : J} {g : d.Word} (hj : γ j = Sum.inr g) :
    Collection.insert (Collection.erase γ j) g = γ := by
  have h := hv.1 j g hj
  rw [insert_of_leastFail (show LeastFail j g from h.2), Collection.erase,
    Function.update_idem, ← hj, Function.update_eq_self]

private theorem sum_members (γ : d.Collection) (a : J → ℂ) :
    ∑ j ∈ members γ, a j = ∑ j, if (γ j).isRight then a j else 0 :=
  Finset.sum_filter _ _

/-- A test of the added history, read on a member of a valid collection. -/
private theorem slots_eq_members {γ : d.Collection} (hv : Collection.Valid d.cap γ)
    (f : d.Collection × d.Word → ℂ) (a : J → ℂ)
    (h : ∀ (j : J) (g : d.Word), Collection.insert (Collection.erase γ j) g = γ →
      f (Collection.erase γ j, g) = a j) :
    ∑ j, slotEval f j γ = ∑ j ∈ members γ, a j := by
  rw [sum_members]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold slotEval
  rcases hj : γ j with u | g
  · rfl
  · exact h j g (insert_erase_of_valid hv hj)

private theorem measurable_sum_members (a : J → d.Collection → ℂ)
    (ha : ∀ j, Measurable (a j)) : Measurable fun γ : d.Collection => ∑ j ∈ members γ, a j γ := by
  simp only [sum_members]
  refine Finset.measurable_sum _ fun j _ => Measurable.ite ?_ (ha j) measurable_const
  have h : MeasurableSet {x : Unit ⊕ d.Word | x.isRight} := by
    refine measurableSet_sum_iff.2 ⟨?_, ?_⟩
    · have e : Sum.inl ⁻¹' {x : Unit ⊕ d.Word | x.isRight} = ∅ := by
        ext
        simp
      rw [e]
      exact .empty
    · have e : Sum.inr ⁻¹' {x : Unit ⊕ d.Word | x.isRight} = Set.univ := by
        ext
        simp
      rw [e]
      exact .univ
  exact h.preimage (measurable_pi_apply j)

/-- Stationarity and the deletion form of the generator. -/
theorem generator_balance (hd : Regular d) (hE : MeasurableSet E)
    {F G : d.Collection → ℂ} (hF : Measurable F) (hG : Measurable G) (bF : boundedTest F)
    (bG : boundedTest G) :
    Measurable (d.generator E r F) ∧ Integrable (d.generator E r F) (d.π E r) ∧
      (∫ γ, d.generator E r F γ ∂d.π E r) = 0 ∧
      (∫ γ, conj (G γ) * (-d.generator E r F γ) ∂d.π E r) =
        ∫ γ, ∑ j ∈ members γ,
          conj (G γ - G (Collection.erase γ j)) * (F γ - F (Collection.erase γ j))
        ∂d.π E r := by
  classical
  obtain ⟨K, hK, hFK⟩ := bF
  obtain ⟨L, hL, hGL⟩ := bG
  have := isFiniteMeasure_historyReference hd
  have := isFiniteMeasure_pi (d := d) (E := E) (r := r)
  set H := historyReference (rules := d.rules) (budget := d.budget) d.cap with hH
  set A : d.Collection → ℂ := fun γ => ∑ j ∈ members γ, (F (Collection.erase γ j) - F γ)
    with hA
  set Φ : d.Collection × d.Word → ℂ := fun p => F (Collection.insert p.1 p.2) - F p.1 with hΦ
  set B : d.Collection → ℂ := fun γ => ∫ g, (d.rate E r γ g : ℂ) * Φ (γ, g) ∂H with hB
  have hgen : d.generator E r F = fun γ => if d.active E r γ then A γ + B γ else 0 := by
    funext γ
    unfold StepData.generator
    refine ite_congr rfl (fun _ => ?_) fun _ => rfl
    refine congrArg (A γ + ·) (integral_congr_ae (ae_of_all _ fun g => ?_))
    unfold StepData.delta
    by_cases h : d.rate E r γ g = 0
    · simp [h]
    · exact congrArg ((d.rate E r γ g : ℂ) * ·) (ite_eq_left (rate_ne_zero_iff.1 h))
  have hΦm : Measurable Φ := (hF.comp measurable_insert).sub (hF.comp measurable_fst)
  have h2K : (0 : ℝ) ≤ 2 * K := by positivity
  have hΦb : ∀ p, ‖Φ p‖ ≤ 2 * K := fun p => by
    refine (norm_sub_le _ _).trans ?_
    linarith [hFK (Collection.insert p.1 p.2), hFK p.1]
  have hrc : Measurable fun p : d.Collection × d.Word => (d.rate E r p.1 p.2 : ℂ) :=
    Complex.measurable_ofReal.comp (measurable_rate hd hE r)
  have hAm : Measurable A := measurable_sum_members _ fun j =>
    (hF.comp (measurable_erase j)).sub hF
  have hBm : Measurable B :=
    (StronglyMeasurable.integral_prod_right' (ν := H)
      (hrc.mul hΦm).stronglyMeasurable).measurable
  have hm : Measurable (d.generator E r F) := by
    rw [hgen]
    exact Measurable.ite (measurableSet_active hd hE r) (hAm.add hBm) measurable_const
  have hact := ae_active (r := r) hd hE
  have hae : d.generator E r F =ᵐ[d.π E r] fun γ => A γ + B γ := by
    rw [hgen]
    exact hact.mono fun γ h => ite_eq_left h
  have hAb : ∀ γ, ‖A γ‖ ≤ ∑ _j : J, 2 * K := by
    intro γ
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun j _ => ?_).trans
      (Finset.sum_le_univ_sum_of_nonneg fun _ => h2K)
    refine (norm_sub_le _ _).trans ?_
    linarith [hFK (Collection.erase γ j), hFK γ]
  have hAi : Integrable A (d.π E r) :=
    Integrable.of_bound hAm.aestronglyMeasurable _ (ae_of_all _ hAb)
  have hΦi : Integrable (fun p : d.Collection × d.Word => (d.rate E r p.1 p.2 : ℂ) * Φ p)
      ((d.π E r).prod H) :=
    (integrable_rate hd hE).ofReal.mul_bdd hΦm.aestronglyMeasurable (ae_of_all _ hΦb)
  have hBi : Integrable B (d.π E r) := hΦi.integral_prod_left
  have hBint : ∫ γ, B γ ∂d.π E r = -∫ γ, A γ ∂d.π E r := by
    rw [hB, ← integral_prod _ hΦi, ← signed_complex hd hE hΦm h2K hΦb, ← integral_neg]
    refine integral_congr_ae (hact.mono fun γ h => ?_)
    refine (slots_eq_members h.2.1 Φ (fun j => F γ - F (Collection.erase γ j))
      fun j g e => ?_).trans ?_
    · simp only [hΦ, e]
    · simp only [hA, ← Finset.sum_neg_distrib, neg_sub]
  refine ⟨hm, (hAi.add hBi).congr hae.symm, ?_, ?_⟩
  · rw [integral_congr_ae hae, integral_add hAi hBi, hBint, add_neg_cancel]
  set Ψ : d.Collection × d.Word → ℂ := fun p => conj (G p.1) * Φ p with hΨ
  have hGc : Measurable fun γ => conj (G γ) := Complex.continuous_conj.measurable.comp hG
  have hGb : ∀ γ, ‖conj (G γ)‖ ≤ L := fun γ => by
    rw [RCLike.norm_conj]
    exact hGL γ
  have hΨm : Measurable Ψ := (hGc.comp measurable_fst).mul hΦm
  have hLK : 0 ≤ L * (2 * K) := mul_nonneg hL h2K
  have hΨb : ∀ p, ‖Ψ p‖ ≤ L * (2 * K) := fun p => by
    rw [hΨ, norm_mul]
    exact mul_le_mul (hGb _) (hΦb p) (norm_nonneg _) hL
  have hΨi : Integrable (fun p : d.Collection × d.Word => (d.rate E r p.1 p.2 : ℂ) * Ψ p)
      ((d.π E r).prod H) :=
    (integrable_rate hd hE).ofReal.mul_bdd hΨm.aestronglyMeasurable (ae_of_all _ hΨb)
  set C : d.Collection → ℂ := fun γ =>
    ∑ j ∈ members γ, conj (G (Collection.erase γ j)) * (F γ - F (Collection.erase γ j)) with hC
  have hCeq : (fun γ => ∑ j, slotEval Ψ j γ) =ᵐ[d.π E r] C := by
    refine hact.mono fun γ h => ?_
    refine slots_eq_members h.2.1 Ψ _ fun j g e => ?_
    simp only [hΨ, hΦ, e]
  have hCi : Integrable C (d.π E r) :=
    (integrable_finsetSum _ fun j _ => integrable_slots hΨm hLK hΨb j).congr hCeq
  have hAGi : Integrable (fun γ => conj (G γ) * A γ) (d.π E r) :=
    hAi.bdd_mul hGc.aestronglyMeasurable (ae_of_all _ hGb)
  have hBGi : Integrable (fun γ => conj (G γ) * B γ) (d.π E r) :=
    hBi.bdd_mul hGc.aestronglyMeasurable (ae_of_all _ hGb)
  have hBG : ∫ γ, conj (G γ) * B γ ∂d.π E r = ∫ γ, C γ ∂d.π E r := by
    rw [← integral_congr_ae hCeq, signed_complex hd hE hΨm hLK hΨb, integral_prod _ hΨi]
    refine integral_congr_ae (ae_of_all _ fun γ => ?_)
    simp only [hB]
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun g => ?_)
    simp only [hΨ]
    ring
  have hsum : ∀ γ : d.Collection,
      (∑ j ∈ members γ,
        conj (G γ - G (Collection.erase γ j)) * (F γ - F (Collection.erase γ j))) =
        -(conj (G γ) * A γ) - C γ := by
    intro γ
    simp only [hA, hC, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_sub]
    ring
  have hlhs : (fun γ => conj (G γ) * -d.generator E r F γ) =ᵐ[d.π E r]
      fun γ => -(conj (G γ) * A γ) - conj (G γ) * B γ := by
    refine hae.mono fun γ h => ?_
    simp only [h]
    ring
  have i₁ : Integrable (fun γ => -(conj (G γ) * A γ)) (d.π E r) := hAGi.neg
  simp only [hsum]
  rw [integral_congr_ae hlhs, integral_sub i₁ hBGi, integral_sub i₁ hCi, hBG]

end SigmaModel.HistBalance

namespace SigmaModel

open SigmaModel.HistBalance

theorem HistoryGeneratorBalance.proof : HistoryGeneratorBalance.Stmt := by
  intro n _ C P c₀ cPath _ _ _ R _ _ X Y J _ _ _ _ _ _ d hP hS E hE r _
  exact ⟨fun γ g h _ => rate_cocycle γ g h,
    fun F G hF hG bF bG => generator_balance (regular_of_rules hP hS) hE hF hG bF bG⟩

end SigmaModel
