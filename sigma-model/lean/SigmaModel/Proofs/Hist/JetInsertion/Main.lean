module

public import SigmaModel.Statements.Hist.Log
public import SigmaModel.Proofs.Hist.JetInsertion.Expand
public import SigmaModel.Proofs.Hist.JetInsertion.Palm
public import SigmaModel.Proofs.Hist.Normalisation.Proof
public import SigmaModel.Proofs.Hist.WordCount.Proof
public import SigmaModel.Proofs.Hist.InverseSupport.Main

/-!
# HistoryJetInsertion (u.hist.insertjets, P2:L2213–2241)

The normalized jets of the history partition integral are the integrals of the insertion test
against the history law. The jets of the normalizer are expanded collection by collection into
slot terms (`Setup.subsetJet_Z_eq_sum`); reinsertion of the words at their slots turns each
term into an integral over a collection and inserted words, and the sum over slot lists is the
weight times the insertion test.

The hypothesis `Incoming` of the statement is not used.
-/

public section

open MeasureTheory SigmaModel.Compact SigmaModel.Hist SigmaModel.LiftFlatScore Filter
open scoped Topology ENNReal

namespace SigmaModel.HistoryJetInsertion

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n m : ℕ} [NeZero R]
  {d : StepData X Y (Site R R) J n}

/-! ### The data at one point -/

/-- A globally smooth copy of the energy exists around every point of the chart, also near the
states reached by undoing a collection. -/
theorem exists_setup {C : ℝ} {P : ℕ} {c₀ cPath : ℝ} (hP : RuleProperties d C P c₀ cPath)
    (hS : RuleSmooth d C P)
    (hsm : ∀ g : d.Word, g.IsHistory d.cap → SmoothOn (d.localWeight g) Set.univ)
    (hbound : ∃ B : ℝ, 1 ≤ B ∧ ∀ g : d.Word,
      ∀ u ∈ Set.range (amb : State X Y n → Ambient X Y n), JetAt 9 (ext (locW d g)) u B)
    (hinv : ∀ K : Set (State X Y n), IsCompact K → K ⊆ d.chart →
      ∃ K' : Set (State X Y n), IsCompact K' ∧ K' ⊆ d.chart ∧
        ∀ r ∈ K, ∀ γ : d.Collection, Collection.Valid d.cap γ →
          (∀ g ∈ memberList γ, r ∈ d.closedSupport g) → Collection.undo γ r ∈ K')
    {r₀ : State X Y n} (hr₀ : r₀ ∈ d.chart) : ∃ S : Setup d, S.r₀ = r₀ := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hP.domains.1 r₀ hr₀
  set K : Set (State X Y n) := Metric.closedBall r₀ (ε / 2) with hK
  have hKc : IsCompact K := Metric.isClosed_closedBall.isCompact
  have hKsub : K ⊆ d.chart := (Metric.closedBall_subset_ball (half_lt_self hε)).trans hball
  have hKn : K ∈ 𝓝 r₀ := Metric.closedBall_mem_nhds _ (half_pos hε)
  obtain ⟨K', hK'c, hK'sub, hK'⟩ := hinv K hKc hKsub
  obtain ⟨δ, hδ, hthick⟩ := hK'c.exists_cthickening_subset_open hP.domains.1 hK'sub
  have hL : IsCompact (K ∪ Metric.cthickening δ K') :=
    hKc.union Metric.isClosed_cthickening.isCompact
  obtain ⟨H, hH, hHe⟩ := exists_smooth_energy hP hL (Set.union_subset hKsub hthick)
  have hundo : ∀ γ : d.Collection, Continuous fun s : State X Y n => Collection.undo γ s := by
    intro γ
    have hemb : Topology.IsEmbedding (amb : State X Y n → Ambient X Y n) := by
      refine (continuous_amb.isClosedEmbedding fun a b hab => ?_).isEmbedding
      rw [← stateOf_amb a, ← stateOf_amb b]
      congr 1
    obtain ⟨_, _, h⟩ := jetAt_lift_undo (d := d) hS
    have he : (amb ∘ fun s : State X Y n => Collection.undo γ s) =
        lift (fun s => Collection.undo γ s) ∘ amb := by
      funext s
      rw [Function.comp_apply, Function.comp_apply, lift_of_mem _ (amb_mem s), stateOf_amb]
    refine hemb.continuous_iff.mpr ?_
    rw [he]
    exact (h γ).1.continuousOn.comp_continuous continuous_amb amb_mem
  have hu : ∀ s ∈ K, ∀ γ : d.Collection, Collection.Valid d.cap γ →
      (∀ g ∈ memberList γ, s ∈ d.closedSupport g) →
      H (amb (Collection.undo γ s)) = d.energy (Collection.undo γ s) := fun s hs γ hγ hsupp =>
    hHe _ (Or.inr (Metric.self_subset_cthickening _ (hK' s hs γ hγ hsupp)))
  have hnear : ∀ γ : d.Collection, Collection.Valid d.cap γ →
      (∀ g ∈ memberList γ, r₀ ∈ d.closedSupport g) →
      ∀ᶠ r in 𝓝 r₀, H (amb (Collection.undo γ r)) = d.energy (Collection.undo γ r) := by
    intro γ hγ hsupp
    have h0 : Collection.undo γ r₀ ∈ Metric.thickening δ K' :=
      Metric.self_subset_thickening hδ _ (hK' r₀ (mem_of_mem_nhds hKn) γ hγ hsupp)
    refine Filter.mem_of_superset ((hundo γ).continuousAt.preimage_mem_nhds
      (Metric.isOpen_thickening.mem_nhds h0)) fun r hr => ?_
    exact hHe _ (Or.inr (Metric.thickening_subset_cthickening _ _ hr))
  exact ⟨⟨C, P, c₀, cPath, hP, hS, hsm, hbound, r₀, H, hH, K, hKn, hKsub,
    fun s hs => hHe s (Or.inl hs), hu, hnear⟩, rfl⟩

/-! ### The inserted words -/

variable (S : Setup d) (I : Fin m → X ⊕ Y) (v : Fin m → Amb n) (E : Set d.Word)
  {A : Finset (Fin m)} (Q : Finpartition (Finset.univ \ A))

/-- The integrand of the insertion term. -/
noncomputable def Setup.integrand (η : d.Collection) (x : Q.parts → d.Word) : ℝ := by
  classical
  exact if insertionAllowed d x E Set.univ S.r₀ I η then
    Real.exp (d.exponent S.r₀ (insertMany d x η) - d.exponent S.r₀ η) *
      (∑ Q' : Finpartition A, ∏ K ∈ Q'.parts,
        subsetJet (fun r' => d.exponent r' (insertMany d x η)) S.r₀ I v K) *
      ∏ j : Q.parts, subsetJet (d.localWeight (x j)) S.r₀ I v j.val
  else 0

theorem Setup.insertionTerm_eq (η : d.Collection) :
    insertionTerm d E Set.univ S.r₀ I v η Q =
      ∫ x, S.integrand I v E Q η x ∂Measure.pi (fun _ : Q.parts =>
        historyReference (rules := d.rules) (budget := d.budget) d.cap) := by
  unfold insertionTerm Setup.integrand
  rfl

/-- The summand of one injective slot list, as a function of a collection and words. -/
noncomputable def Setup.piece (s : Q.parts ↪ J) (p : d.Collection × (Q.parts → d.Word)) : ℝ :=
  (reinsertSet (d := d) s).indicator
    (fun p => S.term I v E A Q s (Function.extend s (Sum.inr ∘ p.2) p.1)) p

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
omit [Fintype J] [LinearOrder J] in
/-- The words of an extended collection are the inserted ones and the old ones. -/
theorem extend_eq_inr {ι : Type*} (s : ι ↪ J) (x : ι → d.Word) (η : d.Collection)
    (hfree : ∀ K, η (s K) = Sum.inl ()) (j : J) (g : d.Word) :
    Function.extend s (Sum.inr ∘ x) η j = Sum.inr g ↔
      (∃ K, s K = j ∧ x K = g) ∨ η j = Sum.inr g := by
  by_cases hj : ∃ K, s K = j
  · obtain ⟨K, rfl⟩ := hj
    rw [s.injective.extend_apply, Function.comp_apply, hfree K]
    constructor
    · intro h
      exact Or.inl ⟨K, rfl, Sum.inr.inj h⟩
    · rintro (⟨K', hK', rfl⟩ | h)
      · rw [s.injective hK']
      · exact absurd h Sum.inl_ne_inr
  · rw [Function.extend_apply' _ _ _ hj]
    exact ⟨Or.inr, fun h => h.resolve_left fun ⟨K, hK, _⟩ => hj ⟨K, hK⟩⟩

/-- Allowed words occupy distinct free slots and extend the collection to a valid one. -/
theorem Setup.exists_slots {η : d.Collection} (hη : Collection.Valid d.cap η)
    {x : Q.parts → d.Word} (hall : insertionAllowed d x E Set.univ S.r₀ I η) :
    ∃ s : Q.parts ↪ J, (∀ K, x K ∈ slotSet d (s K)) ∧ (∀ K, η (s K) = Sum.inl ()) ∧
      Collection.Valid d.cap (Function.extend s (Sum.inr ∘ x) η) := by
  have hne : ∀ K, (x K).1.failures.Nonempty := fun K => (hall.1 K).1.2.1.1
  set σ : Q.parts → J := fun K => (x K).1.failures.min' (hne K) with hσ
  have hmem : ∀ K, σ K ∈ (x K).1.failures := fun K => Finset.min'_mem _ _
  have hmin : ∀ K, ∀ k ∈ (x K).1.failures, σ K ≤ k := fun K k hk => Finset.min'_le _ _ hk
  have hsub : ∀ K, σ K ∈ (x K).1.1 := fun K => failures_subset (hall.1 K).1 (hmem K)
  have hinj : Function.Injective σ := by
    intro K L h
    by_contra hne'
    exact Finset.disjoint_left.mp (hall.2 K L hne') (hsub K) (h ▸ hsub L)
  have hfree : ∀ K, η (σ K) = Sum.inl () := by
    intro K
    rcases hj : η (σ K) with u | g
    · rfl
    · have hg := hη.1 _ g hj
      exact absurd (failures_subset hg.1 hg.2.1) (Finset.disjoint_left.mp
        ((hall.1 K).2.2.2.2.2 g (mem_memberList.mpr ⟨_, hj⟩)) (hsub K))
  refine ⟨⟨σ, hinj⟩, fun K => ⟨hmem K, hmin K⟩, hfree, ?_, ?_⟩
  · intro j g hj
    rcases (extend_eq_inr ⟨σ, hinj⟩ x η hfree j g).mp hj with ⟨K, rfl, rfl⟩ | h
    · exact ⟨(hall.1 K).1, hmem K, hmin K⟩
    · exact hη.1 j g h
  · intro j k g h hjk hj hk
    rcases (extend_eq_inr ⟨σ, hinj⟩ x η hfree j g).mp hj with ⟨K, rfl, rfl⟩ | h1
    · rcases (extend_eq_inr ⟨σ, hinj⟩ x η hfree k h).mp hk with ⟨L, rfl, rfl⟩ | h2
      · exact hall.2 K L fun e => hjk (by rw [e])
      · exact (hall.1 K).2.2.2.2.2 h (mem_memberList.mpr ⟨_, h2⟩)
    · rcases (extend_eq_inr ⟨σ, hinj⟩ x η hfree k h).mp hk with ⟨L, rfl, rfl⟩ | h2
      · exact Disjoint.symm ((hall.1 L).2.2.2.2.2 g (mem_memberList.mpr ⟨_, h1⟩))
      · exact hη.2 j k g h hjk h1 h2

/-- The exponent is read by the smooth energy when all closed supports contain the point. -/
theorem Setup.exponent_eq {γ : d.Collection} (hγ : Collection.Valid d.cap γ)
    (hsupp : ∀ g ∈ memberList γ, S.r₀ ∈ d.closedSupport g) :
    d.exponent S.r₀ γ = S.expo γ S.r₀ ∧
      ∀ K : Finset (Fin m), subsetJet (fun r => d.exponent r γ) S.r₀ I v K =
        subsetJet (S.expo γ) S.r₀ I v K := by
  constructor
  · unfold StepData.exponent Setup.expo
    rw [S.energyUndo _ S.r₀_mem γ hγ hsupp, S.energyK _ S.r₀_mem]
  · intro K
    refine subsetJet_congr ?_ I v K
    filter_upwards [S.energyNear γ hγ hsupp, S.nhdsK] with r h1 h2
    unfold StepData.exponent Setup.expo
    rw [h1, S.energyK r h2]

theorem Setup.integrand_eq {η : d.Collection} (hact : d.active E S.r₀ η)
    {x : Q.parts → d.Word} (hall : insertionAllowed d x E Set.univ S.r₀ I η) :
    S.integrand I v E Q η x = Real.exp (-S.expo η S.r₀) * S.bell I v (insertMany d x η) A *
      ∏ K : Q.parts, subsetJet (slotW d (Sum.inr (x K))) S.r₀ I v K.1 := by
  obtain ⟨_, hη, hm⟩ := hact
  obtain ⟨s, hs, hfree, hval⟩ := S.exists_slots I E Q hη hall
  have he := insertMany_eq_extend x η s hs
  have hsupp : ∀ g ∈ memberList η, S.r₀ ∈ d.closedSupport g := fun g hg =>
    mem_closedSupport_of_pos (hm g hg).2
  have hsupp' : ∀ g ∈ memberList (insertMany d x η), S.r₀ ∈ d.closedSupport g := by
    intro g hg
    rw [he] at hg
    obtain ⟨j, hj⟩ := mem_memberList.mp hg
    rcases (extend_eq_inr s x η hfree j g).mp hj with ⟨K, _, rfl⟩ | h
    · exact (hall.1 K).2.2.2.1
    · exact hsupp g (mem_memberList.mpr ⟨j, h⟩)
  rw [← he] at hval
  obtain ⟨h1, _⟩ := S.exponent_eq I v hη hsupp
  obtain ⟨h2, h3⟩ := S.exponent_eq I v hval hsupp'
  have h4 : ∀ K : Q.parts, subsetJet (d.localWeight (x K)) S.r₀ I v K.1 =
      subsetJet (slotW d (Sum.inr (x K))) S.r₀ I v K.1 := by
    intro K
    have : slotW d (Sum.inr (x K)) = d.localWeight (x K) := locW_of_isHistory _ (hall.1 K).1
    rw [this]
  unfold Setup.integrand Setup.bell
  rw [ite_eq_left hall, h1, h2]
  simp only [h3, h4]
  rw [sub_eq_add_neg, Real.exp_add]
  ring

/-- A nonzero piece comes from allowed words at an active collection. -/
theorem Setup.allowed_of_piece_ne_zero (hr₀ : S.r₀ ∈ d.chart) {η : d.Collection}
    (hη : Collection.Valid d.cap η) {x : Q.parts → d.Word}
    (hx : ∀ K, (x K).IsHistory d.cap) {s : Q.parts ↪ J}
    (h0 : S.piece I v E Q s (η, x) ≠ 0) :
    d.active E S.r₀ η ∧ insertionAllowed d x E Set.univ S.r₀ I η := by
  classical
  unfold Setup.piece at h0
  have hmemS := Set.mem_of_indicator_ne_zero h0
  rw [Set.indicator_of_mem hmemS] at h0
  obtain ⟨hs, hfree, hval⟩ := hmemS
  change ∀ K, η (s K) = Sum.inl () at hfree
  change Collection.Valid d.cap (Function.extend s (Sum.inr ∘ x) η) at hval
  change S.term I v E A Q s (Function.extend s (Sum.inr ∘ x) η) ≠ 0 at h0
  set η' := Function.extend s (Sum.inr ∘ x) η with hη'
  unfold Setup.term at h0
  have hcnd : η' ∈ cnd E := Set.mem_of_indicator_ne_zero h0
  rw [Set.indicator_of_mem hcnd] at h0
  have hnew : ∀ K, η' (s K) = Sum.inr (x K) := fun K => s.injective.extend_apply _ _ K
  have hold : ∀ j g, η j = Sum.inr g → j ∈ Finset.univ \ Finset.univ.map s ∧ η' j = Sum.inr g := by
    intro j g hj
    have hns : ¬∃ K, s K = j := by
      rintro ⟨K, rfl⟩
      rw [hfree K] at hj
      exact Sum.inl_ne_inr hj
    refine ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => ?_⟩,
      (extend_eq_inr s x η hfree j g).mpr (Or.inr hj)⟩
    obtain ⟨K, _, hK⟩ := Finset.mem_map.mp h
    exact hns ⟨K, hK⟩
  have hjet : ∀ K : Q.parts, subsetJet (d.localWeight (x K)) S.r₀ I v K.1 ≠ 0 := by
    intro K hK
    refine h0 (mul_eq_zero_of_right _ (mul_eq_zero_of_left
      (Finset.prod_eq_zero (Finset.mem_univ K) ?_) _))
    have : slotW d (η' (s K)) = d.localWeight (x K) := by
      rw [hnew]
      exact locW_of_isHistory _ (hx K)
    rw [this]
    exact hK
  have hpos : ∀ j g, η j = Sum.inr g → 0 < d.localWeight g S.r₀ := by
    intro j g hj
    refine lt_of_le_of_ne (localWeight_nonneg S.props g S.r₀) fun h => h0 ?_
    refine mul_eq_zero_of_right _ (mul_eq_zero_of_right _
      (Finset.prod_eq_zero (hold j g hj).1 ?_))
    rw [(hold j g hj).2]
    change locW d g S.r₀ = 0
    rw [locW_of_isHistory g (hη.1 j g hj).1]
    exact h.symm
  refine ⟨⟨hr₀, hη, fun g hg => ?_⟩, fun K => ?_, fun K L hKL => ?_⟩
  · obtain ⟨j, hj⟩ := mem_memberList.mp hg
    exact ⟨hcnd j g (hold j g hj).2, hpos j g hj⟩
  · refine ⟨hx K, hcnd _ _ (hnew K), Set.mem_univ _, ?_, ?_, fun g hg => ?_⟩
    · by_contra hout
      refine hjet K (subsetJet_eq_zero_of_eventually ?_ I v _)
      have hO : (d.closedSupport (x K))ᶜ ∈ 𝓝 S.r₀ :=
        isClosed_closure.isOpen_compl.mem_nhds hout
      refine (eventually_state hO).mono fun y ⟨hy, hyO⟩ => ?_
      rw [ext_of_mem _ hy]
      exact le_antisymm (not_lt.mp fun h => hyO (mem_closedSupport_of_pos h))
        (localWeight_nonneg S.props _ _)
    · intro o ho
      by_contra hns
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ho
      refine hjet K (subsetJet_eq_zero_of_indep ?_ (I i) (fun a b hab => ?_) S.r₀ I v
        (Finset.mem_image_of_mem I hi))
      · rw [← ambientChart_univ]
        exact S.smoothW _ (hx K)
      · refine localWeight_congr S.props (hx K) fun w hw => hab w fun e => hns ?_
        rw [e] at hw
        exact hw
    · obtain ⟨j, hj⟩ := mem_memberList.mp hg
      refine hval.2 (s K) j (x K) g (fun e => ?_) (hnew K) (hold j g hj).2
      rw [← e, hfree K] at hj
      exact Sum.inl_ne_inr hj
  · exact hval.2 (s K) (s L) (x K) (x L) (fun e => hKL (s.injective e)) (hnew K) (hnew L)

/-- The weight times the integrand is the sum of the pieces over all slot lists. -/
theorem Setup.weight_mul_integrand (hr₀ : S.r₀ ∈ d.chart) {η : d.Collection}
    (hη : Collection.Valid d.cap η) {x : Q.parts → d.Word}
    (hx : ∀ K, (x K).IsHistory d.cap) :
    d.weight E S.r₀ η * S.integrand I v E Q η x =
      ∑ s : Q.parts ↪ J, S.piece I v E Q s (η, x) := by
  classical
  by_cases hgood : d.active E S.r₀ η ∧ insertionAllowed d x E Set.univ S.r₀ I η
  swap
  · rw [Finset.sum_eq_zero fun s _ => by
      by_contra h
      exact hgood (S.allowed_of_piece_ne_zero I v E Q hr₀ hη hx h)]
    by_cases hact : d.active E S.r₀ η
    · have hall : ¬insertionAllowed d x E Set.univ S.r₀ I η := fun h => hgood ⟨hact, h⟩
      unfold Setup.integrand
      rw [ite_eq_right hall, mul_zero]
    · unfold StepData.weight
      rw [ite_eq_right hact, zero_mul]
  obtain ⟨hact, hall⟩ := hgood
  obtain ⟨s, hs, hfree, hval⟩ := S.exists_slots I E Q hη hall
  have he := insertMany_eq_extend x η s hs
  rw [Finset.sum_eq_single s]
  rotate_left
  · intro s' _ hne
    unfold Setup.piece
    refine Set.indicator_of_notMem (fun h => hne ?_) _
    refine DFunLike.ext _ _ fun K => ?_
    exact le_antisymm ((h.1 K).2 _ (hs K).1) ((hs K).2 _ (h.1 K).1)
  · exact fun h => absurd (Finset.mem_univ s) h
  have hp : S.piece I v E Q s (η, x) = S.term I v E A Q s (insertMany d x η) := by
    unfold Setup.piece
    have hmemS : (η, x) ∈ reinsertSet (d := d) s := ⟨hs, hfree, hval⟩
    rw [Set.indicator_of_mem hmemS, he]
  have hm := hact.2.2
  have hcnd : insertMany d x η ∈ cnd E := by
    intro j g hj
    rw [he] at hj
    rcases (extend_eq_inr s x η hfree j g).mp hj with ⟨K, _, rfl⟩ | h
    · exact (hall.1 K).2.1
    · exact (hm g (mem_memberList.mpr ⟨j, h⟩)).1
  have hcnd0 : η ∈ cnd E := fun j g hj => (hm g (mem_memberList.mpr ⟨j, hj⟩)).1
  have h1 : ∀ K : Q.parts, slotW d (insertMany d x η (s K)) = slotW d (Sum.inr (x K)) := by
    intro K
    rw [he, s.injective.extend_apply]
    rfl
  have h2 : ∏ j ∈ Finset.univ \ Finset.univ.map s, slotW d (insertMany d x η j) S.r₀ =
      ∏ j, slotW d (η j) S.r₀ := by
    rw [← Finset.prod_sdiff (Finset.subset_univ (Finset.univ.map s))
      (f := fun j => slotW d (η j) S.r₀)]
    have h3 : ∏ j ∈ Finset.univ.map s, slotW d (η j) S.r₀ = 1 := by
      refine Finset.prod_eq_one fun j hj => ?_
      obtain ⟨K, _, rfl⟩ := Finset.mem_map.mp hj
      rw [hfree K]
      rfl
    rw [h3, mul_one]
    refine Finset.prod_congr rfl fun j hj => ?_
    have hns : ¬∃ K, s K = j := fun ⟨K, hK⟩ =>
      (Finset.mem_sdiff.mp hj).2 (Finset.mem_map.mpr ⟨K, Finset.mem_univ _, hK⟩)
    rw [he, Function.extend_apply' _ _ _ hns]
  rw [hp, S.integrand_eq I v E Q hact hall, S.weight_eq E S.r₀_mem hη,
    Set.indicator_of_mem hcnd0]
  unfold Setup.term
  rw [Set.indicator_of_mem hcnd, h2]
  simp only [h1]
  unfold Setup.gfun
  rw [Real.exp_neg]
  have := (Real.exp_pos (S.expo η S.r₀)).ne'
  field_simp

/-! ### Measurability, bounds and the integral -/

theorem Setup.measurable_piece (hE : MeasurableSet E) (s : Q.parts ↪ J) :
    Measurable (S.piece I v E Q s) :=
  ((S.measurable_term I v hE A Q s).comp (measurable_extend_slots s)).indicator
    (measurableSet_reinsertSet s)

theorem Setup.bdd_piece (hv : ∀ i, ‖v i‖ ≤ 1) (hm : m ≤ 9) (s : Q.parts ↪ J) :
    Bdd (S.piece I v E Q s) := by
  obtain ⟨M, hM⟩ := S.bdd_term I v hv hm E A Q s
  refine ⟨M, fun p => ?_⟩
  unfold Setup.piece
  rw [← Real.norm_eq_abs]
  refine (norm_indicator_le_norm_self _ _).trans ?_
  rw [Real.norm_eq_abs]
  exact hM _

theorem Setup.weight_mul_insertionTerm (hr₀ : S.r₀ ∈ d.chart) (hE : MeasurableSet E)
    [IsFiniteMeasure (historyReference (rules := d.rules) (budget := d.budget) d.cap)]
    (hv : ∀ i, ‖v i‖ ≤ 1) (hm : m ≤ 9) {η : d.Collection} (hη : Collection.Valid d.cap η) :
    d.weight E S.r₀ η * insertionTerm d E Set.univ S.r₀ I v η Q =
      ∑ s : Q.parts ↪ J, ∫ x, S.piece I v E Q s (η, x) ∂Measure.pi (fun _ : Q.parts =>
        historyReference (rules := d.rules) (budget := d.budget) d.cap) := by
  set hist := historyReference (rules := d.rules) (budget := d.budget) d.cap with hhist
  have hae : ∀ᵐ x ∂Measure.pi (fun _ : Q.parts => hist), ∀ K, (x K).IsHistory d.cap := by
    refine eventually_all.mpr fun K => ?_
    have h : ∀ᵐ g ∂hist, g.IsHistory d.cap := by
      rw [hhist]
      exact ae_restrict_mem (measurableSet_isHistory d.cap)
    exact (Measure.quasiMeasurePreserving_eval (μ := fun _ : Q.parts => hist) K).ae h
  have hint : ∀ s : Q.parts ↪ J, Integrable (fun x => S.piece I v E Q s (η, x))
      (Measure.pi fun _ : Q.parts => hist) := by
    intro s
    obtain ⟨M, hM⟩ := S.bdd_piece I v E Q hv hm s
    exact Integrable.of_bound ((S.measurable_piece I v E Q hE s).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable M
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hM _)
  rw [S.insertionTerm_eq, ← integral_const_mul, ← integral_finsetSum _ fun s _ => hint s]
  exact integral_congr_ae (hae.mono fun x hx => S.weight_mul_integrand I v E Q hr₀ hη hx)

theorem Setup.bdd_insertionTerm
    [IsFiniteMeasure (historyReference (rules := d.rules) (budget := d.budget) d.cap)]
    (hv : ∀ i, ‖v i‖ ≤ 1) (hm : m ≤ 9) : ∃ M : ℝ, ∀ η : d.Collection,
      d.active E S.r₀ η → |insertionTerm d E Set.univ S.r₀ I v η Q| ≤ M := by
  set hist := historyReference (rules := d.rules) (budget := d.budget) d.cap with hhist
  obtain ⟨M1, h1⟩ := S.bdd_expo
  obtain ⟨M2, h2⟩ := S.bdd_bell I v hv hm A
  have h3 : ∀ K : Q.parts, Bdd fun x : Unit ⊕ d.Word => subsetJet (slotW d x) S.r₀ I v K.1 :=
    fun K => S.bdd_subsetJet_slotW I v hv hm S.r₀ K.1
  choose M3 h3 using h3
  set M : ℝ := Real.exp M1 * M2 * ∏ K : Q.parts, M3 K with hM
  have hM2 : 0 ≤ M2 := (abs_nonneg _).trans (h2 Hist.empty)
  have hM3 : ∀ K, 0 ≤ M3 K := fun K => (abs_nonneg _).trans (h3 K (Sum.inl ()))
  have hM0 : 0 ≤ M :=
    mul_nonneg (mul_nonneg (Real.exp_pos _).le hM2) (Finset.prod_nonneg fun K _ => hM3 K)
  refine ⟨M * (Measure.pi fun _ : Q.parts => hist).real Set.univ, fun η hact => ?_⟩
  rw [S.insertionTerm_eq, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le_const (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs]
  by_cases hall : insertionAllowed d x E Set.univ S.r₀ I η
  swap
  · unfold Setup.integrand
    rw [ite_eq_right hall, abs_zero]
    exact hM0
  rw [S.integrand_eq I v E Q hact hall, abs_mul, abs_mul, Real.abs_exp, Finset.abs_prod]
  refine mul_le_mul (mul_le_mul (Real.exp_le_exp.mpr ((neg_le_abs _).trans (h1 η))) (h2 _)
    (abs_nonneg _) (Real.exp_pos _).le)
    (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun K _ => h3 K _)
    (Finset.prod_nonneg fun _ _ => abs_nonneg _) (mul_nonneg (Real.exp_pos _).le hM2)

/-- The test is measurable and bounded, and its integral against the history law is the
normalized jet. -/
theorem Setup.main (hr₀ : S.r₀ ∈ d.chart) (hE : MeasurableSet E)
    [IsFiniteMeasure (collectionReference (rules := d.rules) (budget := d.budget) d.cap)]
    [IsFiniteMeasure (historyReference (rules := d.rules) (budget := d.budget) d.cap)]
    (hwm : Measurable fun γ => d.weight E S.r₀ γ) (hw0 : ∀ γ, 0 ≤ d.weight E S.r₀ γ)
    (hZ : 1 ≤ d.Z E S.r₀) [IsProbabilityMeasure (d.π E S.r₀)]
    (hv : ∀ i, ‖v i‖ ≤ 1) (hm : m ≤ 9) :
    Measurable (insertionTest d E Set.univ S.r₀ I v) ∧
      MemLp (insertionTest d E Set.univ S.r₀ I v) 2 (d.π E S.r₀) ∧
      d.normalizedJet E S.r₀ I v Finset.univ =
        ∫ γ, insertionTest d E Set.univ S.r₀ I v γ ∂d.π E S.r₀ := by
  classical
  set hist := historyReference (rules := d.rules) (budget := d.budget) d.cap with hhist
  set ref := collectionReference (rules := d.rules) (budget := d.budget) d.cap with href
  set test := insertionTest d E Set.univ S.r₀ I v with htest
  set N : d.Collection → ℝ := fun γ => ∑ A ∈ (Finset.univ : Finset (Fin m)).powerset,
    ∑ Q : Finpartition (Finset.univ \ A), ∑ s : Q.parts ↪ J,
      ∫ x, S.piece I v E Q s (γ, x) ∂Measure.pi (fun _ : Q.parts => hist) with hN
  have hvalid : ∀ᵐ γ ∂ref, Collection.Valid d.cap γ := by
    rw [href]
    unfold collectionReference
    exact ae_restrict_mem measurableSet_valid
  have hmul : ∀ γ : d.Collection, Collection.Valid d.cap γ →
      d.weight E S.r₀ γ * (∑ A ∈ (Finset.univ : Finset (Fin m)).powerset,
        ∑ Q : Finpartition (Finset.univ \ A),
          insertionTerm d E Set.univ S.r₀ I v γ Q) = N γ := by
    intro γ hγ
    simp only [N, Finset.mul_sum]
    exact Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun Q _ =>
      S.weight_mul_insertionTerm I v E Q hr₀ hE hv hm hγ
  have hactive : ∀ γ : d.Collection, d.active E S.r₀ γ → 0 < d.weight E S.r₀ γ := by
    intro γ h
    unfold StepData.weight
    rw [ite_eq_left h]
    refine mul_pos (Real.exp_pos _) (List.prod_pos fun a ha => ?_)
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp ha
    exact (h.2.2 g hg).2
  have hinactive : ∀ γ : d.Collection, ¬d.active E S.r₀ γ → d.weight E S.r₀ γ = 0 := by
    intro γ h
    unfold StepData.weight
    rw [ite_eq_right h]
  have htv : ∀ γ : d.Collection, d.active E S.r₀ γ → test γ =
      ∑ A ∈ (Finset.univ : Finset (Fin m)).powerset,
        ∑ Q : Finpartition (Finset.univ \ A), insertionTerm d E Set.univ S.r₀ I v γ Q := by
    intro γ h
    simp only [test, insertionTest]
    exact ite_eq_left h
  have ht0 : ∀ γ : d.Collection, ¬d.active E S.r₀ γ → test γ = 0 := by
    intro γ h
    simp only [test, insertionTest]
    exact ite_eq_right h
  have hquot : test = fun γ => N γ / d.weight E S.r₀ γ := by
    funext γ
    by_cases h : d.active E S.r₀ γ
    · rw [← hmul γ h.2.1, htv γ h, mul_div_cancel_left₀ _ (hactive γ h).ne']
    · rw [ht0 γ h, hinactive γ h, div_zero]
  have hwt : ∀ γ : d.Collection, Collection.Valid d.cap γ →
      d.weight E S.r₀ γ * test γ = N γ := by
    intro γ hγ
    by_cases h : d.active E S.r₀ γ
    · rw [htv γ h]
      exact hmul γ hγ
    · rw [← hmul γ hγ, hinactive γ h, zero_mul, zero_mul]
  have hmeas : Measurable test := by
    rw [hquot]
    refine Measurable.div ?_ hwm
    refine Finset.measurable_sum _ fun A _ => Finset.measurable_sum _ fun Q _ =>
      Finset.measurable_sum _ fun s _ => ?_
    exact ((S.measurable_piece I v E Q hE s).stronglyMeasurable.integral_prod_right'
      (ν := Measure.pi fun _ : Q.parts => hist)).measurable
  have hbdd : ∃ M : ℝ, ∀ γ, |test γ| ≤ M := by
    have h : ∀ (A : Finset (Fin m)) (Q : Finpartition (Finset.univ \ A)), ∃ M : ℝ,
        ∀ η : d.Collection, d.active E S.r₀ η →
          |insertionTerm d E Set.univ S.r₀ I v η Q| ≤ M :=
      fun A Q => S.bdd_insertionTerm I v E Q hv hm
    choose M hM using h
    refine ⟨∑ A ∈ (Finset.univ : Finset (Fin m)).powerset,
      ∑ Q : Finpartition (Finset.univ \ A), |M A Q|, fun γ => ?_⟩
    by_cases h : d.active E S.r₀ γ
    · rw [htv γ h]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun A _ =>
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun Q _ =>
          (hM A Q γ h).trans (le_abs_self _)))
    · rw [ht0 γ h, abs_zero]
      exact Finset.sum_nonneg fun A _ => Finset.sum_nonneg fun Q _ => abs_nonneg _
  refine ⟨hmeas, ?_, ?_⟩
  · obtain ⟨M, hM⟩ := hbdd
    exact MemLp.of_bound hmeas.aestronglyMeasurable M
      (Eventually.of_forall fun γ => by rw [Real.norm_eq_abs]; exact hM γ)
  have hZ0 : 0 < d.Z E S.r₀ := zero_lt_one.trans_le hZ
  have hlaw : d.π E S.r₀ =
      ref.withDensity fun γ => ENNReal.ofReal (d.weight E S.r₀ γ / d.Z E S.r₀) := rfl
  have hint : ∀ (A : Finset (Fin m)) (Q : Finpartition (Finset.univ \ A)) (s : Q.parts ↪ J),
      Integrable (fun γ => ∫ x, S.piece I v E Q s (γ, x)
        ∂Measure.pi (fun _ : Q.parts => hist)) ref := by
    intro A Q s
    obtain ⟨M, hM⟩ := S.bdd_piece I v E Q hv hm s
    have h : Integrable (S.piece I v E Q s) (ref.prod (Measure.pi fun _ : Q.parts => hist)) :=
      Integrable.of_bound (S.measurable_piece I v E Q hE s).aestronglyMeasurable M
        (Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hM p)
    exact h.integral_prod_left
  have hsum : ∫ γ, N γ ∂ref = subsetJet (d.Z E) S.r₀ I v Finset.univ := by
    rw [S.subsetJet_Z_eq_sum hE I v hv hm]
    simp only [N]
    rw [integral_finsetSum _ fun A _ => integrable_finsetSum _ fun Q _ =>
      integrable_finsetSum _ fun s _ => hint A Q s]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [integral_finsetSum _ fun Q _ => integrable_finsetSum _ fun s _ => hint A Q s]
    refine Finset.sum_congr rfl fun Q _ => ?_
    rw [integral_finsetSum _ fun s _ => hint A Q s]
    refine Finset.sum_congr rfl fun s _ => ?_
    obtain ⟨M, hM⟩ := S.bdd_term I v hv hm E A Q s
    have h := integral_reinsert (d := d) s (S.term I v E A Q s)
      (S.measurable_term I v hE A Q s) M hM
    rw [← S.term_eq_indicator] at h
    exact h.symm
  rw [hlaw, integral_withDensity_eq_integral_toReal_smul (hwm.div_const _).ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  unfold StepData.normalizedJet
  rw [← hsum, ← integral_div]
  refine integral_congr_ae (hvalid.mono fun γ hγ => ?_)
  change N γ / d.Z E S.r₀ = (ENNReal.ofReal (d.weight E S.r₀ γ / d.Z E S.r₀)).toReal • test γ
  rw [ENNReal.toReal_ofReal (div_nonneg (hw0 γ) hZ0.le), smul_eq_mul, ← hwt γ hγ]
  ring

end SigmaModel.HistoryJetInsertion

namespace SigmaModel

open HistoryJetInsertion

theorem HistoryJetInsertion.proof : HistoryJetInsertion.Stmt := by
  intro n hn α _ C P c₀ cPath sStar hC hc₀ hcP
  obtain ⟨B, Q, b₀, hB, hb₀, hcount⟩ :=
    HistoryWordCount.proof n hn C P c₀ cPath hC hc₀ hcP
  refine ⟨b₀, hb₀, ?_⟩
  intro R hR _ X Y J _ _ _ _ _ _ d hdb hP hS _ E hE r₀ hr₀ m I v hI hv
  have hm : m ≤ 9 := by
    obtain ⟨_, h | ⟨h, _⟩⟩ := hI <;> omega
  have hW := (hcount R hR X Y J d hdb hP hS).2
  have hsm : ∀ g : d.Word, g.IsHistory d.cap → SmoothOn (d.localWeight g) Set.univ :=
    fun g hg => (hW g hg).2.2.1
  have hM : 0 ≤ logarithmic B Q d.b :=
    mul_nonneg hB.le (pow_nonneg (add_nonneg zero_le_one (Real.log_nonneg hP.positive.2.1)) _)
  have hbound := jetAt_ext_locW hsm hM fun g hg => (hW g hg).2.2.2
  have hinv := (HistoryInverseSupport.proof n hn C P c₀ cPath hC hc₀ hcP R hR X Y J d
    hP hS).2.1
  obtain ⟨S, rfl⟩ := exists_setup hP hS hsm hbound hinv hr₀
  have hN := HistoryNormalisation.proof n hn C P c₀ cPath hC hc₀ hcP R hR X Y J d hP hS E hE
  have : IsFiniteMeasure (collectionReference (rules := d.rules) (budget := d.budget) d.cap) :=
    hN.1
  have := isFiniteMeasure_historyReference hP
  have hr := hN.2.2.2.2.2 S.r₀ hr₀
  have := hr.2.2.1
  have hwm : Measurable fun γ => d.weight E S.r₀ γ :=
    hN.2.2.1.comp (measurable_const.prodMk measurable_id)
  exact S.main I v E hr₀ hE hwm (hN.2.2.2.2.1 S.r₀ hr₀) hr.2.1 hv hm

end SigmaModel
