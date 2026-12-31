module

public import SigmaModel.Proofs.Hist.JetInsertion.Local
public import SigmaModel.Proofs.Hist.JetInsertion.Measurable
public import SigmaModel.Proofs.Bg.Gauss.Param.ParamSmooth
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# HistoryJetInsertion: the smooth form of the collection weight

Near the point of differentiation the weight of a collection is the exclusion indicator times a
smooth function, whose jets are bounded uniformly in the collection (P2:L2213–2231).
-/

public section

open MeasureTheory SigmaModel.Compact SigmaModel.Hist SigmaModel.LiftFlatScore Filter
open scoped Topology

namespace SigmaModel.HistoryJetInsertion

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n m : ℕ} [NeZero R]

/-- The data kept fixed while one jet is computed: the point, a globally smooth copy of the
energy and the bounds on the local weights. -/
structure Setup (d : StepData X Y (Site R R) J n) where
  C : ℝ
  P : ℕ
  c₀ : ℝ
  cPath : ℝ
  props : RuleProperties d C P c₀ cPath
  smooth : RuleSmooth d C P
  smoothW : ∀ g : d.Word, g.IsHistory d.cap → SmoothOn (d.localWeight g) Set.univ
  boundW : ∃ B : ℝ, 1 ≤ B ∧ ∀ g : d.Word,
    ∀ u ∈ Set.range (amb : State X Y n → Ambient X Y n), JetAt 9 (ext (locW d g)) u B
  r₀ : State X Y n
  H : Ambient X Y n → ℝ
  smoothH : ContDiff ℝ (⊤ : ℕ∞) H
  K : Set (State X Y n)
  nhdsK : K ∈ 𝓝 r₀
  chartK : K ⊆ d.chart
  energyK : ∀ s ∈ K, H (amb s) = d.energy s
  energyUndo : ∀ s ∈ K, ∀ γ : d.Collection, Collection.Valid d.cap γ →
    (∀ g ∈ memberList γ, s ∈ d.closedSupport g) →
    H (amb (Collection.undo γ s)) = d.energy (Collection.undo γ s)
  energyNear : ∀ γ : d.Collection, Collection.Valid d.cap γ →
    (∀ g ∈ memberList γ, r₀ ∈ d.closedSupport g) →
    ∀ᶠ r in 𝓝 r₀, H (amb (Collection.undo γ r)) = d.energy (Collection.undo γ r)

variable {d : StepData X Y (Site R R) J n} (S : Setup d)

/-- Collections with no excluded word. -/
@[expose] def cnd (E : Set d.Word) : Set d.Collection :=
  {γ | ∀ j g, γ j = Sum.inr g → g ∉ E}

/-- The exponent read with the smooth energy. -/
@[expose] def Setup.expo (γ : d.Collection) (s : State X Y n) : ℝ :=
  -d.b * (S.H (amb (Collection.undo γ s)) - S.H (amb s))

/-- The smooth form of the weight. -/
@[expose] noncomputable def Setup.gfun (γ : d.Collection) (s : State X Y n) : ℝ :=
  Real.exp (S.expo γ s) * ∏ j, slotW d (γ j) s

theorem Setup.r₀_mem : S.r₀ ∈ S.K := mem_of_mem_nhds S.nhdsK

/-! ### The weight identity -/

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem prod_memberList (γ : d.Collection) (F : d.Word → ℝ) :
    ((memberList γ).map F).prod = ∏ j, Sum.elim (fun _ => 1) F (γ j) := by
  have key : ∀ l : List J, ((l.filterMap fun j => (γ j).getRight?).map F).prod =
      (l.map fun j => Sum.elim (fun _ => 1) F (γ j)).prod := by
    intro l
    induction l with
    | nil => rfl
    | cons j l ih =>
      rcases hj : γ j with u | g
      · simpa [List.filterMap_cons, hj] using ih
      · simp [hj, ih]
  rw [memberList_eq_filterMap, key, ← Finset.prod_map_toList]
  exact ((Finset.sort_perm_toList _ _).map _).prod_eq

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem isHistory_of_mem {γ : d.Collection} (hγ : Collection.Valid d.cap γ) {g : d.Word}
    (hg : g ∈ memberList γ) : g.IsHistory d.cap := by
  obtain ⟨j, hj⟩ := mem_memberList.mp hg
  exact (hγ.1 j g hj).1

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem prod_slotW {γ : d.Collection} (hγ : Collection.Valid d.cap γ) (s : State X Y n) :
    ∏ j, slotW d (γ j) s = ((memberList γ).map fun g => d.localWeight g s).prod := by
  rw [prod_memberList]
  refine Finset.prod_congr rfl fun j _ => ?_
  rcases hj : γ j with u | g
  · rfl
  · change locW d g s = d.localWeight g s
    rw [locW_of_isHistory g (hγ.1 j g hj).1]

omit [DecidableEq X] [DecidableEq Y] [Fintype J] [NeZero R] in
theorem mem_closedSupport_of_pos {g : d.Word} {s : State X Y n} (h : 0 < d.localWeight g s) :
    s ∈ d.closedSupport g := subset_closure h

theorem Setup.weight_eq (E : Set d.Word) {s : State X Y n} (hs : s ∈ S.K) {γ : d.Collection}
    (hγ : Collection.Valid d.cap γ) :
    d.weight E s γ = (cnd E).indicator (fun γ => S.gfun γ s) γ := by
  classical
  have hE : γ ∈ cnd E ↔ ∀ g ∈ memberList γ, g ∉ E := by
    constructor
    · intro h g hg
      obtain ⟨j, hj⟩ := mem_memberList.mp hg
      exact h j g hj
    · exact fun h j g hj => h g (mem_memberList.mpr ⟨j, hj⟩)
  unfold StepData.weight
  split_ifs with ha
  · obtain ⟨_, _, hm⟩ := ha
    have hsupp : ∀ g ∈ memberList γ, s ∈ d.closedSupport g := fun g hg =>
      mem_closedSupport_of_pos (hm g hg).2
    rw [Set.indicator_of_mem (hE.mpr fun g hg => (hm g hg).1), Setup.gfun, Setup.expo,
      prod_slotW hγ, S.energyUndo s hs γ hγ hsupp, S.energyK s hs]
    rfl
  · by_cases hc : γ ∈ cnd E
    · rw [Set.indicator_of_mem hc, Setup.gfun, prod_slotW hγ]
      have : ∃ g ∈ memberList γ, d.localWeight g s = 0 := by
        by_contra hcon
        refine ha ⟨S.chartK hs, hγ, fun g hg => ⟨hE.mp hc g hg, ?_⟩⟩
        exact lt_of_le_of_ne (localWeight_nonneg S.props g s)
          fun h => hcon ⟨g, hg, h.symm⟩
      obtain ⟨g, hg, h0⟩ := this
      rw [List.prod_eq_zero (List.mem_map.mpr ⟨g, hg, h0⟩), mul_zero]
    · rw [Set.indicator_of_notMem hc]

/-! ### Smoothness and bounds -/

theorem Setup.ext_expo (γ : d.Collection) {y : Ambient X Y n} (hy : y ∈ nonzero X Y n) :
    ext (S.expo γ) y =
      -d.b * (S.H (lift (fun s => Collection.undo γ s) y) - S.H (lift id y)) := by
  rw [ext_of_mem _ hy, lift_of_mem _ hy, lift_of_mem _ hy]
  rfl

theorem Setup.contDiffOn_ext_expo (γ : d.Collection) :
    ContDiffOn ℝ (⊤ : ℕ∞) (ext (S.expo γ)) (nonzero X Y n) := by
  obtain ⟨_, _, h⟩ := jetAt_lift_undo S.smooth
  have h1 := S.smoothH.comp_contDiffOn (h γ).1
  have h2 := S.smoothH.comp_contDiffOn (contDiffOn_lift_id (X := X) (Y := Y) (n := n))
  exact ((h1.sub h2).const_smul (-d.b)).congr fun y hy => S.ext_expo γ hy

/-- The jets of the exponent at unit configurations are bounded uniformly in the collection. -/
theorem Setup.jetAt_ext_expo : ∃ B : ℝ, 0 ≤ B ∧ ∀ γ : d.Collection,
    ∀ u ∈ Set.range (amb : State X Y n → Ambient X Y n), JetAt 9 (ext (S.expo γ)) u B := by
  obtain ⟨BH, hBH, hH⟩ := JetAt.compact (r := 9) (f := S.H) isCompact_range_amb
    fun u _ => S.smoothH.contDiffAt.of_le (by norm_cast)
  obtain ⟨A, hA, hundo⟩ := jetAt_lift_undo S.smooth
  obtain ⟨A₀, hA₀, hid⟩ := jetAt_lift_id_range (X := X) (Y := Y) (n := n)
  refine ⟨‖-d.b‖ * ((Nat.factorial 9 : ℝ) * BH * (max 1 A) ^ 9 +
    (Nat.factorial 9 : ℝ) * BH * (max 1 A₀) ^ 9), by positivity, fun γ u hu => ?_⟩
  have hu' : u ∈ nonzero X Y n := by
    obtain ⟨s, rfl⟩ := hu
    exact amb_mem s
  have hmem : ∀ T : State X Y n → State X Y n,
      lift T u ∈ Set.range (amb : State X Y n → Ambient X Y n) := by
    intro T
    rw [lift_of_mem _ hu']
    exact ⟨_, rfl⟩
  have h1 := ((hundo γ).2 u hu).comp (hH _ (hmem _))
  have h2 := (hid u hu).comp (hH _ (hmem _))
  refine ((h1.sub h2).smul (-d.b)).congr ?_
  exact eventuallyEq_of_mem (isOpen_nonzero.mem_nhds hu') fun y hy => S.ext_expo γ hy

include S in
theorem Setup.contDiffOn_ext_slotW (x : Unit ⊕ d.Word) :
    ContDiffOn ℝ (⊤ : ℕ∞) (ext (slotW d x)) (nonzero X Y n) := by
  rcases x with u | g
  · refine (contDiffOn_const (c := (1 : ℝ))).congr fun y hy => ?_
    rw [ext_of_mem _ hy]
    rfl
  · exact contDiffOn_ext_locW S.smoothW g

include S in
theorem Setup.jetAt_ext_slotW : ∃ B : ℝ, 1 ≤ B ∧ ∀ x : Unit ⊕ d.Word,
    ∀ u ∈ Set.range (amb : State X Y n → Ambient X Y n), JetAt 9 (ext (slotW d x)) u B := by
  obtain ⟨B, hB, h⟩ := S.boundW
  refine ⟨B, hB, fun x u hu => ?_⟩
  have hu' : u ∈ nonzero X Y n := by
    obtain ⟨s, rfl⟩ := hu
    exact amb_mem s
  rcases x with v | g
  · have h1 : JetAt 9 (fun _ : Ambient X Y n => (1 : ℝ)) u B := by
      refine ⟨contDiffAt_const, fun k _ => ?_⟩
      rcases k with _ | k
      · simpa using hB
      · rw [iteratedFDeriv_succ_const]
        simpa using zero_le_one.trans hB
    refine h1.congr (eventuallyEq_of_mem (isOpen_nonzero.mem_nhds hu') fun y hy => ?_)
    rw [ext_of_mem _ hy]
    rfl
  · exact h g u hu

theorem Setup.ext_gfun (γ : d.Collection) {y : Ambient X Y n} (hy : y ∈ nonzero X Y n) :
    ext (S.gfun γ) y = Real.exp (ext (S.expo γ) y) * ∏ j, ext (slotW d (γ j)) y := by
  simp only [ext_of_mem _ hy]
  rfl

theorem Setup.contDiffOn_ext_gfun (γ : d.Collection) :
    ContDiffOn ℝ (⊤ : ℕ∞) (ext (S.gfun γ)) (nonzero X Y n) :=
  (((S.contDiffOn_ext_expo γ).exp).mul
    (contDiffOn_prod fun j _ => S.contDiffOn_ext_slotW (γ j))).congr
    fun _ hy => S.ext_gfun γ hy

theorem Setup.jetAt_ext_gfun : ∃ B : ℝ, 0 ≤ B ∧ ∀ γ : d.Collection,
    ∀ u ∈ Set.range (amb : State X Y n → Ambient X Y n), JetAt 9 (ext (S.gfun γ)) u B := by
  obtain ⟨A, hA, hexpo⟩ := S.jetAt_ext_expo
  obtain ⟨B, hB, hslot⟩ := S.jetAt_ext_slotW
  set Be : ℝ := (Nat.factorial 9 : ℝ) * Real.exp A * (max 1 A) ^ 9 with hBe
  set Bp : ℝ := (max 1 (Fintype.card J : ℝ)) ^ 9 * ∏ _j : J, B with hBp
  have hBp0 : 0 ≤ Bp := mul_nonneg (by positivity)
    (Finset.prod_nonneg fun _ _ => zero_le_one.trans hB)
  refine ⟨2 ^ 9 * Be * Bp, mul_nonneg (by positivity) hBp0, fun γ u hu => ?_⟩
  have hu' : u ∈ nonzero X Y n := by
    obtain ⟨s, rfl⟩ := hu
    exact amb_mem s
  have he := Tools.jetAt_exp (hexpo γ u hu)
  have hval : ext (S.expo γ) u ≤ A := by
    have h := (hexpo γ u hu).norm_le 0 (Nat.zero_le _)
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
    exact (le_abs_self _).trans h
  have he' : JetAt 9 (fun y => Real.exp (ext (S.expo γ) y)) u Be :=
    he.mono (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hval) (by positivity)) (by positivity))
  have hp := Tools.jetAt_finset_prod (R := ℝ) (Finset.univ : Finset J)
    (f := fun j => ext (slotW d (γ j))) (A := fun _ => B) fun j _ => hslot (γ j) u hu
  rw [Finset.card_univ] at hp
  exact (he'.mul hp).congr
    (eventuallyEq_of_mem (isOpen_nonzero.mem_nhds hu') fun y hy => S.ext_gfun γ hy)

/-- Uniform jets of the smooth weight near the point of differentiation, at configurations
whose states stay in the chosen neighbourhood. -/
theorem Setup.exists_ball : ∃ (ρ B : ℝ), 0 < ρ ∧ 0 ≤ B ∧
    (∀ y ∈ Metric.ball (amb S.r₀) ρ, ∃ hy : y ∈ nonzero X Y n, stateOf y hy ∈ S.K) ∧
    ∀ γ : d.Collection, ∀ y ∈ Metric.ball (amb S.r₀) ρ, ∀ k ≤ 9,
      ‖iteratedFDeriv ℝ k (ext (S.gfun γ)) y‖ ≤ B := by
  obtain ⟨O, hOK, hO, hr⟩ := mem_nhds_iff.mp S.nhdsK
  have hemb : Topology.IsEmbedding (amb : State X Y n → Ambient X Y n) := by
    refine (continuous_amb.isClosedEmbedding fun a b hab => ?_).isEmbedding
    rw [← stateOf_amb a, ← stateOf_amb b]
    congr 1
  obtain ⟨W, hW, hWe⟩ := hemb.isInducing.isOpen_iff.mp hO
  have hopen : IsOpen (nonzero X Y n ∩ lift id ⁻¹' W) :=
    contDiffOn_lift_id.continuousOn.isOpen_inter_preimage isOpen_nonzero hW
  have hmem : amb S.r₀ ∈ nonzero X Y n ∩ lift id ⁻¹' W := by
    refine ⟨amb_mem _, ?_⟩
    rw [Set.mem_preimage, lift_of_mem _ (amb_mem _), stateOf_amb]
    change S.r₀ ∈ amb ⁻¹' W
    rw [hWe]
    exact hr
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp hopen _ hmem
  have hc : Metric.closedBall (amb S.r₀) (ε / 2) ⊆ nonzero X Y n ∩ lift id ⁻¹' W :=
    (Metric.closedBall_subset_ball (half_lt_self hε)).trans hsub
  obtain ⟨A, hA, hid⟩ := JetAt.compact (r := 9)
    (f := lift (id : State X Y n → State X Y n)) (isCompact_closedBall (amb S.r₀) (ε / 2))
    fun y hy => contDiffAt_of_on_nonzero contDiffOn_lift_id (hc hy).1
  obtain ⟨B, hB, hg⟩ := S.jetAt_ext_gfun
  refine ⟨ε / 2, (Nat.factorial 9 : ℝ) * B * (max 1 A) ^ 9, half_pos hε, by positivity,
    fun y hy => ?_, fun γ y hy => ?_⟩
  · obtain ⟨hy0, hyW⟩ := hc (Metric.ball_subset_closedBall hy)
    refine ⟨hy0, hOK ?_⟩
    rw [← hWe]
    rw [Set.mem_preimage, lift_of_mem _ hy0] at hyW
    exact hyW
  · have hy0 := (hc (Metric.ball_subset_closedBall hy)).1
    have hu : lift id y ∈ Set.range (amb : State X Y n → Ambient X Y n) := by
      rw [lift_of_mem _ hy0]
      exact ⟨_, rfl⟩
    have h := (hid y (Metric.ball_subset_closedBall hy)).comp (hg γ _ hu)
    refine (h.congr ?_).norm_le
    exact eventuallyEq_of_mem (isOpen_nonzero.mem_nhds hy0) fun z hz =>
      ext_eq_comp_lift_id _ hz

/-! ### Measurability in the collection -/

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [LinearOrder J] [NeZero R] in
theorem measurableSet_cnd {E : Set d.Word} (hE : MeasurableSet E) : MeasurableSet (cnd E) := by
  have he : cnd E = ⋂ j : J, (fun γ : d.Collection => γ j) ⁻¹'
      {x : Unit ⊕ d.Word | ∀ g, x = Sum.inr g → g ∉ E} := by
    ext γ
    simp [cnd]
  rw [he]
  refine MeasurableSet.iInter fun j => measurable_pi_apply j ?_
  refine measurableSet_sum_iff.mpr ⟨?_, ?_⟩
  · have : (Sum.inl ⁻¹' {x : Unit ⊕ d.Word | ∀ g, x = Sum.inr g → g ∉ E}) = Set.univ := by
      ext u
      simp
    rw [this]
    exact MeasurableSet.univ
  · have : (Sum.inr ⁻¹' {x : Unit ⊕ d.Word | ∀ g, x = Sum.inr g → g ∉ E}) = Eᶜ := by
      ext g
      simp
    rw [this]
    exact hE.compl

theorem Setup.measurable_expo (s : State X Y n) :
    Measurable fun γ : d.Collection => S.expo γ s := by
  have h : Measurable fun γ : d.Collection => Collection.undo γ s :=
    (measurable_collection_undo S.props).comp (measurable_const.prodMk measurable_id)
  unfold Setup.expo
  exact (((S.smoothH.continuous.comp continuous_amb).measurable.comp h).sub
    measurable_const).const_mul _

include S in
theorem Setup.measurable_slotW (s : State X Y n) :
    Measurable fun x : Unit ⊕ d.Word => slotW d x s := by
  have h : Measurable fun g : d.Word => locW d g s := by
    classical
    unfold locW
    exact Measurable.ite (measurableSet_isHistory d.cap)
      (measurable_localWeight S.props S.smooth s) measurable_const
  exact measurable_const.sumElim h

theorem Setup.measurable_gfun (s : State X Y n) :
    Measurable fun γ : d.Collection => S.gfun γ s :=
  (S.measurable_expo s).exp.mul (Finset.measurable_prod _ fun j _ =>
    (S.measurable_slotW s).comp (measurable_pi_apply j))

/-! ### Differentiation under the integral -/

/-- The jets of the normalizer are integrals of the jets of the smooth weights. -/
theorem Setup.subsetJet_Z {E : Set d.Word} (hE : MeasurableSet E)
    [IsFiniteMeasure (collectionReference (rules := d.rules) (budget := d.budget) d.cap)]
    (I : Fin m → X ⊕ Y) (v : Fin m → Amb n) (hm : m ≤ 9) (A : Finset (Fin m)) :
    subsetJet (d.Z E) S.r₀ I v A =
      ∫ γ, (cnd E).indicator (fun γ => subsetJet (S.gfun γ) S.r₀ I v A) γ
        ∂collectionReference (rules := d.rules) (budget := d.budget) d.cap := by
  classical
  set μ := collectionReference (rules := d.rules) (budget := d.budget) d.cap with hμ
  obtain ⟨ρ, B, hρ, hB, hstate, hbound⟩ := S.exists_ball
  set U := Metric.ball (amb S.r₀) ρ with hU
  set F : Ambient X Y n → d.Collection → ℝ := fun y γ =>
    (cnd E).indicator (fun γ => ext (S.gfun γ) y) γ with hF
  have hAm : A.card ≤ 9 := (Finset.card_le_univ A).trans (by simpa using hm)
  have hUN : U ⊆ nonzero X Y n := fun y hy => (hstate y hy).1
  have hvalid : ∀ᵐ γ ∂μ, Collection.Valid d.cap γ := by
    rw [hμ]
    unfold collectionReference
    exact ae_restrict_mem measurableSet_valid
  have hsm : ∀ γ, ContDiffOn ℝ A.card (fun y => F y γ) U := by
    intro γ
    by_cases hγ : γ ∈ cnd E
    · simp only [F, Set.indicator_of_mem hγ]
      exact ((S.contDiffOn_ext_gfun γ).mono hUN).of_le (by exact_mod_cast le_top)
    · simp only [F, Set.indicator_of_notMem hγ]
      exact contDiffOn_const
  have hFm : ∀ y ∈ U, AEStronglyMeasurable (F y) μ := by
    intro y hy
    have h : Measurable fun γ : d.Collection => ext (S.gfun γ) y := by
      simp only [ext_of_mem _ (hUN hy)]
      exact S.measurable_gfun _
    exact (h.indicator (measurableSet_cnd hE)).aestronglyMeasurable
  have hder : ∀ γ, ∀ y ∈ U, ∀ k ≤ A.card,
      ‖iteratedFDeriv ℝ k (fun y => F y γ) y‖ ≤ B := by
    intro γ y hy k hk
    by_cases hγ : γ ∈ cnd E
    · simp only [F, Set.indicator_of_mem hγ]
      exact hbound γ y hy k (hk.trans hAm)
    · simp only [F, Set.indicator_of_notMem hγ]
      rcases k with _ | k
      · simpa using hB
      · rw [iteratedFDeriv_succ_const]
        simpa using hB
  have hmeas := Bg.IteratedFDerivMeasurable.proof (𝕜 := ℝ) μ A.card U F Metric.isOpen_ball
    hFm (Eventually.of_forall hsm)
  have hmain := (Bg.ParametricIntegralJet.proof (𝕜 := ℝ) μ A.card U F (fun _ => B)
    Metric.isOpen_ball (integrable_const B) hmeas
    (Eventually.of_forall fun γ => ⟨hsm γ, hder γ⟩)).2 (amb S.r₀) (Metric.mem_ball_self hρ)
  obtain ⟨hint, heq⟩ := hmain.1 A.card le_rfl
  have hZ : ext (d.Z E) =ᶠ[𝓝 (amb S.r₀)] fun y => ∫ γ, F y γ ∂μ := by
    refine eventuallyEq_of_mem (Metric.ball_mem_nhds _ hρ) fun y hy => ?_
    obtain ⟨hy0, hyK⟩ := hstate y hy
    rw [ext_of_mem _ hy0]
    change ∫ γ, d.weight E (stateOf y hy0) γ ∂μ = ∫ γ, F y γ ∂μ
    refine integral_congr_ae (hvalid.mono fun γ hγ => ?_)
    rw [S.weight_eq E hyK hγ]
    simp only [F, ext_of_mem _ hy0]
  rw [subsetJet_eq_iteratedFDeriv, (hZ.iteratedFDeriv ℝ A.card).eq_of_nhds, heq,
    ContinuousMultilinearMap.integral_apply hint]
  refine integral_congr_ae (Eventually.of_forall fun γ => ?_)
  by_cases hγ : γ ∈ cnd E
  · simp only [F, Set.indicator_of_mem hγ, subsetJet_eq_iteratedFDeriv]
  · simp only [F, Set.indicator_of_notMem hγ]
    have h0 : ∀ k, ∀ dirs : Fin k → Ambient X Y n, k = A.card → 0 < k →
        iteratedFDeriv ℝ k (fun _ : Ambient X Y n => (0 : ℝ)) (amb S.r₀) dirs = 0 := by
      intro k dirs _ hk
      rw [iteratedFDeriv_const_of_ne hk.ne']
      rfl
    rcases A.card.eq_zero_or_pos with hz | hz
    · have : ∀ k, k = 0 → ∀ dirs : Fin k → Ambient X Y n,
          iteratedFDeriv ℝ k (fun _ : Ambient X Y n => (0 : ℝ)) (amb S.r₀) dirs = 0 := by
        rintro k rfl dirs
        rw [iteratedFDeriv_zero_apply]
      exact this _ hz _
    · exact h0 _ _ rfl hz

end SigmaModel.HistoryJetInsertion
