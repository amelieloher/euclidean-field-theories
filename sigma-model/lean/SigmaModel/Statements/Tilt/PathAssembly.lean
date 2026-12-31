module

public import SigmaModel.Statements.Tilt.Paths
public import SigmaModel.Statements.Tilt.Replay
public import SigmaModel.Statements.Tilt.Recovery
public import SigmaModel.Statements.Tilt.LargeRules
public import SigmaModel.Statements.Cal.Entropy
public import SigmaModel.Statements.Cal.Reference
public import SigmaModel.Statements.Bg.Laws.MaximalCoupling
public import SigmaModel.Statements.Bg.Laws.Wasserstein
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# u.tilt.pathsum, assembly (P2:L5745–5756)
`TiltPathBound` follows from the replay kernels, the intermediate estimate at depth `i`, the
coupled descent and its marginals, the large-component event, the path sum off it, and the
comparison of `T` with `U_k` on the anchor windows (l.cal.entropy), glued through a maximal
coupling.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory SigmaModel.Compact SigmaModel.Stiff
open SigmaModel.Tilt SigmaModel.Cal
open scoped ENNReal

namespace SigmaModel.Tilt.PathAsm

theorem tv_map_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (μ ν : Measure X)
    {g : X → Y} (hg : Measurable g) : Bg.tv (μ.map g) (ν.map g) ≤ Bg.tv μ ν := by
  refine iSup₂_le fun A hA => ?_
  rw [Measure.map_apply hg hA, Measure.map_apply hg hA]
  exact le_iSup₂_of_le (g ⁻¹' A) (hg hA) le_rfl

theorem tv_ne_top {X : Type*} [MeasurableSpace X] (μ ν : Measure X) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] : Bg.tv μ ν ≠ ∞ := by
  refine ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr
    ⟨measure_ne_top μ Set.univ, measure_ne_top ν Set.univ⟩) ?_
  refine iSup₂_le fun A _ => add_le_add ?_ ?_
  · exact tsub_le_self.trans (measure_mono (Set.subset_univ A))
  · exact tsub_le_self.trans (measure_mono (Set.subset_univ A))

/-- A maximal coupling: the two points differ with probability at most the total variation. -/
theorem exists_coupling_ne_le (hMax : Bg.MaximalCoupling.Stmt.{0,0}) {X : Type}
    [MeasurableSpace X] [MeasurableEq X] (μ ν : Measure X) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] :
    ∃ π : Measure (X × X), Bg.IsCoupling μ ν π ∧ π {p | p.1 ≠ p.2} ≤ Bg.tv μ ν := by
  have hμ : μ ≪ μ+ν := Measure.AbsolutelyContinuous.rfl.add_right ν
  have hν : ν ≪ μ+ν := by
    rw [add_comm]; exact Measure.AbsolutelyContinuous.rfl.add_right μ
  set f : X → ℝ≥0∞ := μ.rnDeriv (μ+ν) with hf
  set g : X → ℝ≥0∞ := ν.rnDeriv (μ+ν) with hg
  have hfm : Measurable f := Measure.measurable_rnDeriv _ _
  have hgm : Measurable g := Measure.measurable_rnDeriv _ _
  have hfμ : (μ+ν).withDensity f = μ := Measure.withDensity_rnDeriv_eq _ _ hμ
  have hgν : (μ+ν).withDensity g = ν := Measure.withDensity_rnDeriv_eq _ _ hν
  have h1 : ∫⁻ x, f x ∂(μ+ν) = 1 := by
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, hfμ, measure_univ]
  have h2 : ∫⁻ x, g x ∂(μ+ν) = 1 := by
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, hgν, measure_univ]
  obtain ⟨κ, _, h⟩ := hMax Unit X (μ+ν) (fun p => f p.2) (fun p => g p.2)
    (hfm.comp measurable_snd) (hgm.comp measurable_snd) (fun _ => h1) (fun _ => h2)
  obtain ⟨hc, hne⟩ := h ()
  rw [hfμ, hgν] at hc
  refine ⟨κ (), hc, ?_⟩
  rw [hne]
  set A : Set X := {x | g x < f x} with hA
  have hAm : MeasurableSet A := measurableSet_lt hgm hfm
  have hfin : ∀ (m : Measure X) [IsFiniteMeasure m] (B : Set X), m B ≠ ∞ :=
    fun m _ B => measure_ne_top m B
  have hpos : ∫⁻ x, f x - g x ∂(μ+ν) = μ A - ν A := by
    have : (fun x => f x - g x) = A.indicator fun x => f x - g x := by
      funext x
      by_cases hx : x ∈ A
      · simp [hx]
      · rw [Set.indicator_of_notMem hx]
        exact tsub_eq_zero_of_le (not_lt.mp hx)
    rw [this, lintegral_indicator hAm, lintegral_sub hgm,
      ← withDensity_apply _ hAm, ← withDensity_apply _ hAm, hfμ, hgν]
    · rw [← withDensity_apply _ hAm, hgν]; exact hfin ν A
    · exact ae_restrict_of_forall_mem hAm fun x hx => le_of_lt hx
  have hneg : ∫⁻ x, g x - f x ∂(μ+ν) = ν Aᶜ - μ Aᶜ := by
    have : (fun x => g x - f x) = Aᶜ.indicator fun x => g x - f x := by
      funext x
      by_cases hx : x ∈ A
      · rw [Set.indicator_of_notMem (by simpa using hx)]
        exact tsub_eq_zero_of_le (le_of_lt hx)
      · rw [Set.indicator_of_mem (by simpa using hx)]
    rw [this, lintegral_indicator hAm.compl, lintegral_sub hfm,
      ← withDensity_apply _ hAm.compl, ← withDensity_apply _ hAm.compl, hfμ, hgν]
    · rw [← withDensity_apply _ hAm.compl, hfμ]; exact hfin μ Aᶜ
    · exact ae_restrict_of_forall_mem hAm.compl fun x hx => not_lt.mp (show ¬ g x < f x from hx)
  have heq : ν Aᶜ - μ Aᶜ = μ A - ν A := by
    have hle : ν A ≤ μ A := by
      have e1 : ν A = ∫⁻ x in A, g x ∂(μ+ν) := by rw [← withDensity_apply _ hAm, hgν]
      have e2 : μ A = ∫⁻ x in A, f x ∂(μ+ν) := by rw [← withDensity_apply _ hAm, hfμ]
      rw [e1, e2]
      exact setLIntegral_mono hfm fun x hx => le_of_lt hx
    rw [prob_compl_eq_one_sub hAm, prob_compl_eq_one_sub hAm]
    have h3 : (1 - ν A) - (1 - μ A) = μ A - ν A := by
      have ha : μ A ≤ 1 := prob_le_one
      have hb : ν A ≤ 1 := prob_le_one
      have key : (1 - ν A) = (μ A - ν A) + (1 - μ A) := by
        rw [add_comm, tsub_add_tsub_cancel ha hle]
      rw [key, ENNReal.add_sub_cancel_right (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self)]
    exact h3
  have hsum : ∫⁻ x, (f x - g x) + (g x - f x) ∂(μ+ν) = 2 * (μ A - ν A) := by
    rw [lintegral_add_left (f := fun x => f x - g x) (hfm.sub hgm), hpos, hneg, heq, two_mul]
  change (∫⁻ x, (f x - g x) + (g x - f x) ∂(μ+ν)) / 2 ≤ _
  rw [hsum, mul_comm, ENNReal.mul_div_cancel_right two_ne_zero ENNReal.ofNat_ne_top]
  exact le_iSup₂_of_le A hAm (le_self_add)

theorem edist_config_le_two {I : Type*} [Fintype I] {n : ℕ} (a b : Config I n) :
    edist a b ≤ 2 := by
  rw [edist_dist]
  refine (ENNReal.ofReal_le_ofReal (?_ : dist a b ≤ 2)).trans (by simp)
  refine (dist_pi_le_iff zero_le_two).mpr fun x => ?_
  change dist (a x : Amb n) (b x : Amb n) ≤ 2
  refine (dist_le_norm_add_norm _ _).trans ?_
  simp [one_add_one_eq_two]

/-- A coupling of `(T,P)` from a coupling of `(U,P)` and the total variation of `(T,U)`. -/
theorem glue_window (hMax : Bg.MaximalCoupling.Stmt.{0,0}) (hGlue : Bg.CouplingGlue.Stmt.{0,0,0})
    {I : Type} [Fintype I] {n : ℕ} [NeZero n] (μ ν ξ : Measure (Config I n))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ξ]
    (σ : Measure (Config I n × Config I n)) (hσ : Bg.IsCoupling ν ξ σ) :
    ∃ π, Bg.IsCoupling μ ξ π ∧
      ∫⁻ z, edist z.1 z.2 ∂π ≤ 2 * Bg.tv μ ν + ∫⁻ z, edist z.1 z.2 ∂σ := by
  obtain ⟨ρ, hρ, hne⟩ := exists_coupling_ne_le hMax μ ν
  obtain ⟨γ, h1, h2⟩ := hGlue (Config I n) (Config I n) (Config I n) μ ν ξ ρ σ hρ hσ
  have hm12 : Measurable fun p : Config I n × Config I n × Config I n => (p.1, p.2.1) := by
    fun_prop
  have hm13 : Measurable fun p : Config I n × Config I n × Config I n => (p.1, p.2.2) := by
    fun_prop
  refine ⟨γ.map fun p => (p.1, p.2.2), ⟨?_, ?_⟩, ?_⟩
  · rw [Measure.map_map measurable_fst hm13, ← hρ.1, ← h1, Measure.map_map measurable_fst hm12]
    rfl
  · rw [Measure.map_map measurable_snd hm13, ← hσ.2, ← h2,
      Measure.map_map measurable_snd measurable_snd]
    rfl
  have hdm : Measurable fun z : Config I n × Config I n => edist z.1 z.2 := by fun_prop
  have hone : Measurable (1 : Config I n × Config I n → ℝ≥0∞) := measurable_const
  have hS : MeasurableSet {p : Config I n × Config I n | p.1 ≠ p.2} :=
    (measurableSet_eq_fun measurable_fst measurable_snd).compl
  rw [lintegral_map hdm hm13]
  have hpt : ∀ p : Config I n × Config I n × Config I n, edist p.1 p.2.2 ≤
      2 * {p : Config I n × Config I n | p.1 ≠ p.2}.indicator
        (1 : Config I n × Config I n → ℝ≥0∞) (p.1, p.2.1) +
        edist p.2.1 p.2.2 := by
    intro p
    by_cases h : p.1 = p.2.1
    · simp [h]
    · rw [Set.indicator_of_mem (by exact h)]
      refine (edist_config_le_two _ _).trans ?_
      simp
  refine (lintegral_mono hpt).trans ?_
  have hi : Measurable fun p : Config I n × Config I n × Config I n =>
      2 * {p : Config I n × Config I n | p.1 ≠ p.2}.indicator
        (1 : Config I n × Config I n → ℝ≥0∞) (p.1, p.2.1) :=
    measurable_const.mul ((hone.indicator hS).comp hm12)
  rw [lintegral_add_left hi]
  refine add_le_add ?_ (le_of_eq ?_)
  · rw [lintegral_const_mul _ (by exact (hone.indicator hS).comp hm12),
      ← lintegral_map (hone.indicator hS) hm12, h1, lintegral_indicator_one hS]
    exact mul_le_mul_right hne 2
  · rw [← h2, lintegral_map hdm measurable_snd]

/-- A bounded function: the bad set costs its probability. -/
theorem lintegral_le_bad {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) (B : Set Ω)
    (f g : Ω → ℝ≥0∞) (h2 : ∀ ω, f ω ≤ 2) (hfg : ∀ ω, f ω ≤ g ω) :
    ∫⁻ ω, f ω ∂Q ≤ 2 * Q B + ∫⁻ ω in Bᶜ, g ω ∂Q := by
  rw [← lintegral_add_compl f (measurableSet_toMeasurable Q B)]
  refine add_le_add ?_ ?_
  · refine (lintegral_mono h2).trans ?_
    rw [setLIntegral_const, measure_toMeasurable]
  · refine (lintegral_mono hfg).trans (lintegral_mono' (Measure.restrict_mono ?_ le_rfl) le_rfl)
    exact Set.compl_subset_compl.mpr (subset_toMeasurable Q B)

theorem card_square {R : ℕ} (o : Site R R) (h : ℕ) (hh : h ≤ R) : (square o h).card = h^2 := by
  unfold square
  rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_range, sq]
  have hinj : ∀ a b : ℕ, a < h → b < h → (a : ZMod R) = (b : ZMod R) → a = b := by
    intro a b ha hb hab
    rw [ZMod.natCast_eq_natCast_iff] at hab
    exact Nat.ModEq.eq_of_lt_of_lt hab (ha.trans_le hh) (hb.trans_le hh)
  intro p hp q hq hpq
  simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hp hq
  have h1 := add_left_cancel (congrArg Prod.fst hpq)
  have h2 := add_left_cancel (congrArg Prod.snd hpq)
  exact Prod.ext (hinj _ _ hp.1 hq.1 h1) (hinj _ _ hp.2 hq.2 h2)

theorem measurable_spinWindow {s : Schedule} (j : ℕ) (hj : j ≤ s.J) (A : Finset (Site 0 0))
    (x : s.LevelSite true (Fin.last s.J)) : Measurable (spinWindow (s := s) j hj A x) := by
  refine Measurable.of_eval fun b => ?_
  unfold spinWindow Run.v
  fun_prop

/-- The variations between `T` and `U` on the spin windows, from their variations on the
joint windows. -/
theorem window_tv {s : Schedule} {hs : s.Valid} {D : Chain s hs} (E : Cal.Reference D true)
    (T U : Measure (Run s true)) [IsFiniteMeasure T] [IsFiniteMeasure U]
    {A : Finset (Site 0 0)} (hA : A.Nonempty) {j : ℕ} (hjJ : j ≤ s.J) {ik ij : Fin (s.J+1)}
    (hij : ij = levelAt s j hjJ) (hikj : ik ≤ ij) {diam mult : ℕ} {ε : ℝ}
    (G : Finset (s.LevelSite true (Fin.last s.J)))
    [NeZero (s.sideAt true (Fin.last s.J : Fin (s.J+1)))]
    (hdiam : ∀ x : s.LevelSite true (Fin.last s.J),
      Hist.setDiameter (R := s.sideAt true (Fin.last s.J : Fin (s.J+1)))
      ((A.image fun a => placed (R := s.sideAt true (Fin.last s.J : Fin (s.J+1)))
        (R' := s.sideAt true (ij : ℕ)) s.L j x a).image
        (Cal.ancestor s true ij (Fin.last s.J))) ≤ diam)
    (hmult : ∀ y, (Finset.univ.filter fun x : s.LevelSite true (Fin.last s.J) =>
      y ∈ (A.image fun a => placed (R := s.sideAt true (Fin.last s.J : Fin (s.J+1)))
        (R' := s.sideAt true (ij : ℕ)) s.L j x a).image
        (Cal.ancestor s true ij (Fin.last s.J))).card ≤ mult)
    (hjoint : ∀ V : Fin G.card → JointWindows s true ik, JointWindows.valid V diam mult →
      (∑ a, (Bg.tv (T.map ((V a).read E)) (U.map ((V a).read E))).toReal) / G.card ≤ ε) :
    (∑ x : G, (Bg.tv (T.map (spinWindow j hjJ A x.val))
      (U.map (spinWindow j hjJ A x.val))).toReal) / (G.card : ℝ) ≤ ε := by
  let e := G.equivFin
  let W := fun a : Fin G.card =>
    A.image fun b => placed (R := s.sideAt true (Fin.last s.J : Fin (s.J+1)))
      (R' := s.sideAt true (ij : ℕ)) s.L j (e.symm a).val b
  let V : Fin G.card → JointWindows s true ik := fun a =>
    (fun l => if h : l.val = ij then h ▸ W a else ∅, ∅)
  have hV : ∀ a, (V a).1 ⟨ij, hikj⟩ = W a := fun a => by simp [V]
  have hproj : ∀ a, (V a).project = (W a).image (Cal.ancestor s true ij (Fin.last s.J)) := by
    intro a
    unfold JointWindows.project
    have h0 : (V a).2 = ∅ := rfl
    rw [h0, Finset.image_empty, Finset.union_empty]
    ext y
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨l, hl⟩, hy⟩
      by_cases h : l = ij
      · subst h
        rwa [hV a] at hy
      · have : (V a).1 ⟨l, hl⟩ = ∅ := by simp [V, h]
        rw [this] at hy
        simp at hy
    · intro hy
      refine ⟨⟨ij, hikj⟩, ?_⟩
      rwa [hV a]
  have hvalid : JointWindows.valid V diam mult := by
    refine ⟨fun a => ?_, fun y => ?_⟩
    · rw [hproj]
      exact ⟨(hA.image _).image _, hdiam _⟩
    · refine le_trans ?_ (hmult y)
      refine Finset.card_le_card_of_injOn (fun a => (e.symm a).val) (fun a ha => ?_) ?_
      · simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ha ⊢
        rw [hproj] at ha
        exact ha
      · intro a _ b _ hab
        exact e.symm.injective (Subtype.ext hab)
  refine le_trans ?_ (hjoint V hvalid)
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [← Equiv.sum_comp e.symm fun x : G => (Bg.tv (T.map (spinWindow j hjJ A x.val))
    (U.map (spinWindow j hjJ A x.val))).toReal]
  refine Finset.sum_le_sum fun a _ => ?_
  have hread : Measurable ((V a).read E) := by
    unfold JointWindows.read
    refine Measurable.prodMk (Measurable.of_eval fun l => ?_) ?_
    · unfold restrictField Run.v; fun_prop
    · have : IsEmpty ((V a).2 : Finset (s.LevelSite true ik)) := by
        change IsEmpty ((∅ : Finset (s.LevelSite true ik)) : Type)
        infer_instance
      exact measurable_of_subsingleton_codomain _
  refine ENNReal.toReal_mono (tv_ne_top _ _) ?_
  have hmem : ∀ b : A, placed s.L j (e.symm a).val b.val ∈ (V a).1 ⟨ij, hikj⟩ := by
    intro b
    rw [hV a]
    exact Finset.mem_image_of_mem _ b.2
  let g := fun (z : ((l : {l : Fin (s.J+1) // ik ≤ l}) → Config ((V a).1 l) s.n) ×
      Config (V a).2 s.n) (b : A) => z.1 ⟨ij, hikj⟩ ⟨_, hmem b⟩
  have hg : Measurable g := by
    refine Measurable.of_eval fun b => ?_
    exact (measurable_pi_apply _).comp ((measurable_pi_apply _).comp measurable_fst)
  have hcomp : g ∘ (V a).read E = spinWindow j hjJ A (e.symm a).val := by
    funext z b
    subst hij
    rfl
  have := tv_map_le (T.map ((V a).read E)) (U.map ((V a).read E)) hg
  rwa [Measure.map_map hg hread, Measure.map_map hg hread, hcomp] at this

/-- The coupling of one anchor window: glue the descent to the comparison of `T` with `U`,
and split the descent cost at the large-component event. -/
theorem window_glue (hMax : Bg.MaximalCoupling.Stmt.{0,0})
    (hGlue : Bg.CouplingGlue.Stmt.{0,0,0}) {s : Schedule} {hs : s.Valid} {D : Chain s hs}
    (E : Cal.Reference D true) {j : ℕ} (hjJ : j ≤ s.J) {ij : Fin (s.J+1)}
    (hij : ij = levelAt s j hjJ) [NeZero s.n] {A : Finset (Site 0 0)}
    (x : s.LevelSite true (Fin.last s.J)) {B : Set (DescentSample D)}
    {lo : Fin (s.J+1)} {κ : ∀ l : Fin s.J, Kernel (StepInput s hs l) (StepDraw D l)}
    {π : Measure (FieldPair s lo)} {Q : Measure (DescentSample D)}
    (hQ : IsDescent D lo ij κ π Q) {T U : Measure (Run s true)}
    (hmarg : Bg.IsCoupling (U.map (Run.v ij)) (E.P.map (Run.v ij)) (Q.map fun ω => ω.1 ij))
    [IsProbabilityMeasure T] [IsProbabilityMeasure U] [IsProbabilityMeasure E.P] :
    ∃ ν : Measure (Config A s.n × Config A s.n),
      Bg.IsCoupling (T.map (spinWindow j hjJ A x)) (E.P.map (spinWindow j hjJ A x)) ν ∧
      ∫⁻ z, edist z.1 z.2 ∂ν ≤
        2 * Bg.tv (T.map (spinWindow j hjJ A x)) (U.map (spinWindow j hjJ A x)) +
        (2 * Q B + ∫⁻ ω in Bᶜ, ∑ a ∈ A, edist ((ω.1 ij).1 (placed s.L j x a))
          ((ω.1 ij).2 (placed s.L j x a)) ∂Q) := by
  have hsw := measurable_spinWindow j hjJ A x
  have hv : Measurable (Run.v (s := s) (ref := true) ij) := by unfold Run.v; fun_prop
  let w := fun q : Level s true ij => fun a : A => q (placed s.L j x a.val)
  have hw : Measurable w := Measurable.of_eval fun a => measurable_pi_apply _
  have hwsw : w ∘ Run.v ij = spinWindow j hjJ A x := by
    subst hij; rfl
  let q := fun ω : DescentSample D => (w (ω.1 ij).1, w (ω.1 ij).2)
  have hfm : Measurable fun ω : DescentSample D => ω.1 ij :=
    (measurable_pi_apply (X := FieldPair s) ij).comp measurable_fst
  have hq : Measurable q := (hw.comp hfm.fst).prodMk (hw.comp hfm.snd)
  have hσ : Bg.IsCoupling (U.map (spinWindow j hjJ A x)) (E.P.map (spinWindow j hjJ A x))
      (Q.map q) := by
    constructor
    · rw [Measure.map_map measurable_fst hq, ← hwsw, ← Measure.map_map hw hv, ← hmarg.1,
        Measure.map_map measurable_fst hfm, Measure.map_map hw (measurable_fst.comp hfm)]
      rfl
    · rw [Measure.map_map measurable_snd hq, ← hwsw, ← Measure.map_map hw hv, ← hmarg.2,
        Measure.map_map measurable_snd hfm, Measure.map_map hw (measurable_snd.comp hfm)]
      rfl
  have hQp : IsProbabilityMeasure Q := hQ.1
  have h1 : IsProbabilityMeasure (T.map (spinWindow j hjJ A x)) :=
    ⟨by rw [Measure.map_apply hsw MeasurableSet.univ]; simp⟩
  have h2 : IsProbabilityMeasure (U.map (spinWindow j hjJ A x)) :=
    ⟨by rw [Measure.map_apply hsw MeasurableSet.univ]; simp⟩
  have h3 : IsProbabilityMeasure (E.P.map (spinWindow j hjJ A x)) :=
    ⟨by rw [Measure.map_apply hsw MeasurableSet.univ]; simp⟩
  obtain ⟨ν, hν, hcost⟩ := glue_window hMax hGlue (T.map (spinWindow j hjJ A x))
    (U.map (spinWindow j hjJ A x)) (E.P.map (spinWindow j hjJ A x)) (Q.map q) hσ
  refine ⟨ν, hν, hcost.trans (add_le_add le_rfl ?_)⟩
  have hdm : Measurable fun z : Config A s.n × Config A s.n => edist z.1 z.2 := by fun_prop
  rw [lintegral_map hdm hq]
  refine lintegral_le_bad Q _ _ _ (fun ω => edist_config_le_two _ _) fun ω => ?_
  change edist (w (ω.1 ij).1) (w (ω.1 ij).2) ≤ _
  rw [edist_pi_def]
  refine Finset.sup_le fun a _ => ?_
  exact Finset.single_le_sum (f := fun a => edist ((ω.1 ij).1 (placed s.L j x a))
    ((ω.1 ij).2 (placed s.L j x a))) (fun _ _ => zero_le) a.2

/-- The average over a finite set of anchors of the three errors. -/
theorem average_bound {ι : Type*} [Fintype ι] (cost tv q I : ι → ℝ≥0∞) (N : ℝ≥0∞)
    (Cᵢ X Y δ : ℝ) (hC : 0 ≤ Cᵢ) (hX : 0 ≤ X) (hY : 0 ≤ Y) (hδ : 0 ≤ δ)
    (hcost : ∀ x, cost x ≤ 2 * tv x + (2 * q x + I x))
    (htv : (∑ x, tv x) / N ≤ ENNReal.ofReal (δ/8))
    (hq : (∑ x, q x) / N ≤ ENNReal.ofReal (Cᵢ*X + δ/8))
    (hI : (∑ x, I x) / N ≤ ENNReal.ofReal (Y + δ/8)) :
    (∑ x, cost x) / N ≤ ENNReal.ofReal (Y + 2*Cᵢ*X + δ) := by
  refine (ENNReal.div_le_div_right (Finset.sum_le_sum (s := Finset.univ) fun x _ => hcost x)
    _).trans ?_
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ENNReal.add_div, mul_div_assoc]
  refine (add_le_add (mul_le_mul_right htv 2)
    (add_le_add (mul_le_mul_right hq 2) hI)).trans ?_
  have h8 : 0 ≤ δ/8 := by positivity
  have h1 : 0 ≤ Cᵢ*X + δ/8 := by positivity
  have h2 : 0 ≤ Y + δ/8 := by positivity
  rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two,
    ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_add (mul_nonneg zero_le_two h1) h2,
    ← ENNReal.ofReal_add (mul_nonneg zero_le_two h8)
      (add_nonneg (mul_nonneg zero_le_two h1) h2)]
  apply ENNReal.ofReal_le_ofReal
  linarith

/-- The couplings of the fields at one level, read off couplings of the runs. -/
theorem level_coupling {s : Schedule} (ii : Fin (s.J+1)) (μ ν : Measure (Run s true))
    [IsProbabilityMeasure μ] (π : Measure (Run s true × Run s true))
    (hπ : Bg.IsCoupling μ ν π) :
    Bg.IsCoupling (μ.map (Run.v ii)) (ν.map (Run.v ii))
        (π.map fun z => (z.1.v ii, z.2.v ii)) ∧
      IsProbabilityMeasure (π.map fun z => (z.1.v ii, z.2.v ii)) ∧
      ∀ f : FieldPair s ii → ℝ≥0∞, Measurable f →
        ∫⁻ z, f z ∂(π.map fun z => (z.1.v ii, z.2.v ii)) =
          ∫⁻ z, f (z.1.v ii, z.2.v ii) ∂π := by
  have hv : Measurable (Run.v (s := s) (ref := true) ii) := by unfold Run.v; fun_prop
  have hF : Measurable fun z : Run s true × Run s true => (z.1.v ii, z.2.v ii) :=
    (hv.comp measurable_fst).prodMk (hv.comp measurable_snd)
  have hc : Bg.IsCoupling (μ.map (Run.v ii)) (ν.map (Run.v ii))
      (π.map fun z => (z.1.v ii, z.2.v ii)) := by
    constructor
    · rw [Measure.map_map measurable_fst hF, ← hπ.1, Measure.map_map hv measurable_fst]
      rfl
    · rw [Measure.map_map measurable_snd hF, ← hπ.2, Measure.map_map hv measurable_snd]
      rfl
  refine ⟨hc, ⟨?_⟩, fun f hf => lintegral_map hf hF⟩
  have := congrArg (fun m => m Set.univ) hc.1
  rw [Measure.map_apply measurable_fst MeasurableSet.univ,
    Measure.map_apply hv MeasurableSet.univ] at this
  simpa using this

/-- u.tilt.pathsum: the two errors of P2:L5745–5756 from their sources. -/
theorem _root_.SigmaModel.tiltPathBound_of_parts
    (hReplay : TiltReplay.Stmt) (hInt : TiltIntermediate.Stmt) (hCouple : TiltPathCouple.Stmt)
    (hMarg : TiltDescentMarginal.Stmt) (hLarge : TiltLargeComponents.Stmt)
    (hSum : TiltPathSum.Stmt) (hWin : TiltAnchorWindows.Stmt)
    (hJoint : CalEntropyJoint.Stmt) (hTilt : CalTiltProjection.Stmt)
    (hMax : Bg.MaximalCoupling.Stmt.{0,0}) (hGlue : Bg.CouplingGlue.Stmt.{0,0,0}) :
    TiltPathBound.Stmt := by
  refine Tilt.calRules_mono (fun r hv h hfree => ?_) (Tilt.calRules_and hReplay
    (Tilt.calRules_and hInt (Tilt.calRules_and hLarge (Tilt.calRules_and hSum hJoint))))
  obtain ⟨H₁, C, P, Cs, hH₁, hC, hCs, hrep⟩ := h.1 hfree
  obtain ⟨H₂, _, hint⟩ := h.2.1 hfree
  obtain ⟨H₃, _, hlarge⟩ := h.2.2.1 hfree C P Cs hC hCs
  obtain ⟨H₄, _, hsum⟩ := h.2.2.2.1 hfree C P Cs hC hCs
  obtain ⟨H₅, _, hjoint⟩ := h.2.2.2.2
  refine ⟨max H₁ (max H₂ (max H₃ (max H₄ H₅))), hH₁.trans (le_max_left _ _), fun H hH => ?_⟩
  simp only [max_le_iff] at hH
  obtain ⟨hH1, hH2, hH3, hH4, hH5⟩ := hH
  obtain ⟨C₀, c₀, hC₀, hc₀, hint⟩ := hint H hH2
  obtain ⟨rL, c', hrL, hc', hlarge⟩ := hlarge H hH3
  obtain ⟨rS, Cw, c, _, hCw, hc, hsum⟩ := hsum H hH4 C₀ c₀ hC₀ hc₀
  refine ⟨max rL rS, Cw, c, c', hrL.trans (le_max_left _ _), hCw, hc, hc', ?_⟩
  intro j hj A hA i hi
  obtain ⟨ρ₁, hlarge⟩ := hlarge j ((le_max_left _ _).trans hj) A hA i hi
  obtain ⟨ρ₂, hsum⟩ := hsum j ((le_max_right _ _).trans hj) A hA i hi
  obtain ⟨ρ, hρ1, hρ2⟩ : ∃ ρ, ρ₁ ≤ ρ ∧ ρ₂ ≤ ρ := ⟨max ρ₁ ρ₂, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨Cᵢ, hCᵢ, hlarge⟩ := hlarge ρ hρ1
  refine ⟨2*Cᵢ, by positivity, fun m hm δ hδ => ?_⟩
  have hδ8 : 0 < δ/8 := by linarith
  obtain ⟨δ', hδ', hsum⟩ := hsum ρ hρ2 m hm (δ/8) hδ8
  have hn3 : 3 ≤ r.n := hv.1
  have hrL2 : 2 ≤ r.L := by
    have : 10 ≤ r.L := hv.2.1
    omega
  -- the intermediate depth `k`
  obtain ⟨Ai, hAi⟩ : ∃ B, B = offsetBox (pathRadius r.L ρ m (offsetRadius A) j i) := ⟨_, rfl⟩
  have hAine : Ai.Nonempty := by
    rw [hAi]
    have h0 : ((0:ℤ),(0:ℤ)) ∈ (Finset.Icc
        (-(pathRadius r.L ρ m (offsetRadius A) j i : ℤ))
        (pathRadius r.L ρ m (offsetRadius A) j i : ℤ) ×ˢ Finset.Icc
        (-(pathRadius r.L ρ m (offsetRadius A) j i : ℤ))
        (pathRadius r.L ρ m (offsetRadius A) j i : ℤ)) := by simp
    exact ⟨_, h0⟩
  obtain ⟨k, hik, hint⟩ := hint i Ai hAine δ' hδ'
  have hint := hint k le_rfl
  have hlarge := hlarge m hm (δ/8) hδ8 k hik.le
  have hsum := hsum k hik.le
  -- the anchor windows and the comparison of `T` with `U_k`
  obtain ⟨diam, mult, hwin⟩ := hWin A hA
  obtain ⟨m₀, βJ, δJ, hm₀, _, hδJ, hjoint⟩ := hjoint H hH5 k diam mult (δ/8) hδ8
  obtain ⟨h₁, β₁, ε₁, hh₁, hβ₁, hε₁, hint⟩ := hint
  obtain ⟨h₂, β₂, ε₂, _, _, hε₂, hlarge⟩ := hlarge
  obtain ⟨h₃, β₃, ε₃, _, _, hε₃, hsum⟩ := hsum
  obtain ⟨β₄, hβ₄⟩ := large_depth r.n r.L H (r.C₁+2) k hn3 hrL2
  refine ⟨max (max h₁ m₀) (max h₂ h₃), max (max β₁ βJ) (max (max β₂ β₃) β₄),
    min (min ε₁ δJ) (min ε₂ ε₃), ?_, ?_, ?_, ?_⟩
  · exact hh₁.trans_le ((le_max_left _ _).trans (le_max_left _ _))
  · exact hβ₁.trans ((le_max_left _ _).trans (le_max_left _ _))
  · exact lt_min (lt_min hε₁ hδJ) (lt_min hε₂ hε₃)
  intro s hs D hsH hβ hjJ E hE hsupp o h hh hw T hTp hKL
  simp only [max_le_iff] at hβ hh
  obtain ⟨⟨hβa, hβJ⟩, ⟨hβb, hβc⟩, hβd⟩ := hβ
  obtain ⟨⟨hha, hhm⟩, hhb, hhc⟩ := hh
  have hCI := hE.1
  have hsn : s.n = r.n := hCI.1
  have hsL : s.L = r.L := hCI.2.1
  have hsD : s.D₀ = r.C₁+2 := hCI.2.2.2.1
  have hkJ : k ≤ s.J := by
    have := hβ₄ s.β hβd
    unfold Schedule.J
    rw [hsn, hsL, hsH, hsD]
    exact this
  have hiJ : i ≤ s.J := hik.le.trans hkJ
  have hKLs : ∀ ε : ℝ, min (min ε₁ δJ) (min ε₂ ε₃) ≤ ε →
      klDiv T E.P ≤ ENNReal.ofReal (ε*(h:ℝ)^2) := fun ε hε =>
    hKL.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hε (sq_nonneg _)))
  have hfin : klDiv T E.P ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hKL
  have hac : T ≪ E.P := by
    by_contra hcon
    exact hfin (klDiv_of_not_ac hcon)
  obtain ⟨πR, hπR, hcostR⟩ := hint s hs D hsH hβa hkJ E hE hsupp o h hha hw T
    (hKLs ε₁ ((min_le_left _ _).trans (min_le_left _ _))) hiJ
  let ik := levelAt s k hkJ
  have hik' : ik = levelAt s k hkJ := rfl
  let ii := levelAt s i hiJ
  have hii : ii = levelAt s i hiJ := rfl
  let ij := levelAt s j hjJ
  have hij : ij = levelAt s j hjJ := rfl
  have hkii : ik ≤ ii := by
    rw [hik', hii]; change s.J - k ≤ s.J - i; omega
  have hiij : ii ≤ ij := by
    rw [hii, hij]; change s.J - i ≤ s.J - j; omega
  -- the replay kernels
  have hrep := hrep s hs D (hsH.symm ▸ hH1) hCI
  choose κ hκ using hrep
  obtain ⟨hT0, hUk, hT0ac, hUkac, _, _, _, _, _⟩ := hTilt r s hs D E hE T hTp hac ik
  have hEp : IsProbabilityMeasure E.P := hE.2.2.2.1.1
  have hvm : ∀ l : Fin (s.J+1), Measurable (Run.v (s := s) (ref := true) l) := fun l => by
    unfold Run.v; fun_prop
  -- level `i` couplings and the descent
  have hcpl := fun x : square o h => level_coupling ii (E.Uk ik T) E.P (πR x) (hik' ▸ hπR x)
  obtain ⟨π, hπeq⟩ : ∃ f : square o h → Measure (FieldPair s ii),
      f = fun x => (πR x).map fun z => (z.1.v ii, z.2.v ii) := ⟨_, rfl⟩
  have hπ : ∀ x, Bg.IsCoupling ((E.Uk ik T).map (Run.v ii)) (E.P.map (Run.v ii)) (π x) := by
    intro x; rw [hπeq]; exact (hcpl x).1
  have hπp : ∀ x, IsProbabilityMeasure (π x) := by
    intro x; rw [hπeq]; exact (hcpl x).2.1
  have hQ := fun x : (square o h) => hCouple r hv s hs D hCI ii ij hiij κ (fun l => (hκ l).1) (π x) (hπp x)
  choose Q hQ using hQ
  have hmarg := fun x : (square o h) => hMarg r hv s hs D E hE C P Cs κ hκ ik ii ij hkii hiij T hac
    (π x) (hπ x) (Q x) (hQ x)
  have hlarge := hlarge s hs D hsH hβb hjJ E hE hsupp o h hhb hw T
    (hKLs ε₂ ((min_le_right _ _).trans (min_le_left _ _))) hkJ hiJ
  have hsum := hsum s hs D hsH hβc hjJ E hE hsupp o h hhc hw T
    (hKLs ε₃ ((min_le_right _ _).trans (min_le_right _ _))) hkJ hiJ
  have hlarge := hlarge κ hκ π hπ Q hQ
  have hbox : ∀ a ∈ offsetBox (pathRadius s.L ρ m (offsetRadius A) j i),
      (∑ x : (square o h), ∫⁻ z, edist (z.1 (placed s.L i x.val a)) (z.2 (placed s.L i x.val a))
        ∂π x) / ((square o h).card : ℝ≥0∞) ≤ ENNReal.ofReal (C₀ * Real.exp (-c₀*(H+i)) + δ') := by
    intro a ha
    rw [hsL, ← hAi] at ha
    refine le_trans (le_of_eq ?_) (hcostR a ha)
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    have hm' : Measurable fun z : FieldPair s ii =>
        edist (z.1 (placed s.L i x.val a)) (z.2 (placed s.L i x.val a)) := by fun_prop
    rw [hπeq]
    exact (hcpl x).2.2 _ hm'
  have hsum := hsum κ hκ π hπ hbox Q hQ
  -- the windows
  have hGcard : (square o h).card = h^2 := by
    have := s.levelNeZero hs true (Fin.last s.J)
    refine card_square o h ?_
    change h ≤ s.sideAt true s.J
    omega
  have hh0 : 0 < h := hh₁.trans_le hha
  have hGpos : 0 < (square o h).card := by rw [hGcard]; positivity
  have : NeZero s.n := ⟨by omega⟩
  have hjk : j ≤ k := ((hi.le).trans hik.le)
  have hikj : ik ≤ ij := hkii.trans hiij
  have hsw : ∀ x, Measurable (spinWindow (s := s) j hjJ A x) :=
    fun x => measurable_spinWindow j hjJ A x
  have := s.levelNeZero hs true (Fin.last s.J)
  have hdepth : depth ik = k := by
    rw [hik']; change s.J - (s.J - k) = k; omega
  have hUkp : IsProbabilityMeasure (E.Uk ik T) := hUk
  have htv : (∑ x : square o h, (Bg.tv (T.map (spinWindow j hjJ A x.val))
      ((E.Uk ik T).map (spinWindow j hjJ A x.val))).toReal) / ((square o h).card : ℝ) ≤ δ/8 := by
    have hw' := hwin s hs j hjJ
    rw [← hij] at hw'
    refine window_tv E T (E.Uk ik T) hA hjJ hij hikj (square o h) hw'.1 hw'.2 fun V hV => ?_
    have hKLJ : klDiv T E.P ≤ ENNReal.ofReal (δJ*((square o h).card : ℕ)) := by
      have := hKLs δJ ((min_le_left _ _).trans (min_le_right _ _))
      rwa [hGcard, Nat.cast_pow]
    have hm0G : m₀ ≤ (square o h).card := by
      rw [hGcard]; exact hhm.trans (Nat.le_self_pow two_ne_zero h)
    exact hjoint s hs D hsH hβJ E hE ik hdepth (square o h).card hm0G V hV T hTp hac hKLJ
      (E.Uk ik T) (Or.inr rfl)
  have hglue := fun x : square o h => window_glue hMax hGlue E hjJ hij (A := A) x.val
    (B := largeBad D ii ij ρ m (offsetRadius A) j x.val) (hQ x) (T := T) (hmarg x)
  choose ν hν hcost using hglue
  refine ⟨ν, fun x => hν x, ?_⟩
  have htv' : (∑ x : square o h, Bg.tv (T.map (spinWindow j hjJ A x.val))
      ((E.Uk ik T).map (spinWindow j hjJ A x.val))) / ((square o h).card : ℝ≥0∞) ≤
      ENNReal.ofReal (δ/8) := by
    have hne : ∀ x : square o h, Bg.tv (T.map (spinWindow j hjJ A x.val))
        ((E.Uk ik T).map (spinWindow j hjJ A x.val)) ≠ ∞ := fun x => tv_ne_top _ _
    have hc : (0:ℝ) < (square o h).card := by exact_mod_cast hGpos
    have e : (∑ x : square o h, Bg.tv (T.map (spinWindow j hjJ A x.val))
        ((E.Uk ik T).map (spinWindow j hjJ A x.val))) = ENNReal.ofReal
        (∑ x : square o h, (Bg.tv (T.map (spinWindow j hjJ A x.val))
          ((E.Uk ik T).map (spinWindow j hjJ A x.val))).toReal) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => ENNReal.toReal_nonneg]
      exact Finset.sum_congr rfl fun x _ => (ENNReal.ofReal_toReal (hne x)).symm
    rw [e, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_div_of_pos hc]
    exact ENNReal.ofReal_le_ofReal htv
  have e1 : Cᵢ*(1+(m : ℝ))^2*Real.exp (-c'*(H+j)*m) =
      Cᵢ*((1+(m:ℝ))^2*Real.exp (-c'*(H+j)*m)) := by ring
  have e2 : 2*Cᵢ*(1+(m : ℝ))^2*Real.exp (-c'*(H+j)*m) =
      2*Cᵢ*((1+(m:ℝ))^2*Real.exp (-c'*(H+j)*m)) := by ring
  rw [e1] at hlarge
  rw [e2]
  exact average_bound _ _ _ _ _ Cᵢ _ _ δ hCᵢ.le (by positivity) (by positivity) hδ.le hcost
    htv' hlarge hsum

end SigmaModel.Tilt.PathAsm
