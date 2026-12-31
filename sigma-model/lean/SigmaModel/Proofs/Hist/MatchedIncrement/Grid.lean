module

public import SigmaModel.Statements.Hist.Locality
public import SigmaModel.Statements.Hist.Law
public import SigmaModel.Proofs.Hist.MatchedIncrement.Geometry

/-!
# One grid for `HistoryMatchedIncrement` (P2:L2182–2192)

The logarithm of the history sum is the sum, over the sites in any order, of
`-log (1 - π(x is covered))` under the law which excludes the histories meeting the
earlier sites. Restriction and agreement of the laws give the bounds for one term.
-/

open MeasureTheory SigmaModel.Compact SigmaModel.Hist

namespace SigmaModel.HistoryMatchedIncrement

@[expose] public section

variable {X Y B J : Type} [DecidableEq B] [Fintype J] [LinearOrder J] {n : ℕ}
  {block : X → B} {obsBlock : Y → B}
  {rules : J → MoveRule X Y B block obsBlock n} {budget : ℕ}

theorem mem_memberList {γ : Hist.Collection rules budget} {g : Hist.Word rules (budget := budget)} :
    g ∈ memberList γ ↔ ∃ j, γ j = Sum.inr g := by
  simp only [memberList, members, List.mem_filterMap, Finset.mem_sort, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, _, h⟩
    exact ⟨j, Sum.getRight?_eq_some_iff.mp h⟩
  · rintro ⟨j, h⟩
    exact ⟨j, by simp [h], by simp [h]⟩

omit [Fintype J] [LinearOrder J] in
theorem measurableSet_shape (P : Shape J budget → Prop) :
    MeasurableSet {g : Hist.Word rules (budget := budget) | P g.1} := by
  refine MeasurableSpace.measurableSet_iInf.mpr fun s => ?_
  change MeasurableSet (Sigma.mk s ⁻¹' {g : Hist.Word rules (budget := budget) | P g.1})
  exact MeasurableSet.const (P s)

omit [LinearOrder J] in
theorem measurableSet_slots (T : J → Set (Hist.Word rules (budget := budget)))
    (hT : ∀ j, MeasurableSet (T j)) :
    MeasurableSet {γ : Hist.Collection rules budget | ∀ j g, γ j = Sum.inr g → g ∈ T j} := by
  have h : {γ : Hist.Collection rules budget | ∀ j g, γ j = Sum.inr g → g ∈ T j} =
      ⋂ j, (fun γ : Hist.Collection rules budget => γ j) ⁻¹' (Sum.inr '' (T j)ᶜ)ᶜ := by
    ext γ
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_compl_iff,
      Set.mem_image]
    refine forall_congr' fun j => ⟨fun h ⟨g, hg, e⟩ => hg (h g e.symm), fun h g e => ?_⟩
    by_contra hg
    exact h ⟨g, hg, e.symm⟩
  rw [h]
  exact MeasurableSet.iInter fun j =>
    measurable_pi_apply (X := fun _ : J => Unit ⊕ Hist.Word rules (budget := budget)) j
      (hT j).compl.inr_image.compl

section StepData

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  {R : ℕ} [NeZero R] (d : StepData X Y (Site R R) J n)

/-- The histories meeting one site. -/
def hit (x : Site R R) : Set d.Word := {g | x ∈ g.sites}

/-- Some member of the collection covers the site. -/
def Cov (x : Site R R) (γ : d.Collection) : Prop := ∃ g ∈ memberList γ, x ∈ g.sites

noncomputable def prob (E : Set d.Word) (r : State X Y n) (x : Site R R) : ℝ :=
  (d.π E r).real {γ | Cov d x γ}

noncomputable abbrev ref : Measure d.Collection :=
  collectionReference (rules := d.rules) (budget := d.budget) d.cap

omit [Fintype J] [LinearOrder J] [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [NeZero R] in
theorem measurableSet_hit (x : Site R R) : MeasurableSet (hit d x) :=
  measurableSet_shape (rules := d.rules) (budget := d.budget)
    fun s => x ∈ s.1.biUnion fun j => (d.rules j).patch

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem measurableSet_cov (x : Site R R) : MeasurableSet {γ : d.Collection | Cov d x γ} := by
  have h : {γ : d.Collection | Cov d x γ} =
      {γ : d.Collection | ∀ j g, γ j = Sum.inr g → g ∈ (hit d x)ᶜ}ᶜ := by
    ext γ
    simp only [Cov, mem_memberList, Set.mem_compl_iff, Set.mem_ofPred_eq, hit, not_forall,
      not_not, exists_prop]
    exact ⟨fun ⟨g, ⟨j, hj⟩, hx⟩ => ⟨j, g, hj, hx⟩, fun ⟨j, g, hj, hx⟩ => ⟨g, ⟨j, hj⟩, hx⟩⟩
  rw [h]
  exact (measurableSet_slots (rules := d.rules) (budget := d.budget)
    (fun _ => (hit d x)ᶜ) fun _ => (measurableSet_hit d x).compl).compl

/-- What is used of `HistoryNormalisation`. -/
structure Facts : Prop where
  finite : IsFiniteMeasure (ref d)
  atom : ref d {empty} = 1
  meas : ∀ E : Set d.Word, MeasurableSet E → ∀ r, Measurable (d.weight E r)
  nonneg : ∀ E : Set d.Word, MeasurableSet E → ∀ r ∈ d.chart, ∀ γ, 0 ≤ d.weight E r γ
  integrable : ∀ E : Set d.Word, MeasurableSet E → ∀ r ∈ d.chart,
    Integrable (d.weight E r) (ref d)
  one_le : ∀ E : Set d.Word, MeasurableSet E → ∀ r ∈ d.chart, 1 ≤ d.Z E r

variable {d}

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem Z_eq (E : Set d.Word) (r : State X Y n) : d.Z E r = ∫ γ, d.weight E r γ ∂ref d :=
  rfl

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem Facts.pos (h : Facts d) {E : Set d.Word} (hE : MeasurableSet E) {r : State X Y n}
    (hr : r ∈ d.chart) : 0 < d.Z E r :=
  lt_of_lt_of_le zero_lt_one (h.one_le E hE r hr)

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem Facts.real_law (h : Facts d) {E : Set d.Word} (hE : MeasurableSet E)
    {r : State X Y n} (hr : r ∈ d.chart) {S : Set d.Collection} (hS : MeasurableSet S) :
    (d.π E r).real S = (∫ γ in S, d.weight E r γ ∂ref d) / d.Z E r := by
  have hZ := h.pos hE hr
  have hnn : ∀ γ, 0 ≤ d.weight E r γ / d.Z E r := fun γ =>
    div_nonneg (h.nonneg E hE r hr γ) hZ.le
  have hπ : d.π E r = (ref d).withDensity
      fun γ => ENNReal.ofReal (d.weight E r γ / d.Z E r) := rfl
  rw [measureReal_def, hπ, withDensity_apply _ hS,
    ← ofReal_integral_eq_lintegral_ofReal ((h.integrable E hE r hr).div_const _).restrict
      (Filter.Eventually.of_forall hnn),
    ENNReal.toReal_ofReal (integral_nonneg hnn), integral_div]

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
open scoped Classical in
theorem weight_union (E F : Set d.Word) (r : State X Y n) (γ : d.Collection) :
    d.weight (E ∪ F) r γ = if ∀ g ∈ memberList γ, g ∉ F then d.weight E r γ else 0 := by
  have ha : d.active (E ∪ F) r γ ↔ d.active E r γ ∧ ∀ g ∈ memberList γ, g ∉ F := by
    unfold StepData.active
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨h1, h2, fun g hg => ⟨fun h => (h3 g hg).1 (Or.inl h), (h3 g hg).2⟩⟩,
        fun g hg h => (h3 g hg).1 (Or.inr h)⟩
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩
      exact ⟨h1, h2, fun g hg => ⟨fun h => h.elim (h3 g hg).1 (h4 g hg), (h3 g hg).2⟩⟩
  unfold StepData.weight
  by_cases hF : ∀ g ∈ memberList γ, g ∉ F
  · rw [ite_eq_left hF]
    exact ite_congr (propext (ha.trans (and_iff_left hF))) (fun _ => rfl) fun _ => rfl
  · rw [ite_eq_right hF]
    exact ite_eq_right fun h => hF (ha.mp h).2

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem cov_iff_not (x : Site R R) (γ : d.Collection) :
    (∀ g ∈ memberList γ, g ∉ hit d x) ↔ ¬Cov d x γ := by
  simp only [Cov, hit, Set.mem_ofPred_eq, not_exists, not_and]

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem prob_union_hit (E : Set d.Word) (r : State X Y n) (x : Site R R)
    (h : Facts d) (hE : MeasurableSet E) (hr : r ∈ d.chart) :
    prob d (E ∪ hit d x) r x = 0 := by
  have hE' := hE.union (measurableSet_hit d x)
  rw [prob, h.real_law hE' hr (measurableSet_cov d x),
    setIntegral_eq_zero_of_forall_eq_zero, zero_div]
  intro γ hγ
  rw [weight_union, ite_eq_right]
  exact fun hc => (cov_iff_not x γ).mp hc hγ

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem Z_union_hit (h : Facts d) {E : Set d.Word} (hE : MeasurableSet E)
    {r : State X Y n} (hr : r ∈ d.chart) (x : Site R R) :
    d.Z (E ∪ hit d x) r = d.Z E r * (1 - prob d E r x) := by
  have h1 : d.Z (E ∪ hit d x) r = ∫ γ in {γ | Cov d x γ}ᶜ, d.weight E r γ ∂ref d := by
    rw [Z_eq, ← integral_indicator (measurableSet_cov d x).compl]
    refine integral_congr_ae (Filter.Eventually.of_forall fun γ => ?_)
    classical
    simp only [weight_union, Set.indicator_apply, Set.mem_compl_iff, Set.mem_ofPred_eq,
      cov_iff_not]
  have h2 := integral_add_compl (measurableSet_cov d x) (h.integrable E hE r hr)
  rw [← Z_eq] at h2
  have hZ := (h.pos hE hr).ne'
  rw [h1, prob, h.real_law hE hr (measurableSet_cov d x), mul_sub, mul_div_cancel₀ _ hZ]
  linarith

variable (d) in
noncomputable def logStep (E : Set d.Word) (r : State X Y n) (x : Site R R) : ℝ :=
  Real.log (d.Z E r) - Real.log (d.Z (E ∪ hit d x) r)

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem logStep_eq (h : Facts d) {E : Set d.Word} (hE : MeasurableSet E)
    {r : State X Y n} (hr : r ∈ d.chart) (x : Site R R) (hp : prob d E r x < 1) :
    logStep d E r x = -Real.log (1 - prob d E r x) := by
  rw [logStep, Z_union_hit h hE hr, Real.log_mul (h.pos hE hr).ne' (by linarith)]
  ring

variable (d) in
def excl (E : Set d.Word) (L : List (Site R R)) : Set d.Word :=
  L.foldl (fun F x => F ∪ hit d x) E

variable (d) in
noncomputable def logSum (r : State X Y n) : Set d.Word → List (Site R R) → ℝ
  | _, [] => 0
  | E, x :: L => logStep d E r x + logSum r (E ∪ hit d x) L

omit [Fintype J] [LinearOrder J] [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [NeZero R] in
theorem mem_excl (E : Set d.Word) (L : List (Site R R)) (g : d.Word) :
    g ∈ excl d E L ↔ g ∈ E ∨ ∃ x ∈ L, x ∈ g.sites := by
  induction L generalizing E with
  | nil => simp [excl]
  | cons x L ih =>
    change g ∈ excl d (E ∪ hit d x) L ↔ _
    rw [ih, List.exists_mem_cons_iff, ← or_assoc]
    rfl

omit [Fintype J] [LinearOrder J] [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [NeZero R] in
theorem measurableSet_excl {E : Set d.Word} (hE : MeasurableSet E) (L : List (Site R R)) :
    MeasurableSet (excl d E L) := by
  induction L generalizing E with
  | nil => exact hE
  | cons x L ih => exact ih (hE.union (measurableSet_hit d x))

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem log_Z_eq (r : State X Y n) (E : Set d.Word) (L : List (Site R R)) :
    Real.log (d.Z E r) = logSum d r E L + Real.log (d.Z (excl d E L) r) := by
  induction L generalizing E with
  | nil => simp [logSum, excl]
  | cons x L ih =>
    change _ = logStep d E r x + logSum d r (E ∪ hit d x) L +
      Real.log (d.Z (excl d (E ∪ hit d x) L) r)
    rw [add_assoc, ← ih, logStep]
    ring

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem logSum_append (r : State X Y n) (E : Set d.Word) (L M : List (Site R R)) :
    logSum d r E (L ++ M) = logSum d r E L + logSum d r (excl d E L) M := by
  induction L generalizing E with
  | nil => simp [logSum, excl]
  | cons x L ih =>
    change logStep d E r x + logSum d r (E ∪ hit d x) (L ++ M) =
      (logStep d E r x + logSum d r (E ∪ hit d x) L) +
        logSum d r (excl d (E ∪ hit d x) L) M
    rw [ih, add_assoc]

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
/-- Once every site is excluded only the empty collection is left. -/
theorem Z_excl_all (h : Facts d) (hsites : ∀ g : d.Word, g.IsHistory d.cap → g.sites.Nonempty)
    {r : State X Y n} (hr : r ∈ d.chart) (E : Set d.Word) (L : List (Site R R))
    (hL : ∀ x, x ∈ L) : d.Z (excl d E L) r = 1 := by
  have hnil : memberList (empty : d.Collection) = [] := by
    rw [List.eq_nil_iff_forall_not_mem]
    intro g hg
    obtain ⟨j, hj⟩ := mem_memberList.mp hg
    exact Sum.inl_ne_inr hj
  have hw : ∀ γ, d.weight (excl d E L) r γ =
      Set.indicator {(empty : d.Collection)} (fun _ => (1 : ℝ)) γ := by
    intro γ
    by_cases hγ : γ = empty
    · rw [hγ, Set.indicator_of_mem (Set.mem_singleton _)]
      have ha : d.active (excl d E L) r empty :=
        ⟨hr, ⟨fun j g hj => (Sum.inl_ne_inr hj).elim,
          fun j k g h _ hj => (Sum.inl_ne_inr hj).elim⟩, fun g hg => by simp [hnil] at hg⟩
      rw [StepData.weight, ite_eq_left ha, hnil]
      simp [StepData.exponent, Hist.Collection.undo, hnil]
    · rw [Set.indicator_of_notMem (by simpa using hγ), StepData.weight, ite_eq_right]
      refine fun ha => hγ ?_
      funext j
      cases hj : γ j with
      | inl u => rfl
      | inr g =>
        have hg : g ∈ memberList γ := mem_memberList.mpr ⟨j, hj⟩
        obtain ⟨x, hx⟩ := hsites g (ha.2.1.1 j g hj).1
        exact ((ha.2.2 g hg).1 ((mem_excl E L g).mpr (Or.inr ⟨x, hL x, hx⟩))).elim
  have hm : MeasurableSet ({empty} : Set d.Collection) := by
    have he : ({empty} : Set d.Collection) =
        Set.univ.pi fun _ : J => ({Sum.inl ()} : Set (Unit ⊕ d.Word)) := by
      ext γ
      simp only [Set.mem_singleton_iff, Set.mem_univ_pi]
      exact funext_iff
    rw [he]
    refine MeasurableSet.univ_pi fun _ => ?_
    have h1 : ({Sum.inl ()} : Set (Unit ⊕ d.Word)) = Sum.inl '' ({()} : Set Unit) := by
      rw [Set.image_singleton]
    rw [h1]
    exact (measurableSet_singleton ()).inl_image
  rw [Z_eq, integral_congr_ae (Filter.Eventually.of_forall hw), integral_indicator_const _ hm,
    measureReal_def, h.atom]
  simp

end StepData

end

end SigmaModel.HistoryMatchedIncrement
