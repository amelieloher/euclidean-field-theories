module

public import SigmaModel.Proofs.Hist.RetainedMatch.Words

/-!
# HistoryRetainedMatch: the label correspondence (P2:L2176–2179)

The data relating the labels of two steps on retained neighbourhoods, the
transport of retained histories and of their reference measure.
-/

@[expose] public section

open MeasureTheory SigmaModel.Compact SigmaModel.HistoryInverseExists

namespace SigmaModel.HistoryRetainedMatch

open Hist Function

noncomputable section

variable {X Y J X' Y' J' K : Type}
  [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [Fintype X'] [Fintype Y'] [DecidableEq X'] [DecidableEq Y'] [Fintype J'] [LinearOrder J']
  [Fintype K] [LinearOrder K]
  {R R' n : ℕ} [NeZero R] [NeZero R']

/-- A common set of labels for the retained neighbourhoods of two steps. -/
structure Corr (K : Type) (d : StepData X Y (Site R R) J n)
    (d' : StepData X' Y' (Site R' R') J' n) (U : Finset (Site R R))
    (U' : Finset (Site R' R')) where
  /-- The labels of the first step. -/
  ι : K ↪ J
  /-- The labels of the second step. -/
  ι' : K ↪ J'
  range : ∀ j, (∃ k, ι k = j) ↔ (d.rules j).patch ⊆ U
  range' : ∀ j, (∃ k, ι' k = j) ↔ (d'.rules j).patch ⊆ U'
  adj : ∀ k l, ι l ∈ neighbours d.rules (ι k) ↔ ι' l ∈ neighbours d'.rules (ι' k)
  nb : ∀ k, ∀ j' ∈ neighbours d'.rules (ι' k), ∃ j ∈ neighbours d.rules (ι k),
    ∀ s, ι s = j → ι' s = j'
  nb' : ∀ k, ∀ j ∈ neighbours d.rules (ι k), ∃ j' ∈ neighbours d'.rules (ι' k),
    ∀ s, ι' s = j' → ι s = j
  /-- The correspondence of marks. -/
  mark : ∀ k, (d.rules (ι k)).Mark ≃ᵐ (d'.rules (ι' k)).Mark
  markPres : ∀ k, MeasurePreserving (mark k) (d.rules (ι k)).reference
    (d'.rules (ι' k)).reference

variable {d : StepData X Y (Site R R) J n} {d' : StepData X' Y' (Site R' R') J' n}
  {U : Finset (Site R R)} {U' : Finset (Site R' R')}

namespace Corr

variable (c : Corr K d d' U U')

/-- The correspondence read backwards. -/
def symm : Corr K d' d U' U where
  ι := c.ι'
  ι' := c.ι
  range := c.range'
  range' := c.range
  adj k l := (c.adj k l).symm
  nb := c.nb'
  nb' := c.nb
  mark k := (c.mark k).symm
  markPres k := (c.markPres k).symm _

/-- Adjacency on the common labels. -/
def NK (k : K) : Finset K :=
  Finset.univ.filter fun l => c.ι l ∈ neighbours d.rules (c.ι k)

omit [Fintype X'] [Fintype Y'] [DecidableEq X'] [DecidableEq Y'] [Fintype X] [Fintype Y]
  [DecidableEq X] [DecidableEq Y] [LinearOrder K] [NeZero R] [NeZero R'] in
theorem mem_NK (k l : K) : l ∈ c.NK k ↔ c.ι l ∈ neighbours d.rules (c.ι k) := by
  simp [NK]

omit [Fintype X'] [Fintype Y'] [DecidableEq X'] [DecidableEq Y'] [Fintype X] [Fintype Y]
  [DecidableEq X] [DecidableEq Y] [LinearOrder K] [NeZero R] [NeZero R'] in
theorem mem_NK' (k l : K) : l ∈ c.NK k ↔ c.ι' l ∈ neighbours d'.rules (c.ι' k) :=
  (c.mem_NK k l).trans (c.adj k l)

omit [Fintype X'] [Fintype Y'] [DecidableEq X'] [DecidableEq Y'] [Fintype X] [Fintype Y]
  [DecidableEq X] [DecidableEq Y] [LinearOrder K] [NeZero R] [NeZero R'] in
/-- A neighbourhood which stays inside the retained labels transports. -/
theorem neighbours_eq {k : K} (h : ∀ j ∈ neighbours d.rules (c.ι k), ∃ s, c.ι s = j) :
    neighbours d.rules (c.ι k) = (c.NK k).map c.ι ∧
      neighbours d'.rules (c.ι' k) = (c.NK k).map c.ι' := by
  constructor
  · ext j
    rw [Finset.mem_map]
    constructor
    · intro hj
      obtain ⟨s, rfl⟩ := h j hj
      exact ⟨s, (c.mem_NK _ _).2 hj, rfl⟩
    · rintro ⟨s, hs, rfl⟩
      exact (c.mem_NK _ _).1 hs
  · ext j'
    rw [Finset.mem_map]
    constructor
    · intro hj'
      obtain ⟨j, hj, hs⟩ := c.nb k j' hj'
      obtain ⟨s, rfl⟩ := h j hj
      exact ⟨s, (c.mem_NK _ _).2 hj, hs s rfl⟩
    · rintro ⟨s, hs, rfl⟩
      exact (c.mem_NK' _ _).1 hs

/-- The conditions on the shape of a history. -/
def HS {N : ℕ} (rules : J → MoveRule X Y (Site R R) d.block d.obsBlock n) (ι : K ↪ J)
    (cap : ℕ) (τ : Shape K N) : Prop :=
  connected rules (τ.failures.map ι) ∧
    τ.1.map ι = Hist.neighbourhood rules (τ.failures.map ι) ∧ τ.count ≤ cap

omit [Fintype X'] [Fintype Y'] [DecidableEq X'] [DecidableEq Y'] [Fintype X] [Fintype Y]
  [DecidableEq X] [DecidableEq Y] [NeZero R] [NeZero R'] in
theorem connected_transport (F : Finset K)
    (hF : ∀ k ∈ F, ∀ j ∈ neighbours d.rules (c.ι k), ∃ s, c.ι s = j)
    (h : connected d.rules (F.map c.ι)) : connected d'.rules (F.map c.ι') := by
  have sq : ∀ a ∈ F, ∀ b ∈ F, squareAdjacent d.rules (c.ι a) (c.ι b) →
      squareAdjacent d'.rules (c.ι' a) (c.ι' b) := by
    intro a ha b hb hab
    unfold squareAdjacent at hab ⊢
    rw [(c.neighbours_eq (hF a ha)).1, (c.neighbours_eq (hF b hb)).1, ← Finset.map_inter,
      Finset.map_nonempty] at hab
    rw [(c.neighbours_eq (hF a ha)).2, (c.neighbours_eq (hF b hb)).2, ← Finset.map_inter,
      Finset.map_nonempty]
    exact hab
  refine ⟨Finset.map_nonempty.2 (Finset.map_nonempty.1 h.1), fun j' hj' k' hk' => ?_⟩
  obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hj'
  obtain ⟨b, hb, rfl⟩ := Finset.mem_map.1 hk'
  have chain := h.2 (c.ι a) (Finset.mem_map_of_mem _ ha) (c.ι b) (Finset.mem_map_of_mem _ hb)
  have key : ∀ j, Relation.ReflTransGen (fun x y => x ∈ F.map c.ι ∧ y ∈ F.map c.ι ∧
        squareAdjacent d.rules x y) (c.ι a) j → ∃ s ∈ F, c.ι s = j ∧
      Relation.ReflTransGen (fun x y => x ∈ F.map c.ι' ∧ y ∈ F.map c.ι' ∧
        squareAdjacent d'.rules x y) (c.ι' a) (c.ι' s) := by
    intro j hj
    induction hj with
    | refl => exact ⟨a, ha, rfl, .refl⟩
    | tail _ step ih =>
      obtain ⟨s, hs, rfl, path⟩ := ih
      obtain ⟨-, hy, hsq⟩ := step
      obtain ⟨t, ht, rfl⟩ := Finset.mem_map.1 hy
      exact ⟨t, ht, rfl, path.tail ⟨Finset.mem_map_of_mem _ hs, Finset.mem_map_of_mem _ ht,
        sq s hs t ht hsq⟩⟩
  obtain ⟨s, -, hs, path⟩ := key _ chain
  obtain rfl := c.ι.injective hs
  exact path

omit [Fintype X'] [Fintype Y'] [DecidableEq X'] [DecidableEq Y'] [Fintype X] [Fintype Y]
  [DecidableEq X] [DecidableEq Y] [Fintype K] [NeZero R] [NeZero R'] in
theorem closed_of_HS {N : ℕ} {cap : ℕ} {τ : Shape K N} (h : HS d.rules c.ι cap τ) :
    ∀ k ∈ τ.failures, ∀ j ∈ neighbours d.rules (c.ι k), ∃ s, c.ι s = j := by
  intro k hk j hj
  have : j ∈ τ.1.map c.ι := by
    rw [h.2.1]
    exact Finset.mem_biUnion.2 ⟨_, Finset.mem_map_of_mem _ hk, hj⟩
  obtain ⟨s, -, rfl⟩ := Finset.mem_map.1 this
  exact ⟨s, rfl⟩

omit [Fintype X'] [Fintype Y'] [DecidableEq X'] [DecidableEq Y'] [Fintype X] [Fintype Y]
  [DecidableEq X] [DecidableEq Y] [NeZero R] [NeZero R'] in
theorem HS_transport {N : ℕ} {cap : ℕ} {τ : Shape K N} (h : HS d.rules c.ι cap τ) :
    HS d'.rules c.ι' cap τ := by
  have hF := c.closed_of_HS h
  refine ⟨c.connected_transport _ hF h.1, ?_, h.2.2⟩
  have e : ∀ {L : Type} [Fintype L] [LinearOrder L] (f : K ↪ L) (N : L → Finset L),
      (∀ k ∈ τ.failures, N (f k) = (c.NK k).map f) →
      (τ.failures.map f).biUnion N = (τ.failures.biUnion c.NK).map f := by
    intro L _ _ f N hN
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_map]
    constructor
    · rintro ⟨j, ⟨k, hk, rfl⟩, hx⟩
      rw [hN k hk, Finset.mem_map] at hx
      obtain ⟨s, hs, rfl⟩ := hx
      exact ⟨s, ⟨k, hk, hs⟩, rfl⟩
    · rintro ⟨s, ⟨k, hk, hs⟩, rfl⟩
      exact ⟨_, ⟨k, hk, rfl⟩, by
        rw [hN k hk]
        exact Finset.mem_map_of_mem _ hs⟩
  have h1 := h.2.1
  unfold Hist.neighbourhood at h1 ⊢
  rw [e c.ι _ fun k hk => (c.neighbours_eq (hF k hk)).1] at h1
  rw [e c.ι' _ fun k hk => (c.neighbours_eq (hF k hk)).2, Finset.map_injective _ h1]

omit [Fintype X'] [Fintype Y'] [DecidableEq X'] [DecidableEq Y'] [Fintype X] [Fintype Y]
  [DecidableEq X] [DecidableEq Y] [NeZero R] [NeZero R'] in
/-- Retained words over the common labels. -/
theorem mem_retained_iff {N : ℕ} (hN : N ≤ d.budget) (cap : ℕ) (τ : Shape K N)
    (y : Fib d.rules c.ι τ) :
    W d.rules c.ι hN τ y ∈ retainedWords d U cap ↔
      KValid c.NK τ y.1 (fun i => (y.2 i).isRight) ∧ HS d.rules c.ι cap τ := by
  have hsites : (W d.rules c.ι hN τ y).sites ⊆ U := by
    intro x hx
    obtain ⟨j, hj, hx⟩ := Finset.mem_biUnion.1 hx
    obtain ⟨k, -, rfl⟩ := Finset.mem_map.1 (show j ∈ τ.1.map c.ι from hj)
    exact (c.range _).1 ⟨k, rfl⟩ hx
  have hv := valid_W (rules := d.rules) (ι := c.ι) hN τ y c.NK c.mem_NK
  have hf := failures_W (rules := d.rules) (ι := c.ι) hN τ y
  rw [← hv]
  unfold HS
  change (Word.IsHistory cap _ ∧ _ ∧ d.tieFree _) ↔ _
  unfold Word.IsHistory
  rw [hf]
  exact ⟨fun ⟨⟨h1, h2⟩, _, h3⟩ => ⟨⟨h1, h3⟩, h2⟩,
    fun ⟨⟨h1, h3⟩, h2⟩ => ⟨⟨h1, h2⟩, hsites, h3⟩⟩

/-- The transport of priorities and marks. -/
def E {N : ℕ} (τ : Shape K N) : Fib d.rules c.ι τ ≃ᵐ Fib d'.rules c.ι' τ :=
  MeasurableEquiv.prodCongr (MeasurableEquiv.refl _)
    (MeasurableEquiv.piCongrRight fun i =>
      MeasurableEquiv.sumCongr (MeasurableEquiv.refl Unit) (c.mark (τ.2.2 i).1))

omit [Fintype X'] [Fintype Y'] [DecidableEq X'] [DecidableEq Y'] [Fintype X] [Fintype Y]
  [DecidableEq X] [DecidableEq Y] [Fintype K] [LinearOrder K] [NeZero R] [NeZero R'] in
theorem E_isRight {N : ℕ} (τ : Shape K N) (y : Fib d.rules c.ι τ) (i : Fin τ.2.1.val) :
    ((c.E τ y).2 i).isRight = (y.2 i).isRight := by
  change (Sum.map id (c.mark _) (y.2 i)).isRight = _
  cases y.2 i <;> rfl

omit [Fintype X'] [Fintype Y'] [DecidableEq X'] [DecidableEq Y'] [Fintype X] [Fintype Y]
  [DecidableEq X] [DecidableEq Y] [Fintype K] [LinearOrder K] [NeZero R] [NeZero R'] in
theorem E_getRight {N : ℕ} (τ : Shape K N) (y : Fib d.rules c.ι τ) (i : Fin τ.2.1.val) :
    ((c.E τ y).2 i).getRight? = (y.2 i).getRight?.map (c.mark (τ.2.2 i).1) := by
  change (Sum.map id (c.mark _) (y.2 i)).getRight? = _
  cases y.2 i <;> rfl

omit [Fintype X'] [Fintype Y'] [DecidableEq X'] [DecidableEq Y'] [Fintype X] [Fintype Y]
  [DecidableEq X] [DecidableEq Y] [Fintype K] [LinearOrder K] [NeZero R] [NeZero R'] in
theorem E_symm_E {N : ℕ} (τ : Shape K N) (y : Fib d.rules c.ι τ) :
    c.symm.E τ (c.E τ y) = y := by
  refine Prod.ext rfl (funext fun i => ?_)
  change Sum.map id (c.mark _).symm (Sum.map id (c.mark _) (y.2 i)) = y.2 i
  rcases y.2 i with u | m
  · rfl
  · exact congrArg Sum.inr ((c.mark _).symm_apply_apply m)

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype X'] [Fintype Y']
  [DecidableEq X'] [DecidableEq Y'] [NeZero R] [NeZero R'] in
theorem mem_retained_E {N : ℕ} (hN : N ≤ d.budget) (hN' : N ≤ d'.budget) (cap : ℕ)
    (τ : Shape K N) (y : Fib d.rules c.ι τ)
    (h : W d.rules c.ι hN τ y ∈ retainedWords d U cap) :
    W d'.rules c.ι' hN' τ (c.E τ y) ∈ retainedWords d' U' cap := by
  have h1 := (c.mem_retained_iff hN cap τ y).1 h
  refine (c.symm.mem_retained_iff hN' cap τ (c.E τ y)).2 ⟨?_, c.HS_transport h1.2⟩
  have hNK : c.symm.NK = c.NK := by
    funext k
    ext l
    exact (c.symm.mem_NK k l).trans (c.mem_NK' k l).symm
  have hb : (fun i => ((c.E τ y).2 i).isRight) = fun i => (y.2 i).isRight :=
    funext fun i => c.E_isRight τ y i
  have h2 : KValid c.NK τ y.1 (fun i => ((c.E τ y).2 i).isRight) := hb.symm ▸ h1.1
  rw [hNK]
  exact h2

include c in
omit [Fintype X'] [Fintype Y'] [DecidableEq X'] [DecidableEq Y'] [Fintype X] [Fintype Y]
  [DecidableEq X] [DecidableEq Y] [LinearOrder K] [NeZero R] [NeZero R'] in
/-- The attempts of a retained history fit the budget of the other step. -/
theorem budget_bound (cap : ℕ) (hcap : cap ≤ d'.cap)
    (hbud : ∀ j, 2 * d'.cap * (neighbours d'.rules j).card ≤ d'.budget)
    {g : d.Word} (hg : g ∈ retainedWords d U cap) : g.1.2.1.val ≤ d'.budget := by
  have hh : g.IsHistory cap := hg.1
  have hS : ∀ j ∈ g.1.1, ∃ k, c.ι k = j := fun j hj => (c.range j).2 fun x hx =>
    hg.2.1 (Finset.mem_biUnion.2 ⟨j, hj, hx⟩)
  obtain ⟨j, hj, hmax⟩ := g.1.failures.exists_max_image
    (fun j => (neighbours d.rules j).card) (failures_nonempty hh)
  have h1 := attempts_le hh hmax
  obtain ⟨k, hk⟩ := hS j (failures_subset hh hj)
  have hN : ∀ l ∈ neighbours d.rules (c.ι k), ∃ s, c.ι s = l := by
    intro l hl
    refine hS l ?_
    rw [hh.2.2.1]
    exact Finset.mem_biUnion.2 ⟨j, hj, hk ▸ hl⟩
  have e := c.neighbours_eq hN
  have hcard : (neighbours d.rules j).card = (neighbours d'.rules (c.ι' k)).card := by
    rw [← hk, e.1, e.2, Finset.card_map, Finset.card_map]
  rw [hcard] at h1
  refine h1.trans (le_trans ?_ (hbud (c.ι' k)))
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (hh.2.2.2.trans hcap))

omit [Fintype X'] [Fintype Y'] [DecidableEq X'] [DecidableEq Y'] [Fintype X] [Fintype Y]
  [DecidableEq X] [DecidableEq Y] [LinearOrder K] [NeZero R] [NeZero R'] in
/-- Every retained word is a word over the common labels. -/
theorem exists_W {N : ℕ} (hN : N ≤ d.budget) (cap : ℕ) {g : d.Word}
    (hg : g ∈ retainedWords d U cap) (hm : g.1.2.1.val ≤ N) :
    ∃ (τ : Shape K N) (y : Fib d.rules c.ι τ), g = W d.rules c.ι hN τ y := by
  have hh : g.IsHistory cap := hg.1
  have hS : ∀ j ∈ g.1.1, ∃ k, c.ι k = j := fun j hj => (c.range j).2 fun x hx =>
    hg.2.1 (Finset.mem_biUnion.2 ⟨j, hj, hx⟩)
  have hlab : ∀ i : Fin g.1.2.1.val, ∃ k, c.ι k = (g.1.2.2 i).1 := by
    intro i
    refine hS _ ?_
    have hi := (hh.1.2.1 i).1
    rw [pending_eq] at hi
    exact pend_subset _ _ _ hi
  choose f hf using hlab
  let τ : Shape K N := (Finset.univ.filter fun k => c.ι k ∈ g.1.1,
    ⟨⟨g.1.2.1.val, Nat.lt_succ_of_le hm⟩, fun i => (f i, (g.1.2.2 i).2)⟩)
  have h1 : τ.1.map c.ι = g.1.1 := by
    ext j
    simp only [τ, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨k, hk, rfl⟩
      exact hk
    · intro hj
      obtain ⟨k, rfl⟩ := hS j hj
      exact ⟨k, hj, rfl⟩
  have h2 : mapShape c.ι hN τ = g.1 := by
    refine Prod.ext h1 (Sigma.ext (Fin.ext rfl) (heq_of_eq (funext fun i => ?_)))
    exact Prod.ext (hf i) rfl
  have key : ∀ (s : Shape J d.budget) (z : (s.1 → ℝ) × Marks d.rules s),
      mapShape c.ι hN τ = s → ∃ y, (⟨s, z⟩ : d.Word) = W d.rules c.ι hN τ y := by
    rintro s z rfl
    refine ⟨(fibEquiv d.rules c.ι hN τ).symm z, ?_⟩
    unfold W
    rw [MeasurableEquiv.apply_symm_apply]
  obtain ⟨y, hy⟩ := key g.1 g.2 h2
  exact ⟨τ, y, hy⟩

/-- The reference measure in the coordinates of a shape. -/
def fibRef {N : ℕ} (rules : J → MoveRule X Y (Site R R) d.block d.obsBlock n) (ι : K ↪ J)
    (τ : Shape K N) : Measure (Fib rules ι τ) :=
  (Measure.pi fun _ : τ.1 => priorityReference).prod
    (Measure.pi fun i : Fin τ.2.1.val =>
      if (τ.2.2 i).2 then (rules (ι (τ.2.2 i).1)).reference.map Sum.inr
      else Measure.dirac (Sum.inl ()))

omit [Fintype X'] [Fintype Y'] [DecidableEq X'] [DecidableEq Y'] [Fintype X] [Fintype Y]
  [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J] [Fintype K] [LinearOrder K]
  [NeZero R] in
private theorem fib_finite {N : ℕ} (rules : J → MoveRule X Y (Site R R) d.block d.obsBlock n)
    (ι : K ↪ J) (hprob : ∀ j, IsProbabilityMeasure (rules j).reference) (τ : Shape K N)
    (i : Fin τ.2.1.val) :
    IsFiniteMeasure (if (τ.2.2 i).2 then (rules (ι (τ.2.2 i).1)).reference.map Sum.inr
      else Measure.dirac (Sum.inl ())) := by
  have := hprob (ι (τ.2.2 i).1)
  split_ifs <;> infer_instance

omit [Fintype X'] [Fintype Y'] [DecidableEq X'] [DecidableEq Y'] [Fintype X] [Fintype Y]
  [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J] [Fintype K] [LinearOrder K]
  [NeZero R] in
theorem fibEquiv_preserving {N : ℕ} (rules : J → MoveRule X Y (Site R R) d.block d.obsBlock n)
    (ι : K ↪ J) (hprob : ∀ j, IsProbabilityMeasure (rules j).reference) {budget : ℕ}
    (hN : N ≤ budget) (τ : Shape K N) :
    MeasurePreserving (fibEquiv rules ι hN τ) (fibRef rules ι τ)
      ((Measure.pi fun _ : (mapShape ι hN τ).1 => priorityReference).prod
        (Measure.pi (markReference (rules := rules) (mapShape ι hN τ)))) := by
  have := fib_finite rules ι hprob τ
  have h1 := measurePreserving_piCongrLeft
    (α := fun _ : τ.1.map ι => ℝ) (fun _ => priorityReference) (labelEquiv ι τ.1)
  exact h1.prod (MeasurePreserving.id (Measure.pi fun i : Fin τ.2.1.val =>
    if (τ.2.2 i).2 then (rules (ι (τ.2.2 i).1)).reference.map Sum.inr
    else Measure.dirac (Sum.inl ())))

omit [Fintype X'] [Fintype Y'] [DecidableEq X'] [DecidableEq Y'] [Fintype X] [Fintype Y]
  [DecidableEq X] [DecidableEq Y] [Fintype K] [LinearOrder K] [NeZero R] [NeZero R'] in
theorem E_preserving (hprob : ∀ j, IsProbabilityMeasure (d.rules j).reference)
    (hprob' : ∀ j, IsProbabilityMeasure (d'.rules j).reference) {N : ℕ} (τ : Shape K N) :
    MeasurePreserving (c.E τ) (fibRef d.rules c.ι τ) (fibRef d'.rules c.ι' τ) := by
  have := fib_finite d.rules c.ι hprob τ
  have := fib_finite d'.rules c.ι' hprob' τ
  refine (MeasurePreserving.id _).prod (measurePreserving_pi _ _ fun i => ?_)
  have hm : Measurable (Sum.map id (c.mark (τ.2.2 i).1) :
      Unit ⊕ (d.rules (c.ι (τ.2.2 i).1)).Mark → Unit ⊕ (d'.rules (c.ι' (τ.2.2 i).1)).Mark) :=
    (MeasurableEquiv.sumCongr (MeasurableEquiv.refl Unit) (c.mark (τ.2.2 i).1)).measurable
  refine ⟨hm, ?_⟩
  change Measure.map (Sum.map id (c.mark (τ.2.2 i).1)) _ = _
  split_ifs
  · rw [Measure.map_map hm measurable_inr, ← (c.markPres (τ.2.2 i).1).map_eq,
      Measure.map_map measurable_inr (c.mark _).measurable]
    rfl
  · rw [Measure.map_dirac' hm]
    rfl

/-- The retained words of the two steps correspond, with their reference measure. -/
theorem words_transport (hprob : ∀ j, IsProbabilityMeasure (d.rules j).reference)
    (hprob' : ∀ j, IsProbabilityMeasure (d'.rules j).reference) (cap : ℕ)
    (hcap : cap ≤ d.cap) (hcap' : cap ≤ d'.cap)
    (hbud : ∀ j, 2 * d.cap * (neighbours d.rules j).card ≤ d.budget)
    (hbud' : ∀ j, 2 * d'.cap * (neighbours d'.rules j).card ≤ d'.budget) :
    ∃ e : retainedWords d U cap ≃ᵐ retainedWords d' U' cap,
      MeasurePreserving e
        ((wordReference (rules := d.rules) (budget := d.budget)).comap Subtype.val)
        ((wordReference (rules := d'.rules) (budget := d'.budget)).comap Subtype.val) ∧
      ∀ g, ∃ (N : ℕ) (hN : N ≤ d.budget) (hN' : N ≤ d'.budget) (τ : Shape K N)
        (y : Fib d.rules c.ι τ),
        g.val = W d.rules c.ι hN τ y ∧ (e g).val = W d'.rules c.ι' hN' τ (c.E τ y) := by
  have hN : min d.budget d'.budget ≤ d.budget := min_le_left _ _
  have hN' : min d.budget d'.budget ≤ d'.budget := min_le_right _ _
  have cov : ∀ g ∈ retainedWords d U cap,
      ∃ (τ : Shape K (min d.budget d'.budget)) (y : Fib d.rules c.ι τ),
        g = W d.rules c.ι hN τ y := fun g hg =>
    c.exists_W hN cap hg (le_min (Nat.le_of_lt_succ g.1.2.1.isLt)
      (c.budget_bound cap hcap' hbud' hg))
  have cov' : ∀ g ∈ retainedWords d' U' cap,
      ∃ (τ : Shape K (min d.budget d'.budget)) (y : Fib d'.rules c.ι' τ),
        g = W d'.rules c.ι' hN' τ y := fun g hg =>
    c.symm.exists_W hN' cap hg (le_min (c.symm.budget_bound cap hcap hbud hg)
      (Nat.le_of_lt_succ g.1.2.1.isLt))
  let e : ∀ τ : Shape K (min d.budget d'.budget),
      (((mapShape c.ι hN τ).1 → ℝ) × Marks d.rules (mapShape c.ι hN τ)) ≃ᵐ
        (((mapShape c.ι' hN' τ).1 → ℝ) × Marks d'.rules (mapShape c.ι' hN' τ)) := fun τ =>
    ((fibEquiv d.rules c.ι hN τ).symm.trans (c.E τ)).trans (fibEquiv d'.rules c.ι' hN' τ)
  have eW : ∀ τ y, e τ (fibEquiv d.rules c.ι hN τ y) =
      fibEquiv d'.rules c.ι' hN' τ (c.E τ y) := by
    intro τ y
    change fibEquiv d'.rules c.ι' hN' τ (c.E τ ((fibEquiv d.rules c.ι hN τ).symm
      (fibEquiv d.rules c.ι hN τ y))) = _
    rw [MeasurableEquiv.symm_apply_apply]
  obtain ⟨f, hf, hfe⟩ := sigma_transport
    (Φ := fun s : Shape J d.budget => (s.1 → ℝ) × Marks d.rules s)
    (Φ' := fun s : Shape J' d'.budget => (s.1 → ℝ) × Marks d'.rules s)
    (mapShape_injective (ι := c.ι) hN) (mapShape_injective (ι := c.ι') hN')
    (fun s => (Measure.pi fun _ : s.1 => priorityReference).prod
      (Measure.pi (markReference (rules := d.rules) s)))
    (fun s => (Measure.pi fun _ : s.1 => priorityReference).prod
      (Measure.pi (markReference (rules := d'.rules) s)))
    (measurableSet_retainedWords d U cap) (measurableSet_retainedWords d' U' cap) e
    (fun τ => by
      have h1 := fibEquiv_preserving d.rules c.ι hprob hN τ
      have h2 := fibEquiv_preserving d'.rules c.ι' hprob' hN' τ
      exact ((h1.symm _).trans (c.E_preserving hprob hprob' τ)).trans h2)
    (fun x hx => by
      obtain ⟨τ, y, rfl⟩ := cov x hx
      exact ⟨τ, _, rfl⟩)
    (fun x hx => by
      obtain ⟨τ, y, rfl⟩ := cov' x hx
      exact ⟨τ, _, rfl⟩)
    (fun τ z => by
      obtain ⟨y, rfl⟩ := (fibEquiv d.rules c.ι hN τ).surjective z
      rw [eW]
      refine ⟨c.mem_retained_E hN hN' cap τ y, fun h => ?_⟩
      have := c.symm.mem_retained_E hN' hN cap τ (c.E τ y) h
      rw [c.E_symm_E] at this
      exact this)
  refine ⟨f, hf, fun g => ?_⟩
  obtain ⟨g, hg⟩ := g
  obtain ⟨τ, y, rfl⟩ := cov g hg
  refine ⟨_, hN, hN', τ, y, rfl, ?_⟩
  refine (hfe τ (fibEquiv d.rules c.ι hN τ y) hg).trans ?_
  rw [eW]
  rfl

end Corr
end
end SigmaModel.HistoryRetainedMatch
