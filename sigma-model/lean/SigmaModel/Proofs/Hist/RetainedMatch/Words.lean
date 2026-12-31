module

public import SigmaModel.Proofs.Hist.RetainedMatch.Labels
public import SigmaModel.Proofs.Hist.RetainedMatch.SigmaTransport
public import SigmaModel.Proofs.Hist.InverseExists.Measurable
public import SigmaModel.Defs.Hist.Match
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# HistoryRetainedMatch: transport of retained words (P2:L2176–2179)

Two grids are related on their retained neighbourhoods by a common set `K` of
labels, with the same adjacency and measure preserving equivalences of the mark
spaces. Retained words are words over `K`, and their transport preserves the
reference measure.
-/

@[expose] public section

open MeasureTheory SigmaModel.Compact SigmaModel.HistoryInverseExists

namespace SigmaModel.HistoryRetainedMatch

open Hist Function

noncomputable section

section Place

variable {X Y B J K : Type} [Fintype B] [DecidableEq B] [Fintype J] [LinearOrder J]
  [LinearOrder K] {n : ℕ} {block : X → B} {obsBlock : Y → B}
  {rules : J → MoveRule X Y B block obsBlock n} {budget N : ℕ} {ι : K ↪ J}

/-- A shape over the common labels, placed on a grid. -/
def mapShape (ι : K ↪ J) (hN : N ≤ budget) (τ : Shape K N) : Shape J budget :=
  (τ.1.map ι, ⟨⟨τ.2.1.val, by omega⟩, fun i => (ι (τ.2.2 i).1, (τ.2.2 i).2)⟩)

omit [Fintype J] [LinearOrder J] [LinearOrder K] in
theorem mapShape_injective (hN : N ≤ budget) : Injective (mapShape ι hN) := by
  rintro ⟨S, m, f⟩ ⟨S', m', f'⟩ h
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  obtain rfl := Finset.map_injective ι h1
  obtain ⟨h3, h4⟩ := Sigma.mk.inj_iff.1 h2
  obtain rfl : m = m' := Fin.ext (Fin.val_eq_of_eq h3 :)
  have h5 := eq_of_heq h4
  have : f = f' := by
    funext i
    have := Prod.mk.inj (congrFun h5 i)
    exact Prod.ext (ι.injective this.1) this.2
  rw [this]

/-- The label set and its image. -/
def labelEquiv (ι : K ↪ J) (S : Finset K) : S ≃ S.map ι :=
  Equiv.ofBijective (fun k => ⟨ι k.val, Finset.mem_map_of_mem ι k.2⟩)
    ⟨fun _ _ h => Subtype.ext (ι.injective (congrArg Subtype.val h :)),
      fun ⟨_, hj⟩ => by
        obtain ⟨k, hk, e⟩ := Finset.mem_map.1 hj
        exact ⟨⟨k, hk⟩, Subtype.ext e⟩⟩

/-- Priorities and marks of a word of shape `τ`. -/
abbrev Fib (rules : J → MoveRule X Y B block obsBlock n) (ι : K ↪ J) (τ : Shape K N) :=
  (τ.1 → ℝ) × ((i : Fin τ.2.1.val) → Unit ⊕ (rules (ι (τ.2.2 i).1)).Mark)

/-- The coordinates of a word over the common labels. -/
def fibEquiv (rules : J → MoveRule X Y B block obsBlock n) (ι : K ↪ J) (hN : N ≤ budget)
    (τ : Shape K N) :
    Fib rules ι τ ≃ᵐ
      (((mapShape ι hN τ).1 → ℝ) × Marks rules (mapShape ι hN τ)) :=
  MeasurableEquiv.prodCongr
    (MeasurableEquiv.piCongrLeft (fun _ : τ.1.map ι => ℝ) (labelEquiv ι τ.1))
    (MeasurableEquiv.refl _)

/-- The word on the grid. -/
def W (rules : J → MoveRule X Y B block obsBlock n) (ι : K ↪ J) (hN : N ≤ budget)
    (τ : Shape K N) (y : Fib rules ι τ) : Word rules (budget := budget) :=
  ⟨mapShape ι hN τ, fibEquiv rules ι hN τ y⟩

omit [Fintype B] [Fintype J] [LinearOrder K] in
theorem priority_W (hN : N ≤ budget) (τ : Shape K N) (y : Fib rules ι τ) (k : K)
    (hk : k ∈ τ.1) : (W rules ι hN τ y).priority (ι k) = y.1 ⟨k, hk⟩ := by
  have h : ι k ∈ (W rules ι hN τ y).1.1 := Finset.mem_map_of_mem ι hk
  unfold Word.priority
  rw [dite_eq_left h]
  exact MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : τ.1.map ι => ℝ)
    (e := labelEquiv ι τ.1) (x := y.1) ⟨k, hk⟩

omit [Fintype B] [Fintype J] in
theorem failures_W (hN : N ≤ budget) (τ : Shape K N) (y : Fib rules ι τ) :
    (W rules ι hN τ y).1.failures = τ.failures.map ι := by
  unfold Shape.failures
  rw [Finset.map_eq_image, Finset.image_image]
  rfl

omit [Fintype B] [Fintype J] [LinearOrder J] [LinearOrder K] in
theorem flags_W (hN : N ≤ budget) (τ : Shape K N) (y : Fib rules ι τ) :
    flags (W rules ι hN τ y) =
      (List.ofFn fun i => ((τ.2.2 i).1, (y.2 i).isRight)).map fun a => (ι a.1, a.2) := by
  rw [List.map_ofFn]
  rfl

/-- The conditions on priorities and attempts, on the common labels. -/
def KValid (NK : K → Finset K) (τ : Shape K N) (t : τ.1 → ℝ) (b : Fin τ.2.1.val → Bool) :
    Prop :=
  (∀ k, 0 ≤ t k ∧ t k ≤ 1) ∧ (∀ k l, k ≠ l → t k ≠ t l) ∧
  (∀ i : Fin τ.2.1.val,
    let P := pend NK τ.1 ((List.ofFn fun i => ((τ.2.2 i).1, b i)).take i.val)
    (τ.2.2 i).1 ∈ P ∧ b i = (τ.2.2 i).2 ∧
      ∀ k ∈ P, k ≠ (τ.2.2 i).1 → ∀ (ha : (τ.2.2 i).1 ∈ τ.1) (hk : k ∈ τ.1),
        t ⟨_, ha⟩ < t ⟨k, hk⟩) ∧
  pend NK τ.1 (List.ofFn fun i => ((τ.2.2 i).1, b i)) = ∅

omit [Fintype B] in
theorem valid_W (hN : N ≤ budget) (τ : Shape K N) (y : Fib rules ι τ) (NK : K → Finset K)
    (hNK : ∀ k l, l ∈ NK k ↔ ι l ∈ neighbours rules (ι k)) :
    (W rules ι hN τ y).Valid ∧
        (∀ j ∈ (W rules ι hN τ y).1.1, ∀ k ∈ (W rules ι hN τ y).1.1, j ≠ k →
          (W rules ι hN τ y).priority j ≠ (W rules ι hN τ y).priority k) ↔
      KValid NK τ y.1 (fun i => (y.2 i).isRight) := by
  set g := W rules ι hN τ y with hg
  set l := List.ofFn fun i => ((τ.2.2 i).1, (y.2 i).isRight) with hl
  have hS : g.1.1 = τ.1.map ι := rfl
  have hp : ∀ k (hk : k ∈ τ.1), g.priority (ι k) = y.1 ⟨k, hk⟩ := priority_W hN τ y
  have hpend : ∀ i, g.pending i = (pend NK τ.1 (l.take i)).map ι := by
    intro i
    rw [pending_eq, hg, flags_W, ← List.map_take, hS]
    exact pend_map ι _ NK hNK _ _
  have hlen : l.length = τ.2.1.val := List.length_ofFn
  have hend : g.pending g.1.2.1.val = ∅ ↔ pend NK τ.1 l = ∅ := by
    have e : g.1.2.1.val = l.length := hlen.symm
    rw [hpend, e, List.take_length, Finset.map_eq_empty]
  have hatt : ∀ i : Fin τ.2.1.val, (g.attempt i).1 = ι (τ.2.2 i).1 := fun _ => rfl
  have hsome : ∀ i : Fin τ.2.1.val, (g.attempt i).2.isSome = (y.2 i).isRight := fun i => by
    change (y.2 i).getRight?.isSome = _
    rw [isSome_getRight_eq]
  have hflag : ∀ i : Fin τ.2.1.val, (g.1.2.2 i).2 = (τ.2.2 i).2 := fun _ => rfl
  have hsub : ∀ i, pend NK τ.1 (l.take i) ⊆ τ.1 := fun i => pend_subset _ _ _
  have hinj : (∀ j ∈ g.1.1, ∀ k ∈ g.1.1, j ≠ k → g.priority j ≠ g.priority k) ↔
      ∀ k k' : τ.1, k ≠ k' → y.1 k ≠ y.1 k' := by
    constructor
    · intro h a b hab
      have := h (ι a.1) (Finset.mem_map_of_mem ι a.2) (ι b.1) (Finset.mem_map_of_mem ι b.2)
        (fun e => hab (Subtype.ext (ι.injective e)))
      rwa [hp a.1 a.2, hp b.1 b.2] at this
    · intro h j hj k hk hjk
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hj
      obtain ⟨b, hb, rfl⟩ := Finset.mem_map.1 hk
      rw [hp a ha, hp b hb]
      exact h _ _ fun e => hjk (congrArg ι (congrArg Subtype.val e))
  have hbd : (∀ j ∈ g.1.1, 0 ≤ g.priority j ∧ g.priority j ≤ 1) ↔
      ∀ k : τ.1, 0 ≤ y.1 k ∧ y.1 k ≤ 1 := by
    rw [hS, Finset.forall_mem_map]
    exact ⟨fun h k => hp k.1 k.2 ▸ h k.1 k.2, fun h k hk => (hp k hk).symm ▸ h ⟨k, hk⟩⟩
  unfold Word.Valid KValid
  rw [hinj, hbd, hend]
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, h4⟩
    refine ⟨h1, h4, fun i => ?_, h3⟩
    have hi := h2 i
    simp only [hatt, hsome, hflag, hpend, Finset.mem_map' ι, Finset.forall_mem_map] at hi
    refine ⟨hi.1, hi.2.1, fun k hk hne ha hk' => ?_⟩
    have := hi.2.2 k hk
    rw [hp _ ha, hp _ hk'] at this
    rcases this with h | h
    · exact h
    · exact absurd h.1 (h4 _ _ fun e => hne (congrArg Subtype.val e).symm)
  · rintro ⟨h1, h4, h2, h3⟩
    refine ⟨⟨h1, fun (i : Fin τ.2.1.val) => ?_, h3⟩, h4⟩
    have hi := h2 i
    simp only [hatt, hsome, hflag, hpend, Finset.mem_map' ι, Finset.forall_mem_map]
    refine ⟨hi.1, hi.2.1, fun k hk => ?_⟩
    have ha := hsub _ hi.1
    have hk' := hsub _ hk
    rw [hp _ ha, hp _ hk']
    by_cases e : k = (τ.2.2 i).1
    · subst e
      exact Or.inr ⟨rfl, le_rfl⟩
    · exact Or.inl (hi.2.2 k hk e ha hk')

end Place

section Meas

variable {X Y B J : Type} [Fintype B] [DecidableEq B] [Fintype J] [LinearOrder J] {n : ℕ}
  {block : X → B} {obsBlock : Y → B} {rules : J → MoveRule X Y B block obsBlock n}
  {budget : ℕ}

omit [Fintype B] in
/-- The histories with distinct priorities form a measurable set. -/
theorem measurableSet_history (cap : ℕ) :
    MeasurableSet {g : Word rules (budget := budget) | g.IsHistory cap ∧
      ∀ j ∈ g.1.1, ∀ k ∈ g.1.1, j ≠ k → g.priority j ≠ g.priority k} := by
  refine measurableSet_of_fibres fun s => ?_
  let p : (s.1 → ℝ) × Marks rules s → J → ℝ := fun x j => Word.priority ⟨s, x⟩ j
  have hp : ∀ j, Measurable fun x => p x j := by
    intro j
    by_cases h : j ∈ s.1
    · have e : (fun x : (s.1 → ℝ) × Marks rules s => p x j) = fun x => x.1 ⟨j, h⟩ :=
        funext fun x => dite_eq_left h
      rw [e]
      exact (measurable_pi_apply (X := fun _ : s.1 => ℝ) ⟨j, h⟩).comp measurable_fst
    · have e : (fun x : (s.1 → ℝ) × Marks rules s => p x j) = fun _ => 0 :=
        funext fun x => dite_eq_right h
      rw [e]
      exact measurable_const
  let flag : (s.1 → ℝ) × Marks rules s → Fin s.2.1.val → Bool := fun x i => (x.2 i).isRight
  have hflag : Measurable flag := by
    refine Measurable.of_eval fun i => ?_
    have h : Measurable (Sum.isRight : Unit ⊕ (rules (s.2.2 i).1).Mark → Bool) := by
      have e : (Sum.isRight : Unit ⊕ (rules (s.2.2 i).1).Mark → Bool) =
          Sum.elim (fun _ => false) (fun _ => true) := by
        funext u
        cases u <;> rfl
      rw [e]
      exact measurable_fun_sum measurable_const measurable_const
    exact h.comp ((measurable_pi_apply (X := fun i => Unit ⊕ (rules (s.2.2 i).1).Mark) i).comp
      measurable_snd)
  let P : (Fin s.2.1.val → Bool) → ℕ → Finset J := fun b i =>
    pend (neighbours rules) s.1 ((List.ofFn fun i => ((s.2.2 i).1, b i)).take i)
  let Q : (Fin s.2.1.val → Bool) → Set ((s.1 → ℝ) × Marks rules s) := fun b =>
    (⋂ j ∈ s.1, {x | 0 ≤ p x j} ∩ {x | p x j ≤ 1}) ∩
    (⋂ i : Fin s.2.1.val,
      {_x | (s.2.2 i).1 ∈ P b i.val ∧ b i = (s.2.2 i).2} ∩
      ⋂ k ∈ P b i.val, {x | p x (s.2.2 i).1 < p x k} ∪
        ({x | p x (s.2.2 i).1 = p x k} ∩ {_x | (s.2.2 i).1 ≤ k})) ∩
    {_x | P b s.2.1.val = ∅ ∧ connected rules s.failures ∧
      s.1 = Hist.neighbourhood rules s.failures ∧ s.count ≤ cap} ∩
    ⋂ j ∈ s.1, ⋂ k ∈ s.1, ⋂ (_ : j ≠ k), {x | p x j = p x k}ᶜ
  have hQ : ∀ b, MeasurableSet (Q b) := by
    intro b
    refine (((?_ : MeasurableSet _).inter ?_).inter (MeasurableSet.const _)).inter ?_
    · refine Finset.measurableSet_biInter _ fun j _ => ?_
      exact (measurableSet_le measurable_const (hp j)).inter
        (measurableSet_le (hp j) measurable_const)
    · refine MeasurableSet.iInter fun i => (MeasurableSet.const _).inter ?_
      refine Finset.measurableSet_biInter _ fun k _ => ?_
      exact (measurableSet_lt (hp _) (hp _)).union
        ((measurableSet_eq_fun (hp _) (hp _)).inter (MeasurableSet.const _))
    · refine Finset.measurableSet_biInter _ fun j _ => Finset.measurableSet_biInter _
        fun k _ => MeasurableSet.iInter fun _ => ?_
      exact (measurableSet_eq_fun (hp _) (hp _)).compl
  have key : (Sigma.mk s ⁻¹' {g : Word rules (budget := budget) | g.IsHistory cap ∧
      ∀ j ∈ g.1.1, ∀ k ∈ g.1.1, j ≠ k → g.priority j ≠ g.priority k}) =
      ⋃ b, flag ⁻¹' {b} ∩ Q b := by
    ext x
    have hpend : ∀ i, Word.pending (⟨s, x⟩ : Word rules (budget := budget)) i =
        P (flag x) i := fun i => pending_eq _ i
    have hsome : ∀ i : Fin s.2.1.val,
        (Word.attempt (⟨s, x⟩ : Word rules (budget := budget)) i).2.isSome = flag x i :=
      fun i => isSome_getRight_eq (x.2 i)
    have hx : x ∈ (⋃ b, flag ⁻¹' {b} ∩ Q b) ↔ x ∈ Q (flag x) := by
      rw [Set.mem_iUnion]
      exact ⟨fun ⟨b, hb, h⟩ => (show flag x = b from hb) ▸ h, fun h => ⟨_, rfl, h⟩⟩
    rw [hx]
    change (Word.IsHistory cap (⟨s, x⟩ : Word rules (budget := budget)) ∧
      ∀ j ∈ s.1, ∀ k ∈ s.1, j ≠ k → p x j ≠ p x k) ↔ _
    unfold Word.IsHistory Word.Valid
    simp only [hpend, hsome]
    simp only [Q, Set.mem_inter_iff, Set.mem_iInter]
    constructor
    · rintro ⟨⟨⟨h1, h2, h3⟩, h4, h5, h6⟩, h7⟩
      exact ⟨⟨⟨fun j hj => h1 j hj, fun i => ⟨⟨(h2 i).1, (h2 i).2.1⟩,
        fun k hk => (h2 i).2.2 k hk⟩⟩, h3, h4, h5, h6⟩, fun j hj k hk h => h7 j hj k hk h⟩
    · rintro ⟨⟨⟨h1, h2⟩, h3, h4, h5, h6⟩, h7⟩
      exact ⟨⟨⟨fun j hj => h1 j hj, fun i => ⟨(h2 i).1.1, (h2 i).1.2,
        fun k hk => (h2 i).2 k hk⟩, h3⟩, h4, h5, h6⟩, fun j hj k hk h => h7 j hj k hk h⟩
  rw [key]
  exact MeasurableSet.iUnion fun b => (hflag (measurableSet_singleton b)).inter (hQ b)

omit [Fintype B] in
theorem measurableSet_retainedWords {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X]
    [DecidableEq Y] [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
    (d : StepData X Y (Site R R) J n) (U : Finset (Site R R)) (cap : ℕ) :
    MeasurableSet (retainedWords d U cap) := by
  have h : retainedWords d U cap = {g : d.Word | g.IsHistory cap ∧
      ∀ j ∈ g.1.1, ∀ k ∈ g.1.1, j ≠ k → g.priority j ≠ g.priority k} ∩
      {g | g.1.1.biUnion (fun j => (d.rules j).patch) ⊆ U} := by
    ext g
    exact ⟨fun h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩, fun h => ⟨h.1.1, h.2, h.1.2⟩⟩
  rw [h]
  exact (measurableSet_history cap).inter
    (measurableSet_shape fun s => s.1.biUnion (fun j => (d.rules j).patch) ⊆ U)

end Meas

end
end SigmaModel.HistoryRetainedMatch
