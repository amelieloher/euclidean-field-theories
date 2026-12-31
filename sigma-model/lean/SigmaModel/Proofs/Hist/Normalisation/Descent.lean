module

public import SigmaModel.Defs.Moves.Rules
public import SigmaModel.Proofs.Hist.Normalisation.Words

/-!
# Energy descent along the inverse words of a compatible collection

For HistoryNormalisation (P2:L1847–1857, L1876–1878). Undoing supported failed moves
does not lower the energy, also for several histories with disjoint label sets.
-/

public section

open SigmaModel.Compact SigmaModel.Hist

namespace SigmaModel.HistoryNormalisation

variable {X Y B J : Type} [DecidableEq B] [Fintype J] [LinearOrder J] {n : ℕ}
  {block : X → B} {obsBlock : Y → B}
  {rules : J → MoveRule X Y B block obsBlock n} {budget : ℕ}

/-- Two states agree on the sites of the given blocks. -/
@[expose] def AgreeOn (block : X → B) (obsBlock : Y → B) (S : Finset B)
    (r r' : State X Y n) : Prop :=
  (∀ x, block x ∈ S → r.1 x = r'.1 x) ∧ ∀ y, obsBlock y ∈ S → r.2 y = r'.2 y

/-- The state after undoing a list of attempts, the last attempt first. -/
@[expose] def unwind (l : List (Attempt rules)) (z : State X Y n) : State X Y n :=
  l.foldr (fun a w => (attemptMap a).symm w) z

/-- Every failed attempt of the list has a positive failure density at the reconstructed state. -/
@[expose] def Backed (l : List (Attempt rules)) (z : State X Y n) : Prop :=
  ∀ (a : Attempt rules) (t : List (Attempt rules)), a :: t <:+ l →
    ∀ m : (rules a.1).Mark, a.2 = some m → 0 < (rules a.1).fail (unwind (a :: t) z, m)

omit [Fintype J] [LinearOrder J] in
theorem agreeOn_attempt (hb : ∀ j, (rules j).BlockMaps) {S : Finset B}
    {r r' : State X Y n} (a : Attempt rules) (h : AgreeOn block obsBlock S r r') :
    AgreeOn block obsBlock S ((attemptMap a).symm r) ((attemptMap a).symm r') := by
  obtain ⟨j, o⟩ := a
  cases o with
  | none => exact h
  | some m =>
    have key : ∀ o ∈ S, (∀ x, block x = o → (((rules j).map m).symm r).1 x =
          (((rules j).map m).symm r').1 x) ∧
        ∀ y, obsBlock y = o → (((rules j).map m).symm r).2 y =
          (((rules j).map m).symm r').2 y := fun o ho =>
      (hb j m).2 o r r' (fun x hx => h.1 x (hx ▸ ho)) (fun y hy => h.2 y (hy ▸ ho))
    exact ⟨fun x hx => (key _ hx).1 x rfl, fun y hy => (key _ hy).2 y rfl⟩

omit [Fintype J] [LinearOrder J] in
theorem agreeOn_unwind (hb : ∀ j, (rules j).BlockMaps) {S : Finset B}
    {r r' : State X Y n} (l : List (Attempt rules)) (h : AgreeOn block obsBlock S r r') :
    AgreeOn block obsBlock S (unwind l r) (unwind l r') := by
  induction l with
  | nil => exact h
  | cons a l ih => exact agreeOn_attempt hb a ih

omit [Fintype J] [LinearOrder J] in
theorem backed_transport (hl : ∀ j, (rules j).Local) (hb : ∀ j, (rules j).BlockMaps)
    {S : Finset B} {r r' : State X Y n} {l : List (Attempt rules)}
    (hS : ∀ a ∈ l, (rules a.1).patch ⊆ S) (h : AgreeOn block obsBlock S r r')
    (hr : Backed l r) : Backed l r' := by
  intro a t ht m hm
  have ha := agreeOn_unwind hb (a :: t) h
  have hp : (rules a.1).patch ⊆ S := hS a (ht.subset (List.mem_cons_self ..))
  have he := ((hl a.1).2.2.2 _ _ (fun x hx => ha.1 x (hp hx))
    (fun y hy => ha.2 y (hp hy))).2.1 m
  exact he ▸ hr a t ht m hm

omit [Fintype J] [LinearOrder J] in
theorem unwind_descent {A : State X Y n → ℝ} {D : Set (State X Y n)} {c₀ : ℝ} (hc : 0 ≤ c₀)
    (hd : ∀ j, (rules j).Descends A D c₀) {l : List (Attempt rules)} {z : State X Y n}
    (hz : z ∈ D) (h : Backed l z) : unwind l z ∈ D ∧ A z ≤ A (unwind l z) := by
  induction l with
  | nil => exact ⟨hz, le_rfl⟩
  | cons a l ih =>
    have ht : Backed l z := fun b t hbt => h b t (hbt.trans (List.suffix_cons a l))
    obtain ⟨hD, hA⟩ := ih ht
    have hhead := h a l (List.suffix_refl _)
    obtain ⟨j, o⟩ := a
    cases o with
    | none => exact ⟨hD, hA⟩
    | some m =>
      have hs : (unwind (⟨j, some m⟩ :: l) z, m) ∈ (rules j).support :=
        subset_closure (hhead m rfl)
      have hmap : (rules j).map m (unwind (⟨j, some m⟩ :: l) z) = unwind l z :=
        ((rules j).map m).apply_symm_apply _
      obtain ⟨h1, _, h3⟩ := hd j _ m hs (Or.inr (hmap ▸ hD))
      rw [hmap] at h3
      exact ⟨h1, by linarith⟩

theorem pending_subset (g : Word rules (budget := budget)) (k : ℕ) : g.pending k ⊆ g.1.1 := by
  unfold Word.pending
  suffices H : ∀ (l : List (Attempt rules)) (A : Finset J), A ⊆ g.1.1 →
      l.foldl (fun A a => match a.2 with
        | none => A.erase a.1
        | some _ => A ∪ (neighbours rules a.1 ∩ g.1.1)) A ⊆ g.1.1 from
    H _ _ subset_rfl
  intro l
  induction l with
  | nil => exact fun A h => h
  | cons a l ih =>
    intro A h
    refine ih _ ?_
    obtain ⟨j, o⟩ := a
    cases o with
    | none => exact (Finset.erase_subset _ _).trans h
    | some m => exact Finset.union_subset h Finset.inter_subset_right

theorem label_mem (g : Word rules (budget := budget)) (hg : g.Valid) :
    ∀ a ∈ g.attempts, a.1 ∈ g.1.1 := by
  intro a ha
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 ha
  exact pending_subset g _ (hg.2.1 i).1

theorem mem_failures (g : Word rules (budget := budget)) (hg : g.Valid) :
    ∀ a ∈ g.attempts, a.2.isSome → a.1 ∈ g.1.failures := by
  intro a ha hs
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 ha
  have h := (hg.2.1 i).2.1
  rw [hs] at h
  exact Finset.mem_image.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, h.symm⟩, rfl⟩

/-- A failed attempt of a complete word is never the last attempt of its label. -/
theorem exists_later (g : Word rules (budget := budget)) (hg : g.Valid)
    (i : Fin g.1.2.1.val) (hs : (g.attempt i).2.isSome) :
    ∃ j : Fin g.1.2.1.val, i < j ∧ (g.attempt j).1 = (g.attempt i).1 := by
  by_contra hne
  let f : Finset J → Attempt rules → Finset J := fun A a => match a.2 with
    | none => A.erase a.1
    | some _ => A ∪ (neighbours rules a.1 ∩ g.1.1)
  have hlen : g.attempts.length = g.1.2.1.val := List.length_ofFn
  have hi : i.val < g.attempts.length := by omega
  have hget : g.attempts[i.val] = g.attempt i := List.getElem_ofFn _
  have hmem : (g.attempt i).1 ∈ g.pending (i.val + 1) := by
    have h1 : g.pending (i.val + 1) = f (g.pending i.val) (g.attempt i) := by
      change (g.attempts.take (i.val + 1)).foldl f g.1.1 =
        f ((g.attempts.take i.val).foldl f g.1.1) (g.attempt i)
      rw [List.take_succ_eq_append_getElem hi, List.foldl_append, List.foldl_cons,
        List.foldl_nil, hget]
    have h2 : (g.attempt i).1 ∈ g.1.1 := pending_subset g _ (hg.2.1 i).1
    obtain ⟨m, hm⟩ := Option.isSome_iff_exists.1 hs
    rw [h1]
    simp only [f, hm]
    exact Finset.mem_union_right _ (Finset.mem_inter.2
      ⟨Finset.mem_insert_self _ _, h2⟩)
  have hkeep : ∀ (l : List (Attempt rules)) (A : Finset J), (g.attempt i).1 ∈ A →
      (∀ a ∈ l, a.1 ≠ (g.attempt i).1) → (g.attempt i).1 ∈ l.foldl f A := by
    intro l
    induction l with
    | nil => exact fun A h _ => h
    | cons a l ih =>
      intro A hA hl
      refine ih _ ?_ fun b hb => hl b (List.mem_cons_of_mem _ hb)
      have ha := hl a (List.mem_cons_self ..)
      obtain ⟨j, o⟩ := a
      cases o with
      | none => exact Finset.mem_erase.2 ⟨ha.symm, hA⟩
      | some m => exact Finset.mem_union_left _ hA
  have hend : g.pending g.1.2.1.val =
      (g.attempts.drop (i.val + 1)).foldl f (g.pending (i.val + 1)) := by
    change (g.attempts.take g.1.2.1.val).foldl f g.1.1 =
      (g.attempts.drop (i.val + 1)).foldl f ((g.attempts.take (i.val + 1)).foldl f g.1.1)
    rw [← List.foldl_append, List.take_append_drop, List.take_of_length_le hlen.le]
  have h := hkeep (g.attempts.drop (i.val + 1)) _ hmem fun a ha he => by
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 ha
    rw [List.length_drop] at hk
    have hk' : i.val + 1 + k < g.1.2.1.val := by omega
    rw [List.getElem_drop] at he
    have e : getElem g.attempts (i.val + 1 + k) (by omega) = g.attempt ⟨i.val + 1 + k, hk'⟩ :=
      List.getElem_ofFn _
    rw [e] at he
    exact hne ⟨⟨_, hk'⟩, Fin.lt_def.2 (by simp only; omega), he⟩
  rw [← hend, hg.2.2] at h
  exact Finset.notMem_empty _ h

/-- A history leaves the sites of a compatible history unchanged. -/
theorem agreeOn_compatible (hl : ∀ j, (rules j).Local) {g h : Word rules (budget := budget)}
    (hv : h.Valid) (hh : h.1.1 = neighbourhood rules h.1.failures) (hc : h.compatible g)
    (z : State X Y n) : AgreeOn block obsBlock g.sites (h.undo z) z := by
  have hu : h.undo z = unwind h.attempts z := by
    rw [Word.undo, List.foldl_reverse]
    rfl
  rw [hu]
  have H : ∀ l : List (Attempt rules), (∀ a ∈ l, a.2.isSome → a.1 ∈ h.1.failures) →
      AgreeOn block obsBlock g.sites (unwind l z) z := by
    intro l
    induction l with
    | nil => exact fun _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    | cons a l ih =>
      intro hf
      have ht := ih fun b hb => hf b (List.mem_cons_of_mem _ hb)
      have ha := hf a (List.mem_cons_self ..)
      obtain ⟨j, o⟩ := a
      cases o with
      | none => exact ht
      | some m =>
        have hj : j ∈ h.1.failures := ha rfl
        have hdis : ∀ x ∈ g.sites, x ∉ (rules j).moving := by
          intro x hx hxm
          obtain ⟨k, hk, hxk⟩ := Finset.mem_biUnion.1 hx
          have hxj : x ∈ (rules j).patch := (hl j).1 hxm
          have hkj : k ∈ neighbours rules j := by
            have hadj : adjacent rules j k :=
              Finset.ne_empty_of_mem (Finset.mem_inter.2 ⟨hxj, hxk⟩)
            classical
            exact Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨Finset.mem_univ _, hadj⟩)
          have hkh : k ∈ h.1.1 := by
            rw [hh]
            exact Finset.mem_biUnion.2 ⟨j, hj, hkj⟩
          exact Finset.disjoint_left.1 hc hkh hk
        have hmap : (rules j).map m (((rules j).map m).symm (unwind l z)) = unwind l z :=
          ((rules j).map m).apply_symm_apply _
        refine ⟨fun x hx => ?_, fun y hy => ?_⟩
        · have e := (hl j).2.1 (((rules j).map m).symm (unwind l z)) m x (hdis _ hx)
          rw [hmap] at e
          exact e.symm.trans (ht.1 x hx)
        · have e := (hl j).2.2.1 (((rules j).map m).symm (unwind l z)) m y (hdis _ hy)
          rw [hmap] at e
          exact e.symm.trans (ht.2 y hy)
  exact H _ (mem_failures h hv)

/-- Undoing a list of compatible histories, each supported at `r`, does not lower the energy. -/
theorem collection_descent (hl : ∀ j, (rules j).Local) (hb : ∀ j, (rules j).BlockMaps)
    {A : State X Y n → ℝ} {D : Set (State X Y n)} {c₀ : ℝ} (hc : 0 ≤ c₀)
    (hd : ∀ j, (rules j).Descends A D c₀) {r : State X Y n}
    (L : List (Word rules (budget := budget))) (hL : L.Pairwise Word.compatible)
    (hg : ∀ g ∈ L, g.Valid ∧ g.1.1 = neighbourhood rules g.1.failures ∧ Backed g.attempts r)
    (z : State X Y n) (hz : z ∈ D) (ha : ∀ g ∈ L, AgreeOn block obsBlock g.sites z r) :
    A z ≤ A (L.foldl (fun z g => g.undo z) z) := by
  induction L generalizing z with
  | nil => exact le_rfl
  | cons h L ih =>
    obtain ⟨hv, hn, hback⟩ := hg h (List.mem_cons_self ..)
    have hsites : ∀ a ∈ h.attempts, (rules a.1).patch ⊆ h.sites := fun a haa x hx =>
      Finset.mem_biUnion.2 ⟨a.1, label_mem h hv a haa, hx⟩
    have hrz : AgreeOn block obsBlock h.sites r z :=
      ⟨fun x hx => ((ha h (List.mem_cons_self ..)).1 x hx).symm,
        fun y hy => ((ha h (List.mem_cons_self ..)).2 y hy).symm⟩
    have hbz : Backed h.attempts z := backed_transport hl hb hsites hrz hback
    have hu : h.undo z = unwind h.attempts z := by
      rw [Word.undo, List.foldl_reverse]
      rfl
    have hstep := unwind_descent hc hd hz hbz
    rw [← hu] at hstep
    refine hstep.2.trans (ih (List.pairwise_cons.1 hL).2
      (fun g hgL => hg g (List.mem_cons_of_mem _ hgL)) _ hstep.1 fun g hgL => ?_)
    have h1 := agreeOn_compatible hl hv hn ((List.pairwise_cons.1 hL).1 g hgL) z
    have h2 := ha g (List.mem_cons_of_mem _ hgL)
    exact ⟨fun x hx => (h1.1 x hx).trans (h2.1 x hx), fun y hy => (h1.2 y hy).trans (h2.2 y hy)⟩

end SigmaModel.HistoryNormalisation
