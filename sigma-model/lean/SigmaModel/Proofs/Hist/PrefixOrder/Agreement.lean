module

public import Mathlib.Data.List.FinRange
public import Mathlib.Data.List.Induction
public import Mathlib.Data.List.Nodup
public import Mathlib.Order.Fin.Basic

/-!
# Reordering local maps preserves what each map reads

The dependence step of l.hist.prefix (P2:L1931–1937). Maps indexed by positions change the
coordinates `W i` and read the coordinates `P i`. A listing `L` of some positions which keeps the
order of any two positions with intersecting patches, and is closed under such predecessors,
gives each listed map the same input on its patch as the run in the order of positions.
-/

public section

namespace SigmaModel.HistPrefixOrder

variable {N : ℕ} {S Z T : Type*} (f : Fin N → S → S) (val : S → Z → T)

/-- The maps at the listed positions, applied from left to right. -/
private abbrev run (l : List (Fin N)) (s : S) : S := l.foldl (fun s i => f i s) s

/-- A coordinate after a run is either untouched or comes from the last map which moves it. -/
private theorem last_mover (W : Fin N → Z → Prop)
    (hfix : ∀ i s z, ¬ W i z → val (f i s) z = val s z) (s : S) (z : Z) (l : List (Fin N)) :
    ((∀ i ∈ l, ¬ W i z) ∧ val (run f l s) z = val s z) ∨
      ∃ pre i post, l = pre ++ i :: post ∧ W i z ∧ (∀ j ∈ post, ¬ W j z) ∧
        val (run f l s) z = val (f i (run f pre s)) z := by
  induction l using List.reverseRecOn with
  | nil => exact Or.inl ⟨by simp, rfl⟩
  | append_singleton l a ih =>
    have he : run f (l ++ [a]) s = f a (run f l s) := by simp [run]
    by_cases ha : W a z
    · exact Or.inr ⟨l, a, [], rfl, ha, by simp, by rw [he]⟩
    have hv : val (run f (l ++ [a]) s) z = val (run f l s) z := by rw [he, hfix _ _ _ ha]
    rcases ih with ⟨h1, h2⟩ | ⟨pre, i, post, e, hi, hp, hval⟩
    · refine Or.inl ⟨fun j hj => ?_, hv.trans h2⟩
      rcases List.mem_append.mp hj with hj | hj
      · exact h1 j hj
      · exact List.mem_singleton.mp hj ▸ ha
    · refine Or.inr ⟨pre, i, post ++ [a], by rw [e]; simp, hi, fun j hj => ?_, hv.trans hval⟩
      rcases List.mem_append.mp hj with hj | hj
      · exact hp j hj
      · exact List.mem_singleton.mp hj ▸ ha

/-- In a duplicate free list, what precedes an entry of an initial segment is determined. -/
private theorem prefix_of_take {L pre post : List (Fin N)} (hL : L.Nodup) {i : Fin N} {m : ℕ}
    (e : L.take m = pre ++ i :: post) : pre = L.take (L.idxOf i) := by
  have h : L = pre ++ i :: (post ++ L.drop m) := by
    conv_lhs => rw [← List.take_append_drop m L, e]
    simp
  have hi : i ∉ pre := fun hi => by
    have hn := h ▸ hL
    exact (List.nodup_append.mp hn).2.2 i hi i List.mem_cons_self rfl
  have hidx : L.idxOf i = pre.length := by
    conv_lhs => rw [h]
    rw [List.idxOf_append_of_notMem hi, List.idxOf_cons_self, Nat.add_zero]
  rw [hidx]
  conv_rhs => rw [h]
  rw [List.take_left]

private theorem mem_take_finRange {i : Fin N} {m : ℕ} :
    i ∈ (List.finRange N).take m ↔ i.val < m := by
  rw [List.mem_take_iff_idxOf_lt (List.mem_finRange i), List.idxOf_finRange]

/-- Each listed map reads the same patch values as in the run in the order of positions. -/
theorem run_agree (W P : Fin N → Z → Prop) (act : Fin N → Prop)
    (hWP : ∀ i z, W i z → P i z) (hWact : ∀ i z, W i z → act i)
    (hfix : ∀ i s z, ¬ W i z → val (f i s) z = val s z)
    (hloc : ∀ i s s', (∀ z, P i z → val s z = val s' z) →
      ∀ z, W i z → val (f i s) z = val (f i s') z)
    (L : List (Fin N)) (hL : L.Nodup) (hLact : ∀ k ∈ L, act k)
    (hedge : ∀ i k z, k ∈ L → act i → i < k → P i z → P k z →
      i ∈ L ∧ L.idxOf i < L.idxOf k)
    (s : S) (k : Fin N) (hk : k ∈ L) (z : Z) (hz : P k z) :
    val ((L.take (L.idxOf k)).foldl (fun s i => f i s) s) z =
      val (((List.finRange N).take k.val).foldl (fun s i => f i s) s) z := by
  induction k using WellFoundedLT.induction generalizing z with
  | _ k ih =>
    change val (run f (L.take (L.idxOf k)) s) z =
      val (run f ((List.finRange N).take k.val) s) z
    -- the movers of `z` before `k` are the same in the two runs
    have hA : ∀ j ∈ L.take (L.idxOf k), W j z → j < k := by
      intro j hj hW
      have hjL := List.mem_of_mem_take hj
      have hjk := (List.mem_take_iff_idxOf_lt hjL).mp hj
      rcases lt_trichotomy j k with h | rfl | h
      · exact h
      · exact absurd hjk (lt_irrefl _)
      · have := (hedge k j z hjL (hLact k hk) h hz (hWP _ _ hW)).2
        omega
    have hB : ∀ j, j < k → W j z → j ∈ L.take (L.idxOf k) := by
      intro j hj hW
      obtain ⟨h1, h2⟩ := hedge j k z hk (hWact _ _ hW) hj (hWP _ _ hW) hz
      exact (List.mem_take_iff_idxOf_lt h1).mpr h2
    rcases last_mover f val W hfix s z (L.take (L.idxOf k)) with
        ⟨n1, v1⟩ | ⟨pre, i, post, e, hi, hp, v1⟩ <;>
      rcases last_mover f val W hfix s z ((List.finRange N).take k.val) with
        ⟨n2, v2⟩ | ⟨pre', i', post', e', hi', hp', v2⟩
    · rw [v1, v2]
    · have h' : i' ∈ (List.finRange N).take k.val := by rw [e']; simp
      exact absurd hi' (n1 i' (hB i' (mem_take_finRange.mp h') hi'))
    · have h' : i ∈ L.take (L.idxOf k) := by rw [e]; simp
      exact absurd hi (n2 i (mem_take_finRange.mpr (hA i h' hi)))
    have himem : i ∈ L.take (L.idxOf k) := by rw [e]; simp
    have hik : i < k := hA i himem hi
    have hiL : i ∈ L := List.mem_of_mem_take himem
    have hi'mem : i' ∈ (List.finRange N).take k.val := by rw [e']; simp
    have hi'k : i' < k := mem_take_finRange.mp hi'mem
    have hi'L : i' ∈ L.take (L.idxOf k) := hB i' hi'k hi'
    have hpre : pre = L.take (L.idxOf i) := prefix_of_take hL e
    have hpre' : pre' = (List.finRange N).take i'.val := by
      have := prefix_of_take (List.nodup_finRange N) e'
      rwa [List.idxOf_finRange] at this
    have hii : i = i' := by
      by_contra hne
      have h1 : i ∈ pre' := by
        have h' : i ∈ (List.finRange N).take k.val := mem_take_finRange.mpr hik
        rw [e', List.mem_append, List.mem_cons] at h'
        rcases h' with h' | h' | h'
        · exact h'
        · exact absurd h' hne
        · exact absurd hi (hp' i h')
      have h2 : i' ∈ pre := by
        have h' := hi'L
        rw [e, List.mem_append, List.mem_cons] at h'
        rcases h' with h' | h' | h'
        · exact h'
        · exact absurd h'.symm hne
        · exact absurd hi' (hp i' h')
      have hlt : i < i' := by
        rw [hpre', mem_take_finRange] at h1
        exact h1
      have h3 := (hedge i i' z (List.mem_of_mem_take hi'L) (hWact _ _ hi) hlt
        (hWP _ _ hi) (hWP _ _ hi')).2
      rw [hpre] at h2
      have h4 := (List.mem_take_iff_idxOf_lt (List.mem_of_mem_take hi'L)).mp h2
      omega
    subst hii
    rw [v1, v2, hpre, hpre']
    exact hloc i _ _ (fun y hy => ih i hik hiL y hy) z hi

end SigmaModel.HistPrefixOrder
