module

public import YMFlow.Paper.Defs.S13Cube

/-!
# x.sixth: the steps of `rootSteps` (13:206-209)

For a group `G` and a function `W` on the links of `ℤ⁴` which is one on the links of the tree (`y_l = 0` for
`l > i`), `W(y,i)` is the ordered product of the holonomies of `W` around the plaquettes of `rootSteps`, with
their signs, as soon as the fuel is at least `Σ_k |y_k|`. The list has at most `|y_1| + |y_2| + |y_3|` terms,
and its plaquettes stay in the box of the link.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M456.Proofs.Sixth

open YMFlow

/-- The holonomy of a group valued function `W` of the links of `ℤ⁴` around a plaquette. -/
def holG {G : Type} [Group G] (W : Link ℤ → G) (q : Plaq ℤ) : G :=
  W (q.1, q.2.1.1) * W (q.1 + unit q.2.1.1, q.2.1.2) * (W (q.1 + unit q.2.1.2, q.2.1.1))⁻¹ *
    (W (q.1, q.2.1.2))⁻¹

/-- `W` is one on the links `(y,i)` of the tree: `y_l = 0` for every `l > i`. -/
def TreeOne {G : Type} [Group G] (W : Link ℤ → G) : Prop :=
  ∀ (y : Pt ℤ) (i : Dir), (∀ l : Dir, i < l → y l = 0) → W (y, i) = 1

private theorem dirs_mem (l : Dir) : l ∈ ([3, 2, 1, 0] : List Dir) := by
  fin_cases l <;> decide

private theorem dirs_pw : ([3, 2, 1, 0] : List Dir).Pairwise (· > ·) := by
  decide

private theorem find_none {y : Pt ℤ} {i : Dir}
    (h : ([3, 2, 1, 0] : List Dir).find? (fun i' => decide (i < i' ∧ y i' ≠ 0)) = none) :
    ∀ l : Dir, i < l → y l = 0 := by
  intro l hl
  have h1 := List.find?_eq_none.1 h l (dirs_mem l)
  by_contra hy
  exact h1 (by simp [hl, hy])

private theorem find_some {y : Pt ℤ} {i i' : Dir}
    (h : ([3, 2, 1, 0] : List Dir).find? (fun i' => decide (i < i' ∧ y i' ≠ 0)) = some i') :
    i < i' ∧ y i' ≠ 0 ∧ ∀ l : Dir, i' < l → y l = 0 := by
  obtain ⟨hp, as, bs, heq, has⟩ := List.find?_eq_some_iff_append.1 h
  simp only [decide_eq_true_eq] at hp
  refine ⟨hp.1, hp.2, fun l hl => ?_⟩
  by_contra hy
  have hpw := dirs_pw
  have hmem := dirs_mem l
  rw [heq] at hpw hmem
  rcases List.mem_append.1 hmem with ha | hb
  · have h2 := has l ha
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h2
    exact h2 ⟨lt_trans hp.1 hl, hy⟩
  · rcases List.mem_cons.1 hb with h3 | hb'
    · subst h3
      exact lt_irrefl _ hl
    · have h4 := List.rel_of_pairwise_cons (List.pairwise_append.1 hpw).2.1 hb'
      exact absurd hl (not_lt.2 (le_of_lt h4))

/-- The unfolding of one step of `rootSteps`. -/
private theorem rootSteps_succ (f : ℕ) (y : Pt ℤ) (i : Dir) :
    rootSteps (f + 1) y i =
      match ([3, 2, 1, 0] : List Dir).find? (fun i' => decide (i < i' ∧ y i' ≠ 0)) with
      | none => []
      | some i' =>
        if h : i < i' then
          if 0 < y i' then ((y - unit i', ⟨(i, i'), h⟩), -1) :: rootSteps f (y - unit i') i
          else ((y, ⟨(i, i'), h⟩), 1) :: rootSteps f (y + unit i') i
        else [] := rfl

private theorem unit_apply (j k : Dir) : (unit j : Pt ℤ) k = if k = j then 1 else 0 := by
  simp [unit, Pi.single_apply]

private theorem sum_sub_unit {y : Pt ℤ} {j : Dir} (hj : 0 < y j) :
    (∑ k, (y k).natAbs) = (∑ k, ((y - unit j : Pt ℤ) k).natAbs) + 1 := by
  simp only [Fin.sum_univ_four, Pi.sub_apply, unit_apply]
  fin_cases j <;> simp at hj ⊢ <;> omega

private theorem sum_add_unit {y : Pt ℤ} {j : Dir} (hj : y j < 0) :
    (∑ k, (y k).natAbs) = (∑ k, ((y + unit j : Pt ℤ) k).natAbs) + 1 := by
  simp only [Fin.sum_univ_four, Pi.add_apply, unit_apply]
  fin_cases j <;> simp at hj ⊢ <;> omega

/-- The decomposition of `W(y,i)` along `rootSteps` (13:206-209). -/
theorem decomp {G : Type} [Group G] (W : Link ℤ → G) (hW : TreeOne W) :
    ∀ (f : ℕ) (y : Pt ℤ) (i : Dir), (∑ k, (y k).natAbs) ≤ f →
      W (y, i) = ((rootSteps f y i).map fun s => holG W s.1 ^ s.2).prod := by
  intro f
  induction f with
  | zero =>
    intro y i hy
    have h0 : ∀ k, y k = 0 := fun k => by
      have : (y k).natAbs = 0 := by
        have := Finset.single_le_sum (f := fun k => (y k).natAbs) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ k)
        omega
      exact Int.natAbs_eq_zero.1 this
    simp [rootSteps, hW y i fun l _ => h0 l]
  | succ f ih =>
    intro y i hy
    rw [rootSteps_succ]
    split
    · next hn => simp [hW y i (find_none hn)]
    · next i' hs =>
      obtain ⟨hii', hy0, hmax⟩ := find_some hs
      rw [dif_pos hii']
      have hne : i ≠ i' := ne_of_lt hii'
      split_ifs with hpos
      · have hsum := sum_sub_unit hpos
        rw [List.map_cons, List.prod_cons, ← ih (y - unit i') i (by omega)]
        have t1 : W (y - unit i' + unit i, i') = 1 := hW _ _ fun l hl => by
          have hl1 : l ≠ i' := ne_of_gt hl
          have hl2 : l ≠ i := ne_of_gt (lt_trans hii' hl)
          simp [unit_apply, hl1, hl2, hmax l hl]
        have t2 : W (y - unit i', i') = 1 := hW _ _ fun l hl => by
          have hl1 : l ≠ i' := ne_of_gt hl
          simp [unit_apply, hl1, hmax l hl]
        simp only [holG, t1, t2, sub_add_cancel, inv_one, mul_one, zpow_neg, zpow_one]
        group
      · have hneg : y i' < 0 := lt_of_le_of_ne (not_lt.1 hpos) hy0
        have hsum := sum_add_unit hneg
        rw [List.map_cons, List.prod_cons, ← ih (y + unit i') i (by omega)]
        have t1 : W (y + unit i, i') = 1 := hW _ _ fun l hl => by
          have hl2 : l ≠ i := ne_of_gt (lt_trans hii' hl)
          simp [unit_apply, hl2, hmax l hl]
        have t2 : W (y, i') = 1 := hW _ _ hmax
        simp only [holG, t1, t2, inv_one, mul_one, zpow_one]
        group

/-- The number of steps is at most `|y_1| + |y_2| + |y_3|`. -/
theorem length_le : ∀ (f : ℕ) (y : Pt ℤ) (i : Dir),
    (rootSteps f y i).length ≤ (y 1).natAbs + (y 2).natAbs + (y 3).natAbs := by
  intro f
  induction f with
  | zero => intro y i; simp [rootSteps]
  | succ f ih =>
    intro y i
    rw [rootSteps_succ]
    split
    · simp
    · next i' hs =>
      obtain ⟨hii', -, -⟩ := find_some hs
      rw [dif_pos hii']
      have hi0 : i' ≠ 0 := fun h => by
        subst h
        exact absurd hii' (Fin.not_lt_zero _)
      split_ifs with hpos
      · have := ih (y - unit i') i
        simp only [List.length_cons]
        simp only [Pi.sub_apply, unit_apply] at this
        fin_cases i' <;> simp at hi0 hpos this ⊢ <;> omega
      · have := ih (y + unit i') i
        simp only [List.length_cons]
        simp only [Pi.add_apply, unit_apply] at this
        have hy0 : y i' ≠ 0 := (find_some hs).2.1
        fin_cases i' <;> simp at hi0 hpos hy0 this ⊢ <;> omega

private theorem inCube_iff (r : ℕ) (x : Pt ℤ) : InCube 0 r x ↔ ∀ α, -(r : ℤ) ≤ x α ∧ x α ≤ r := by
  simp [InCube, abs_le]

/-- The corners of a plaquette `(q,i,j)` in a set give `PlaqWithin`. -/
theorem plaqWithin_of {P : Pt ℤ → Prop} {q : Pt ℤ} {i j : Dir} (hij : i < j) (h0 : P q)
    (h1 : P (q + unit i)) (h2 : P (q + unit j)) (h3 : P (q + unit i + unit j)) :
    PlaqWithin P (q, ⟨(i, j), hij⟩) := by
  have h3' : P (q + unit j + unit i) := by rwa [add_right_comm]
  intro k
  fin_cases k <;> simp [Plaq.links, Link.tgt] <;> tauto

/-- The plaquettes of `rootSteps` from a link of the box `[-r,r]⁴` lie in the box, with signs `±1`. -/
theorem steps_within (r : ℕ) : ∀ (f : ℕ) (y : Pt ℤ) (i : Dir), InCube 0 r y → InCube 0 r (y + unit i) →
    ∀ s ∈ rootSteps f y i, PlaqWithin (InCube 0 r) s.1 ∧ (s.2 = 1 ∨ s.2 = -1) := by
  intro f
  induction f with
  | zero => intro y i _ _ s hs; simp [rootSteps] at hs
  | succ f ih =>
    intro y i hy hyi s hs
    rw [rootSteps_succ] at hs
    split at hs
    · simp at hs
    · next i' hsome =>
      obtain ⟨hii', hy0, -⟩ := find_some hsome
      rw [dif_pos hii'] at hs
      have hne : i' ≠ i := ne_of_gt hii'
      rw [inCube_iff] at hy hyi
      split_ifs at hs with hpos
      · have c0 : InCube 0 r (y - unit i') := (inCube_iff _ _).2 fun α => by
          have := hy α
          by_cases h : α = i' <;> simp [unit_apply, h] at this ⊢ <;> omega
        have c1 : InCube 0 r (y - unit i' + unit i) := (inCube_iff _ _).2 fun α => by
          have h1 := hy α
          have h2 := hyi α
          by_cases h : α = i'
          · simp [unit_apply, h, hne] at h1 h2 ⊢; omega
          · by_cases h' : α = i
            · simp [unit_apply, h', hne.symm] at h1 h2 ⊢; omega
            · simp [unit_apply, h, h'] at h1 h2 ⊢; omega
        rcases List.mem_cons.1 hs with rfl | hs'
        · refine ⟨plaqWithin_of hii' c0 c1 ?_ ?_, Or.inr rfl⟩
          · rw [sub_add_cancel]; exact (inCube_iff _ _).2 hy
          · rw [add_right_comm, sub_add_cancel]; exact (inCube_iff _ _).2 hyi
        · exact ih _ _ c0 c1 s hs'
      · have hneg : y i' < 0 := lt_of_le_of_ne (not_lt.1 hpos) hy0
        have c0 : InCube 0 r (y + unit i') := (inCube_iff _ _).2 fun α => by
          have := hy α
          by_cases h : α = i' <;> simp [unit_apply, h] at this ⊢ <;> omega
        have c1 : InCube 0 r (y + unit i' + unit i) := (inCube_iff _ _).2 fun α => by
          have h1 := hy α
          have h2 := hyi α
          by_cases h : α = i'
          · simp [unit_apply, h, hne] at h1 h2 ⊢; omega
          · by_cases h' : α = i
            · simp [unit_apply, h', hne.symm] at h1 h2 ⊢; omega
            · simp [unit_apply, h, h'] at h1 h2 ⊢; omega
        rcases List.mem_cons.1 hs with rfl | hs'
        · refine ⟨plaqWithin_of hii' ((inCube_iff _ _).2 hy) ((inCube_iff _ _).2 hyi) c0 ?_, Or.inl rfl⟩
          rwa [add_right_comm]
        · exact ih _ _ c0 c1 s hs'

end YMFlow.M456.Proofs.Sixth
