module

public import SigmaModel.Statements.Euclid.Trees
public import Mathlib.Data.List.ReduceOption
import SigmaModel.Proofs.Euclid.TreeSums.Geometry

/-!
# Envelopes for one marked label

Toward `EuclidMarkedResponse`, P2:L2690–2694. Lists with at most one marked entry `none`, their
spatial arguments, and the two derivative envelopes: one for `EuclidJetBound`, which needs a bound
for every list, and one for `EuclidMarkedTreeSummation`, which vanishes on lists with two marks.
-/

public section

open Finset

namespace SigmaModel.EuclidMarkedResponse

open EuclidTreeSums

variable {κ ι S : Type} [PseudoMetricSpace S]

/-- The diameter of a list depends only on its members. -/
theorem diameter_congr {xs ys : List S} (h : ∀ x, x ∈ xs ↔ x ∈ ys) :
    euclidDiameter xs = euclidDiameter ys :=
  le_antisymm
    (diameter_le _ _ (diameter_nonneg _) fun x hx y hy =>
      dist_le_diameter ((h x).mp hx) ((h y).mp hy))
    (diameter_le _ _ (diameter_nonneg _) fun x hx y hy =>
      dist_le_diameter ((h x).mpr hx) ((h y).mpr hy))

/-- The largest value of `q` on a list, as in the marked summation. -/
@[expose] def listMax (q : S → ℝ) (xs : List S) : ℝ :=
  xs.foldl (fun u x => max u (q x)) 0

omit [PseudoMetricSpace S] in
theorem listMax_nonneg (q : S → ℝ) (xs : List S) : 0 ≤ listMax q xs := (foldMax_ge q xs 0).1

omit [PseudoMetricSpace S] in
theorem listMax_congr (q : S → ℝ) {xs ys : List S} (h : ∀ x, x ∈ xs ↔ x ∈ ys) :
    listMax q xs = listMax q ys :=
  le_antisymm
    (foldMax_le q xs 0 _ (listMax_nonneg q ys) fun x hx => (foldMax_ge q ys 0).2 x ((h x).mp hx))
    (foldMax_le q ys 0 _ (listMax_nonneg q xs) fun x hx => (foldMax_ge q xs 0).2 x ((h x).mpr hx))

private theorem diameter_attained {xs : List S} (hne : xs ≠ []) :
    ∃ x ∈ xs, ∃ y ∈ xs, euclidDiameter xs = dist x y := by
  classical
  have h : (xs.toFinset ×ˢ xs.toFinset).Nonempty := by
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil xs hne
    exact ⟨(a, a), by simp [ha]⟩
  obtain ⟨p, hp, hmax⟩ := exists_max_image _ (fun p : S × S => dist p.1 p.2) h
  rw [mem_product, List.mem_toFinset, List.mem_toFinset] at hp
  refine ⟨p.1, hp.1, p.2, hp.2, le_antisymm ?_ (dist_le_diameter hp.1 hp.2)⟩
  exact diameter_le _ _ dist_nonneg fun x hx y hy => hmax (x, y) (by simp [hx, hy])

omit [PseudoMetricSpace S] in
private theorem listMax_attained {q : S → ℝ} (hq : ∀ x, 0 ≤ q x) {xs : List S} (hne : xs ≠ []) :
    ∃ x ∈ xs, listMax q xs = q x := by
  classical
  have h : xs.toFinset.Nonempty := by
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil xs hne
    exact ⟨a, by simpa using ha⟩
  obtain ⟨p, hp, hmax⟩ := exists_max_image _ q h
  rw [List.mem_toFinset] at hp
  refine ⟨p, hp, le_antisymm ?_ ((foldMax_ge q xs 0).2 p hp)⟩
  exact foldMax_le q xs 0 _ (hq p) fun x hx => hmax x (by simpa using hx)

/-- A bound with the decay in every pair gives the decay in the diameter. -/
theorem le_exp_diameter {N X η : ℝ} {xs : List S} (hne : xs ≠ [])
    (h : ∀ s₁ ∈ xs, ∀ s₂ ∈ xs, N ≤ X * Real.exp (-η * dist s₁ s₂)) :
    N ≤ X * Real.exp (-η * euclidDiameter xs) := by
  obtain ⟨x, hx, y, hy, he⟩ := diameter_attained hne
  rw [he]
  exact h x hx y hy

/-- The same with the additional decay in the largest value of `q`. -/
theorem le_exp_diameter_add_listMax {N Y η : ℝ} {q : S → ℝ} (hq : ∀ x, 0 ≤ q x) {xs : List S}
    (hne : xs ≠ [])
    (h : ∀ s₁ ∈ xs, ∀ s₂ ∈ xs, ∀ s₃ ∈ xs, N ≤ Y * Real.exp (-η * (dist s₁ s₂ + q s₃))) :
    N ≤ Y * Real.exp (-η * (euclidDiameter xs + listMax q xs)) := by
  obtain ⟨x, hx, y, hy, he⟩ := diameter_attained hne
  obtain ⟨z, hz, hm⟩ := listMax_attained hq hne
  rw [he, hm]
  exact h x hx y hy z hz

variable [DecidableEq κ]

/-- A list of optional labels is its marks followed by its labels, up to order. -/
theorem perm_marks (D : List (Option κ)) :
    D.Perm (List.replicate (D.count none) none ++ D.reduceOption.map some) := by
  induction D with
  | nil => simp
  | cons a D ih =>
    cases a with
    | none =>
      rw [List.count_cons_self, List.reduceOption_cons_of_none, List.replicate_succ,
        List.cons_append]
      exact ih.cons _
    | some k =>
      rw [List.count_cons_of_ne (by simp), List.reduceOption_cons_of_some, List.map_cons]
      exact (ih.cons _).trans List.perm_middle.symm

omit [DecidableEq κ] in
theorem eq_map_some {D : List (Option κ)} (h : none ∉ D) : D = D.reduceOption.map some := by
  induction D with
  | nil => rfl
  | cons a D ih =>
    cases a with
    | none => simp at h
    | some k =>
      rw [List.reduceOption_cons_of_some, List.map_cons,
        ← ih fun hm => h (List.mem_cons_of_mem _ hm)]

omit [PseudoMetricSpace S] [DecidableEq κ] in
theorem filter_map_elim [DecidableEq (Option κ)] (D : List (Option κ)) (s₀ : S) (site : κ → S) :
    (D.filter fun o => o ≠ none).map (fun o => o.elim s₀ site) = D.reduceOption.map site := by
  induction D with
  | nil => rfl
  | cons a D ih =>
    cases a with
    | none => simpa using ih
    | some k => simpa using ih

/-- The spatial arguments of a list of labels and a list of sites. -/
@[expose] def spatial (site : κ → S) (fine : ι → S) (D : List (Option κ)) (xs : List ι) : List S :=
  D.reduceOption.map site ++ xs.map fine

/-- The envelope for the tree summation; lists with two marks get zero. -/
@[expose] noncomputable def envelope₀ (site : κ → S) (fine : ι → S) (q : S → ℝ) (X Y η : ℝ)
    (D : List (Option κ)) (xs : List ι) : ℝ :=
  if 2 ≤ D.count none then 0
  else if none ∈ D then
    Y * Real.exp (-η * (euclidDiameter (spatial site fine D xs) +
      listMax q (spatial site fine D xs)))
  else X * Real.exp (-η * euclidDiameter (spatial site fine D xs))

/-- The envelope for the response tree estimate, with an arbitrary constant `K` on the lists
about which nothing is assumed. -/
@[expose] noncomputable def envelope [DecidableEq ι] (site : κ → S) (fine : ι → S) (q : S → ℝ)
    (X Y η K : ℝ) (D : List (Option κ)) (xs : List ι) : ℝ :=
  if 2 ≤ D.count none ∨ (D = [none] ∧ xs = []) then K
  else envelope₀ site fine q X Y η D xs

variable {site : κ → S} {fine : ι → S} {q : S → ℝ} {X Y η K : ℝ}

theorem envelope₀_nonneg (hX : 0 ≤ X) (hY : 0 ≤ Y) (D : List (Option κ)) (xs : List ι) :
    0 ≤ envelope₀ site fine q X Y η D xs := by
  unfold envelope₀
  split_ifs
  · exact le_rfl
  · exact mul_nonneg hY (Real.exp_nonneg _)
  · exact mul_nonneg hX (Real.exp_nonneg _)

theorem envelope_nonneg [DecidableEq ι] (hX : 0 ≤ X) (hY : 0 ≤ Y) (hK : 0 ≤ K)
    (D : List (Option κ)) (xs : List ι) : 0 ≤ envelope site fine q X Y η K D xs := by
  unfold envelope
  split_ifs
  exacts [hK, envelope₀_nonneg hX hY D xs]

private theorem envelope₀_perm {D D' : List (Option κ)} {xs xs' : List ι} (hD : D.Perm D')
    (hx : xs.Perm xs') :
    envelope₀ site fine q X Y η D xs = envelope₀ site fine q X Y η D' xs' := by
  have hs : (spatial site fine D xs).Perm (spatial site fine D' xs') :=
    ((hD.filterMap id).map site).append (hx.map fine)
  unfold envelope₀
  simp only [hD.count_eq, hD.mem_iff, diameter_congr fun _ => hs.mem_iff,
    listMax_congr q fun _ => hs.mem_iff]

theorem envelope_perm [DecidableEq ι] {D D' : List (Option κ)} {xs xs' : List ι} (hD : D.Perm D')
    (hx : xs.Perm xs') :
    envelope site fine q X Y η K D xs = envelope site fine q X Y η K D' xs' := by
  have h1 : D = [none] ↔ D' = [none] :=
    ⟨fun h => List.singleton_perm.mp (h ▸ hD) |>.symm,
      fun h => List.perm_singleton.mp (h ▸ hD)⟩
  have h2 : xs = [] ↔ xs' = [] :=
    ⟨fun h => (h ▸ hx).nil_eq.symm, fun h => (h ▸ hx).eq_nil⟩
  unfold envelope
  simp only [hD.count_eq, h1, h2, envelope₀_perm hD hx]

/-- Every list of bounded length is one of finitely many. -/
theorem le_sum_lists {α β : Type*} [Fintype α] [Fintype β] (N : List α → List β → ℝ)
    (hN : ∀ D C, 0 ≤ N D C) (n : ℕ) (D : List α) (C : List β) (hD : D.length < n)
    (hC : C.length < n) :
    N D C ≤ ∑ i ∈ range n, ∑ j ∈ range n, ∑ f : Fin i → α, ∑ g : Fin j → β,
      N (List.ofFn f) (List.ofFn g) := by
  have h0 : ∀ i j, 0 ≤ ∑ f : Fin i → α, ∑ g : Fin j → β, N (List.ofFn f) (List.ofFn g) :=
    fun i j => sum_nonneg fun _ _ => sum_nonneg fun _ _ => hN _ _
  refine le_trans ?_ (single_le_sum (fun i _ => sum_nonneg fun j _ => h0 i j)
    (mem_range.mpr hD))
  refine le_trans ?_ (single_le_sum (fun j _ => h0 _ j) (mem_range.mpr hC))
  refine le_trans ?_ (single_le_sum (fun f _ => sum_nonneg fun g _ => hN _ (List.ofFn g))
    (mem_univ D.get))
  refine le_trans ?_ (single_le_sum (fun g _ => hN (List.ofFn D.get) (List.ofFn g))
    (mem_univ C.get))
  rw [List.ofFn_get, List.ofFn_get]

/-- In a tree with at least two vertices every vertex meets an edge. -/
theorem internal_ne_nil {v m : ℕ} (hv : 2 ≤ v) {parent : Fin v → Fin v} {loc : Fin m → Fin v}
    (ht : EuclidTreeValid parent loc) (left right : EuclidTreeEdge v → ι) (k : Fin v) :
    euclidTreeInternal parent left right k ≠ [] := by
  unfold euclidTreeInternal
  by_cases hk : k.val = 0
  · let e : EuclidTreeEdge v := ⟨⟨1, by omega⟩, Nat.zero_lt_one⟩
    have hp := ht.2.1 e
    have he : parent e.1 = k := by
      apply Fin.ext
      change (parent e.1).val < 1 at hp
      omega
    exact List.ne_nil_of_mem <| List.mem_append_right _
      (List.mem_map.mpr ⟨e, by simp [he], rfl⟩)
  · let e : EuclidTreeEdge v := ⟨k, by omega⟩
    exact List.ne_nil_of_mem <| List.mem_append_left _
      (List.mem_map.mpr ⟨e, by simp [e], rfl⟩)

/-- At most one vertex label of a response tree is the mark, once. -/
theorem count_external_le {v m : ℕ} (loc : Fin (m + 1) → Fin v) (label : Fin m → κ)
    (k : Fin v) :
    (euclidTreeExternal loc (Fin.cons none fun i => some (label i)) k).count none ≤ 1 := by
  unfold euclidTreeExternal
  have h : ∀ l : List (Fin (m + 1)),
      (l.map (Fin.cons (α := fun _ => Option κ) none fun i => some (label i))).count none =
        l.count 0 := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.map_cons]
      refine Fin.cases ?_ (fun j => ?_) a
      · rw [Fin.cons_zero, List.count_cons_self, List.count_cons_self, ih]
      · rw [Fin.cons_succ, List.count_cons_of_ne (by simp),
          List.count_cons_of_ne (Fin.succ_ne_zero j), ih]
  rw [h]
  exact List.nodup_iff_count_le_one.mp (nodup_toList _) 0

/-- On the trees the two envelopes agree. -/
theorem weight_envelope_eq [Fintype ι] [DecidableEq ι] {v m d : ℕ} (hv : 2 ≤ v)
    {parent : Fin v → Fin v} {loc : Fin (m + 1) → Fin v} (ht : EuclidTreeValid parent loc)
    (label : Fin m → κ) (Ker : ι → ι → ℝ) :
    euclidTreeWeight d parent loc (Fin.cons none fun i => some (label i)) Ker
        (envelope site fine q X Y η K) =
      euclidTreeWeight d parent loc (Fin.cons none fun i => some (label i)) Ker
        (envelope₀ site fine q X Y η) := by
  unfold euclidTreeWeight
  refine sum_congr rfl fun left _ => sum_congr rfl fun right _ => ?_
  congr 1
  refine prod_congr rfl fun k _ => ?_
  have h := count_external_le loc label k
  have hne := internal_ne_nil hv ht left right k
  unfold envelope
  rw [ite_eq_right]
  rintro (h2 | ⟨_, hx⟩)
  · omega
  · exact hne hx

end SigmaModel.EuclidMarkedResponse
