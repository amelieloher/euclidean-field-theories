module

public import SigmaModel.Statements.Euclid.Trees

/-! # Metric bounds for Euclidean response trees, P2:L2641 and L2690. -/

public section

open Finset

namespace SigmaModel
namespace EuclidTreeSums

/-- A fold of maxima bounds all the entries. -/
theorem foldMax_ge {α : Type*} (f : α → ℝ) (xs : List α) (t : ℝ) :
    t ≤ xs.foldl (fun u x => max u (f x)) t ∧
      ∀ x ∈ xs, f x ≤ xs.foldl (fun u x => max u (f x)) t := by
  induction xs generalizing t with
  | nil => simp
  | cons a xs ih =>
    rw [List.foldl_cons]
    obtain ⟨h1,h2⟩ := ih (max t (f a))
    refine ⟨(le_max_left _ _).trans h1, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact (le_max_right _ _).trans h1
    · exact h2 x hx

/-- A fold of maxima is bounded by any common upper bound. -/
theorem foldMax_le {α : Type*} (f : α → ℝ) (xs : List α) (t u : ℝ)
    (ht : t ≤ u) (h : ∀ x ∈ xs, f x ≤ u) :
    xs.foldl (fun a x => max a (f x)) t ≤ u := by
  induction xs generalizing t with
  | nil => exact ht
  | cons a xs ih =>
    exact ih _ (max_le ht (h a (by simp))) (fun x hx => h x (by simp [hx]))

private theorem diameter_fold_ge {S : Type} [PseudoMetricSpace S]
    (xs ys : List S) (t : ℝ) :
    t ≤ xs.foldl (fun r x => ys.foldl (fun u y => max u (dist x y)) r) t ∧
      ∀ x ∈ xs, ∀ y ∈ ys,
        dist x y ≤ xs.foldl (fun r x => ys.foldl (fun u y => max u (dist x y)) r) t := by
  induction xs generalizing t with
  | nil => simp
  | cons a xs ih =>
    rw [List.foldl_cons]
    obtain ⟨h1,h2⟩ := ih (ys.foldl (fun u y => max u (dist a y)) t)
    obtain ⟨h3,h4⟩ := foldMax_ge (dist a) ys t
    refine ⟨h3.trans h1, ?_⟩
    intro x hx y hy
    rcases List.mem_cons.mp hx with rfl | hx
    · exact (h4 y hy).trans h1
    · exact h2 x hx y hy

theorem diameter_nonneg {S : Type} [PseudoMetricSpace S] (xs : List S) :
    0 ≤ euclidDiameter xs := (diameter_fold_ge xs xs 0).1

theorem dist_le_diameter {S : Type} [PseudoMetricSpace S] {xs : List S} {x y : S}
    (hx : x ∈ xs) (hy : y ∈ xs) :
    dist x y ≤ euclidDiameter xs := (diameter_fold_ge xs xs 0).2 x hx y hy

private theorem diameter_fold_le {S : Type} [PseudoMetricSpace S]
    (xs ys : List S) (t u : ℝ) (ht : t ≤ u)
    (h : ∀ x ∈ xs, ∀ y ∈ ys, dist x y ≤ u) :
    xs.foldl (fun r x => ys.foldl (fun z y => max z (dist x y)) r) t ≤ u := by
  induction xs generalizing t with
  | nil => exact ht
  | cons a xs ih =>
    rw [List.foldl_cons]
    exact ih _ (foldMax_le (dist a) ys t u ht (h a (by simp)))
      (fun x hx => h x (by simp [hx]))

theorem diameter_le {S : Type} [PseudoMetricSpace S] (xs : List S) (u : ℝ)
    (hu : 0 ≤ u) (h : ∀ x ∈ xs, ∀ y ∈ xs, dist x y ≤ u) :
    euclidDiameter xs ≤ u := diameter_fold_le xs xs 0 u hu h

/-- Joining clusters to earlier clusters bounds the distance between any two points
by the total cost. Here each new cluster pays for its diameter and the joining link. -/
theorem joined_dist_le {S : Type*} [PseudoMetricSpace S] {v : ℕ}
    (parent : Fin v → Fin v) (P : Fin v → Set S) (C : Fin v → ℝ)
    (hc : ∀ k, 0 ≤ C k)
    (hpar : ∀ k : Fin v, 0 < k.val → (parent k).val < k.val)
    (hdiam : ∀ k x y, x ∈ P k → y ∈ P k → dist x y ≤ C k)
    (hjoin : ∀ k : Fin v, 0 < k.val → ∀ x ∈ P k,
      ∃ y ∈ P (parent k), dist x y ≤ C k)
    (i j : Fin v) {x y : S} (hx : x ∈ P i) (hy : y ∈ P j) :
    dist x y ≤ ∑ k, C k := by
  classical
  let F (n : ℕ) := univ.filter (fun k : Fin v => k.val < n)
  have step (n : ℕ) : ∀ i j : Fin v, i.val < n → j.val < n →
      ∀ x ∈ P i, ∀ y ∈ P j, dist x y ≤ ∑ k ∈ F n, C k := by
    induction n with
    | zero => intro i j hi; omega
    | succ n ih =>
      intro i j hi hj x hx y hy
      have mono : ∑ k ∈ F n, C k ≤ ∑ k ∈ F (n+1), C k := by
        apply sum_le_sum_of_subset_of_nonneg _ (fun k _ _ => hc k)
        intro k hk
        simp only [F, mem_filter, mem_univ, true_and] at hk ⊢
        omega
      have add (k : Fin v) (hk : k.val = n) :
          ∑ l ∈ F (n+1), C l = C k + ∑ l ∈ F n, C l := by
        have heq : F (n+1) = insert k (F n) := by
          ext l
          simp only [F, mem_filter, mem_univ, true_and, mem_insert]
          constructor
          · intro hl
            by_cases h : l.val = n
            · exact Or.inl (Fin.ext (h.trans hk.symm))
            · exact Or.inr (by omega)
          · rintro (rfl | hl) <;> omega
        rw [heq, sum_insert]
        simp [F, hk]
      have new_old (k l : Fin v) (hk : k.val = n) (hl : l.val < n)
          (a b : S) (ha : a ∈ P k) (hb : b ∈ P l) :
          dist a b ≤ ∑ k ∈ F (n+1), C k := by
        have hn : 0 < k.val := by omega
        obtain ⟨z,hz,hd⟩ := hjoin k hn a ha
        have hp := hpar k hn
        have hd' := ih (parent k) l (by omega) hl z hz b hb
        rw [add k hk]
        linarith [dist_triangle a z b]
      by_cases hi' : i.val < n
      · by_cases hj' : j.val < n
        · exact (ih i j hi' hj' x hx y hy).trans mono
        · rw [dist_comm]
          exact new_old j i (by omega) hi' y x hy hx
      · by_cases hj' : j.val < n
        · exact new_old i j (by omega) hj' x y hx hy
        · have he : j = i := Fin.ext (by omega)
          subst j
          exact (hdiam i x y hx hy).trans
            (single_le_sum (fun k _ => hc k) (by simp [F]; omega))
  have h := step v i j i.isLt j.isLt x hx y hy
  simpa [F] using h

/-- The ends of each joining link lie in the lists at its two incident vertices. -/
theorem tree_dist_le {S : Type} [PseudoMetricSpace S] {v : ℕ}
    (parent : Fin v → Fin v) (xs : Fin v → List S)
    (left right : EuclidTreeEdge v → S)
    (hpar : ∀ e : EuclidTreeEdge v, (parent e.1).val < e.1.val)
    (hl : ∀ e, left e ∈ xs (parent e.1))
    (hr : ∀ e, right e ∈ xs e.1)
    (i j : Fin v) {x y : S} (hx : x ∈ xs i) (hy : y ∈ xs j) :
    dist x y ≤ (∑ k, euclidDiameter (xs k)) + ∑ e, dist (left e) (right e) := by
  let C (k : Fin v) := euclidDiameter (xs k) +
    if h : 0 < k.val then dist (left ⟨k,h⟩) (right ⟨k,h⟩) else 0
  have hc (k : Fin v) : 0 ≤ C k := by
    unfold C
    have h := diameter_nonneg (xs k)
    split <;> positivity
  have hdiam (k : Fin v) (x y : S) (hx : x ∈ xs k) (hy : y ∈ xs k) :
      dist x y ≤ C k := by
    have h := dist_le_diameter hx hy
    unfold C
    split
    next hk => linarith [dist_nonneg (x := left ⟨k,hk⟩) (y := right ⟨k,hk⟩)]
    next => linarith
  have hjoin (k : Fin v) (hk : 0 < k.val) (x : S) (hx : x ∈ xs k) :
      ∃ y ∈ xs (parent k), dist x y ≤ C k := by
    let e : EuclidTreeEdge v := ⟨k,hk⟩
    refine ⟨left e, hl e, ?_⟩
    have h := dist_le_diameter hx (hr e)
    have h' := dist_triangle x (right e) (left e)
    rw [dist_comm (right e) (left e)] at h'
    unfold C
    rw [dite_eq_left hk]
    change dist x (left e) ≤ euclidDiameter (xs k) + dist (left e) (right e)
    linarith
  have h := joined_dist_le parent (fun k => {x | x ∈ xs k}) C hc
    (fun k hk => hpar ⟨k,hk⟩) hdiam hjoin i j hx hy
  have he : (∑ k : Fin v, if hk : 0 < k.val then
      dist (left ⟨k,hk⟩) (right ⟨k,hk⟩) else 0) =
      ∑ e : EuclidTreeEdge v, dist (left e) (right e) := by
    classical
    let b (k : Fin v) := if hk : 0 < k.val then
      dist (left ⟨k,hk⟩) (right ⟨k,hk⟩) else 0
    calc
      ∑ k, b k = ∑ k ∈ univ.filter (fun k : Fin v => 0 < k.val), b k := by
        rw [sum_filter]
        apply sum_congr rfl
        intro k _
        by_cases hk : 0 < k.val <;> simp [b, hk]
      _ = ∑ e : EuclidTreeEdge v, b e.1 := by
        exact sum_subtype _ (by simp) b
      _ = _ := by
        apply sum_congr rfl
        intro e _
        simp [b, e.2]
  simpa only [C, sum_add_distrib, he] using h

end EuclidTreeSums
end SigmaModel
