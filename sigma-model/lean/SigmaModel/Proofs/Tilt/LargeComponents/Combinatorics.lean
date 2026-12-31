module

public import SigmaModel.Proofs.Hist.RunLaw.Recovery
public import SigmaModel.Defs.Tilt.Paths
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Combinatorial and numerical steps for `TiltLargeComponents` (P2:L5695–5711)

A connected set of labels with more than `m` elements contains a connected set of exactly `m+1`
elements through any of its labels; a sum over finite sets of bounded size is bounded by the
sums over choice functions; the radii of the path squares grow at most linearly in the cutoff;
the count of the exceptional sets is beaten by the failure probability at large strength.
-/

public section

open SigmaModel.Compact SigmaModel.Tilt
open scoped ENNReal

namespace SigmaModel.TiltLargeComponents

section Tree

variable {X Y B J : Type} [DecidableEq B] [Fintype J] [LinearOrder J] {n : ℕ}
  {block : X → B} {obs : Y → B} (rules : J → MoveRule X Y B block obs n)

private theorem exists_exit {α : Type*} {R : α → α → Prop} {B : Finset α} {a b : α}
    (h : Relation.ReflTransGen R a b) (ha : a ∈ B) (hb : b ∉ B) :
    ∃ u ∈ B, ∃ v, v ∉ B ∧ R u v := by
  induction h with
  | refl => exact absurd ha hb
  | @tail c d hac hcd ih =>
    by_cases hc : c ∈ B
    · exact ⟨c, hc, d, hb, hcd⟩
    · exact ih hc

/-- A connected set of labels with more than `k` elements contains a connected set of exactly
`k+1` elements through a prescribed label. -/
theorem exists_connected_card {A : Finset J} (hA : Hist.connected rules A) {a : J}
    (ha : a ∈ A) (k : ℕ) (hk : k < A.card) :
    ∃ B ⊆ A, a ∈ B ∧ B.card = k+1 ∧ Hist.connected rules B := by
  induction k with
  | zero =>
    refine ⟨{a}, Finset.singleton_subset_iff.mpr ha, Finset.mem_singleton_self a,
      Finset.card_singleton a, Finset.singleton_nonempty a, fun j hj l hl => ?_⟩
    rw [Finset.mem_singleton.mp hj, Finset.mem_singleton.mp hl]
  | succ k ih =>
    obtain ⟨B, hBA, haB, hB, hBc⟩ := ih (by omega)
    obtain ⟨b, hbA, hbB⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show B.card < A.card by omega)
    obtain ⟨u, huB, v, hvB, huv⟩ := exists_exit (hA.2 a ha b hbA) haB hbB
    have hsub : B ⊆ insert v B := Finset.subset_insert _ _
    have mono : ∀ j ∈ B, Relation.ReflTransGen
        (fun x y => x ∈ insert v B ∧ y ∈ insert v B ∧ Hist.squareAdjacent rules x y) a j :=
      fun j hj => by
        have h := hBc.2 a haB j hj
        clear hj
        induction h with
        | refl => exact .refl
        | tail _ h ih => exact ih.tail ⟨hsub h.1, hsub h.2.1, h.2.2⟩
    have reach : ∀ j ∈ insert v B, Relation.ReflTransGen
        (fun x y => x ∈ insert v B ∧ y ∈ insert v B ∧ Hist.squareAdjacent rules x y) a j := by
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact (mono u huB).tail ⟨hsub huB, Finset.mem_insert_self _ _, huv.2.2⟩
      · exact mono j hj
    refine ⟨insert v B, Finset.insert_subset huv.2.1 hBA, hsub haB,
      by rw [Finset.card_insert_of_notMem hvB, hB], ⟨a, hsub haB⟩, fun j hj l hl => ?_⟩
    exact (HistoryRunLaw.reach_symm (reach j hj)).trans (reach l hl)

end Tree

/-- A sum over sets of at most `N` elements is bounded by `N` times a bound of the sums over
choice functions on parts of the index set. -/
theorem sum_le_mul_of_choice {α β : Type*} [Inhabited β] (G : Finset α) (S : α → Finset β)
    (f : α → β → ℝ≥0∞) (N : ℕ) (hN : ∀ x ∈ G, (S x).card ≤ N) (K : ℝ≥0∞)
    (h : ∀ G' ⊆ G, ∀ c : α → β, (∀ x ∈ G', c x ∈ S x) → ∑ x ∈ G', f x (c x) ≤ K) :
    ∑ x ∈ G, ∑ b ∈ S x, f x b ≤ N * K := by
  classical
  induction N generalizing S with
  | zero =>
    rw [Finset.sum_eq_zero fun x hx => by
      rw [Finset.card_eq_zero.mp (Nat.le_zero.mp (hN x hx)), Finset.sum_empty]]
    exact zero_le
  | succ N ih =>
    let c : α → β := fun x => if hx : (S x).Nonempty then hx.choose else default
    have hc : ∀ x, (S x).Nonempty → c x ∈ S x := fun x hx => by
      simp only [c, dite_eq_left hx]
      exact hx.choose_spec
    have hsplit : ∀ x ∈ G, ∑ b ∈ S x, f x b =
        (if (S x).Nonempty then f x (c x) else 0) + ∑ b ∈ (S x).erase (c x), f x b := by
      intro x _
      by_cases hx : (S x).Nonempty
      · rw [ite_eq_left hx, Finset.add_sum_erase _ _ (hc x hx)]
      · rw [Finset.not_nonempty_iff_eq_empty.mp hx]
        simp
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← Finset.sum_filter,
      Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm (N * K)]
    refine add_le_add (h _ (Finset.filter_subset _ _) c fun x hx =>
      hc x (Finset.mem_filter.mp hx).2) (ih (fun x => (S x).erase (c x)) (fun x hx => ?_)
      fun G' hG' c' hc' => h G' hG' c' fun x hx => Finset.mem_of_mem_erase (hc' x hx))
    by_cases hx' : (S x).Nonempty
    · rw [Finset.card_erase_of_mem (hc x hx')]
      have := hN x hx
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hx']
      simp

/-- The radii of the path squares are at most linear in the cutoff. -/
theorem pathRadius_le_mul (L ρ m d₀ j k : ℕ) :
    pathRadius L ρ m d₀ j k ≤ pathRadius L ρ 1 d₀ j k * (1+m) := by
  unfold pathRadius
  induction k-j with
  | zero => exact Nat.le_mul_of_pos_right _ (by omega)
  | succ t ih =>
    change L * ((Nat.rec d₀ (fun _ d => L * (d + ρ*m + 1)) t : ℕ) + ρ*m + 1) ≤
      L * ((Nat.rec d₀ (fun _ d => L * (d + ρ*1 + 1)) t : ℕ) + ρ*1 + 1) * (1+m)
    rw [mul_assoc]
    refine Nat.mul_le_mul_left L ?_
    have h1 : ρ*m ≤ ρ*(1+m) := Nat.mul_le_mul_left ρ (by omega)
    nlinarith [ih]

theorem card_offsetBox (N : ℕ) : (offsetBox N).card = (2*N+1)^2 := by
  have h : (Finset.Icc (-(N:ℤ)) N).card = 2*N+1 := by
    rw [Int.card_Icc]; omega
  have h2 : (offsetBox N).card =
      (Finset.Icc (-(N:ℤ)) N ×ˢ Finset.Icc (-(N:ℤ)) N).card := rfl
  rw [h2, Finset.card_product, h, sq]

/-- The count `2 M²` of exceptional sets per label, with `M` polylogarithmic in the strength,
is beaten by any exponential rate of the strength. -/
theorem exists_log_small (C : ℝ) (hC : 1 ≤ C) (P : ℕ) (c : ℝ) (hc : 0 < c) :
    ∃ b₀ : ℝ, 1 ≤ b₀ ∧ ∀ b ≥ b₀,
      Real.log (2 * (⌈C * (1+Real.log b)^P⌉₊ : ℝ)^2) ≤ c*b/2 := by
  set K := Real.log (2*(C+1)^2) with hK
  refine ⟨max 1 (max (4*K/c) ((16*(P:ℝ)/c)^2)), le_max_left _ _, fun b hb => ?_⟩
  have hb1 : 1 ≤ b := (le_max_left _ _).trans hb
  have hbK : 4*K/c ≤ b := ((le_max_left _ _).trans (le_max_right _ _)).trans hb
  have hbP : (16*(P:ℝ)/c)^2 ≤ b := ((le_max_right _ _).trans (le_max_right _ _)).trans hb
  have hb0 : 0 < b := zero_lt_one.trans_le hb1
  have hlog : 0 ≤ Real.log b := Real.log_nonneg hb1
  set W := (1+Real.log b)^P with hW
  have hW1 : 1 ≤ W := one_le_pow₀ (by linarith)
  have hCW : 1 ≤ C*W := one_le_mul_of_one_le_of_one_le hC hW1
  have hM1 : (1:ℝ) ≤ ⌈C*W⌉₊ := hCW.trans (Nat.le_ceil _)
  have hM : (⌈C*W⌉₊ : ℝ) ≤ (C+1)*W := by
    have := (Nat.ceil_lt_add_one (zero_le_one.trans hCW)).le
    linarith
  have h1 : Real.log (2 * (⌈C*W⌉₊ : ℝ)^2) ≤ Real.log (2*(C+1)^2 * W^2) := by
    refine Real.log_le_log (by positivity) ?_
    rw [mul_assoc, ← mul_pow]
    gcongr
  have h2 : Real.log (2*(C+1)^2 * W^2) = K + (2*P) * Real.log (1+Real.log b) := by
    rw [Real.log_mul (by positivity) (by positivity), hW, ← pow_mul, Real.log_pow, ← hK]
    push_cast
    ring
  have h3 : Real.log (1+Real.log b) ≤ Real.log b := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1+Real.log b by linarith)
    linarith
  set q := Real.sqrt b with hq
  have hq0 : 0 < q := Real.sqrt_pos.mpr hb0
  have hqq : q*q = b := Real.mul_self_sqrt hb0.le
  have h4 : Real.log b ≤ 2*q := by
    have h5 := Real.log_le_sub_one_of_pos hq0
    rw [hq, Real.log_sqrt hb0.le, ← hq] at h5
    linarith
  have h6 : 16*(P:ℝ)/c ≤ q := by
    rw [hq]
    exact Real.le_sqrt_of_sq_le hbP
  have h7 : 16*(P:ℝ) ≤ c*q := by
    rw [div_le_iff₀ hc] at h6
    linarith
  have h8 : 4*K ≤ c*b := by
    rw [div_le_iff₀ hc] at hbK
    linarith
  have h9 : 16*(P:ℝ)*q ≤ c*b := by
    have := mul_le_mul_of_nonneg_right h7 hq0.le
    rwa [mul_assoc c, hqq] at this
  have h10 : (2*(P:ℝ)) * Real.log (1+Real.log b) ≤ (2*P) * (2*q) :=
    mul_le_mul_of_nonneg_left (h3.trans h4) (by positivity)
  linarith

end SigmaModel.TiltLargeComponents
