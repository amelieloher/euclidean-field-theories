module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Averaging over depths and offsets, for `GapStripEntropy` (P2:L5877–5884)

The pieces of the strips `σ` at depth `i` and offset `a` begin at the tangential coordinates
`p * l - a`. A piece away from both ends is charged to its first site, and each site is charged at
most once for each strip. At most `2h + 1` pieces of one strip are at an end.
-/

public section

namespace SigmaModel.GapStripEntropy

open Finset

/-- The indices of the pieces which begin in a given set `I` of positive coordinates are not more
than the coordinates in `I`. -/
private theorem card_filter_le {l a m : ℕ} (ha : a < l) (I : Finset ℕ) (P : ℕ → Prop)
    [DecidablePred P] (hP : ∀ p, P p → 1 ≤ p ∧ p * l - a ∈ I) :
    ((range m).filter P).card ≤ I.card := by
  refine card_le_card_of_injOn (fun p => p * l - a) (fun p hp => (hP p (mem_filter.mp hp).2).2)
    fun p hp q hq hpq => ?_
  have hl : ∀ r, 1 ≤ r → a < r * l := fun r hr =>
    ha.trans_le (Nat.le_mul_of_pos_left l hr)
  have h₁ := hl p (hP p (mem_filter.mp hp).2).1
  have h₂ := hl q (hP q (mem_filter.mp hq).2).1
  have h : p * l = q * l := by
    have h' : p * l - a = q * l - a := hpq
    omega
  exact Nat.eq_of_mul_eq_mul_right (by omega) h

/-- At most `2h + 1` nonempty pieces of a strip of length `L` are within `h` of one of its
ends. -/
private theorem card_ends_le {l a m h L : ℕ} (ha : a < l) :
    ((range m).filter fun p => p * l - a < L ∧
      ¬(1 ≤ p ∧ h ≤ p * l - a ∧ p * l - a + h < L)).card ≤ 2 * h + 1 := by
  have hsub : ((range m).filter fun p => p * l - a < L ∧
        ¬(1 ≤ p ∧ h ≤ p * l - a ∧ p * l - a + h < L)) ⊆
      {0} ∪ ((range m).filter fun p => 1 ≤ p ∧ p * l - a < h) ∪
        ((range m).filter fun p => 1 ≤ p ∧ p * l - a < L ∧ L ≤ p * l - a + h) := by
    intro p hp
    simp only [mem_filter, mem_union, mem_singleton] at hp ⊢
    obtain ⟨hpm, hL, hn⟩ := hp
    rcases Nat.eq_zero_or_pos p with h0 | h0
    · exact Or.inl (Or.inl h0)
    by_cases h1 : p * l - a < h
    · exact Or.inl (Or.inr ⟨hpm, h0, h1⟩)
    · exact Or.inr ⟨hpm, h0, hL, by omega⟩
  have h₁ : ((range m).filter fun p => 1 ≤ p ∧ p * l - a < h).card ≤ h :=
    (card_filter_le ha (range h) _ fun p hp => ⟨hp.1, mem_range.mpr hp.2⟩).trans_eq
      (card_range h)
  have h₂ : ((range m).filter fun p => 1 ≤ p ∧ p * l - a < L ∧ L ≤ p * l - a + h).card ≤ h :=
    (card_filter_le ha (Ico (L - h) L) _
      fun p hp => ⟨hp.1, mem_Ico.mpr ⟨by omega, hp.2.1⟩⟩).trans (by rw [Nat.card_Ico]; omega)
  refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
  refine (Nat.add_le_add_right (card_union_le _ _) _).trans ?_
  rw [card_singleton]
  omega

/-- The sum over all depths, offsets, strips and pieces of a weight which is bounded by `B`, and by
`A` times a function of the first site of the piece. -/
theorem sum_pieces_le {Y : Type*} (T l m M h : ℕ) (len : ℕ → Fin M → ℕ)
    (x : ℕ → Fin M → ℕ → Y) (E : Y → ℝ) (Z : Finset Y) (w : ℕ → Fin M → ℕ → ℕ → ℝ) (A B : ℝ)
    (hE : ∀ y, 0 ≤ E y) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hinj : ∀ σ, ∀ i < T, ∀ i' < T, ∀ s < len i σ, ∀ s' < len i' σ,
      x i σ s = x i' σ s' → i = i' ∧ s = s')
    (hZ : ∀ i < T, ∀ σ s, h ≤ s → s + h < len i σ → x i σ s ∈ Z)
    (hempty : ∀ i < T, ∀ σ, ∀ a < l, ∀ p, len i σ ≤ p * l - a → w i σ a p = 0)
    (hgood : ∀ i < T, ∀ σ, ∀ a < l, ∀ p, p * l - a < len i σ →
      w i σ a p ≤ A * E (x i σ (p * l - a)))
    (hbad : ∀ i < T, ∀ σ, ∀ a < l, ∀ p, w i σ a p ≤ B) :
    ∑ i ∈ range T, ∑ a ∈ range l, ∑ σ, ∑ p ∈ range m, w i σ a p ≤
      M * (A * ∑ y ∈ Z, E y) + T * l * M * ((2 * h + 1 : ℕ) * B) := by
  classical
  let G (i : ℕ) (σ : Fin M) (a p : ℕ) : Prop :=
    1 ≤ p ∧ h ≤ p * l - a ∧ p * l - a + h < len i σ
  let H (i : ℕ) (σ : Fin M) (a p : ℕ) : Prop := p * l - a < len i σ ∧ ¬G i σ a p
  have hsplit : ∀ i ∈ range T, ∀ a ∈ range l, ∀ σ, ∑ p ∈ range m, w i σ a p ≤
      (∑ p ∈ range m, if G i σ a p then A * E (x i σ (p * l - a)) else 0) +
        (2 * h + 1 : ℕ) * B := by
    intro i hi a ha σ
    rw [mem_range] at hi ha
    have hpoint : ∀ p ∈ range m, w i σ a p ≤
        (if G i σ a p then A * E (x i σ (p * l - a)) else 0) +
          (if H i σ a p then B else 0) := by
      intro p _
      by_cases hL : p * l - a < len i σ
      · by_cases hG : G i σ a p
        · have hH : ¬H i σ a p := fun hH => hH.2 hG
          rw [ite_eq_left hG, ite_eq_right hH, add_zero]
          exact hgood i hi σ a ha p hL
        · have hH : H i σ a p := ⟨hL, hG⟩
          rw [ite_eq_right hG, ite_eq_left hH, zero_add]
          exact hbad i hi σ a ha p
      · rw [hempty i hi σ a ha p (not_lt.mp hL)]
        have := hE (x i σ (p * l - a))
        refine add_nonneg ?_ ?_ <;> split_ifs <;> positivity
    refine (sum_le_sum hpoint).trans ?_
    rw [sum_add_distrib]
    refine add_le_add le_rfl ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ hB
    exact Nat.cast_le.mpr (card_ends_le ha)
  have hgoodsum : ∀ σ, (∑ i ∈ range T, ∑ a ∈ range l, ∑ p ∈ range m,
      if G i σ a p then A * E (x i σ (p * l - a)) else 0) ≤ A * ∑ y ∈ Z, E y := by
    intro σ
    set S := (range T ×ˢ range l ×ˢ range m).filter fun t => G t.1 σ t.2.1 t.2.2 with hS
    set f : ℕ × ℕ × ℕ → Y := fun t => x t.1 σ (t.2.2 * l - t.2.1) with hf
    have hmem : ∀ t ∈ S, t.1 < T ∧ t.2.1 < l ∧ G t.1 σ t.2.1 t.2.2 := by
      intro t ht
      simp only [hS, mem_filter, mem_product, mem_range] at ht
      exact ⟨ht.1.1, ht.1.2.1, ht.2⟩
    have hInj : Set.InjOn f S := by
      intro t ht t' ht' heq
      obtain ⟨hi, ha, hG⟩ := hmem t ht
      obtain ⟨hi', ha', hG'⟩ := hmem t' ht'
      have h₁ := hG.2.2
      have h₂ := hG'.2.2
      obtain ⟨e₁, e₂⟩ := hinj σ _ hi _ hi' (t.2.2 * l - t.2.1) (by omega)
        (t'.2.2 * l - t'.2.1) (by omega) heq
      have hl : ∀ r a, a < l → 1 ≤ r → a < r * l := fun r a ha hr =>
        ha.trans_le (Nat.le_mul_of_pos_left l hr)
      have k₁ := hl _ _ ha hG.1
      have k₂ := hl _ _ ha' hG'.1
      -- the index of the piece and the offset are those of the quotient with remainder
      have key : ∀ p p' a a' : ℕ, a < l → a' < l → a < p * l → a' < p' * l →
          p * l - a = p' * l - a' → p = p' := by
        intro p p' a a' ha ha' h₁ h₂ e
        have u : p * l < (p' + 1) * l := by rw [add_one_mul]; omega
        have v : p' * l < (p + 1) * l := by rw [add_one_mul]; omega
        have u' := Nat.lt_of_mul_lt_mul_right u
        have v' := Nat.lt_of_mul_lt_mul_right v
        omega
      have e₃ := key _ _ _ _ ha ha' k₁ k₂ e₂
      have e₄ : t.2.1 = t'.2.1 := by
        rw [e₃] at e₂ k₁
        omega
      exact Prod.ext e₁ (Prod.ext e₄ e₃)
    have himage : S.image f ⊆ Z := by
      intro y hy
      obtain ⟨t, ht, rfl⟩ := mem_image.mp hy
      obtain ⟨hi, -, hG⟩ := hmem t ht
      exact hZ _ hi σ _ hG.2.1 hG.2.2
    have e : (∑ i ∈ range T, ∑ a ∈ range l, ∑ p ∈ range m,
        if G i σ a p then A * E (x i σ (p * l - a)) else 0) = ∑ t ∈ S, A * E (f t) := by
      rw [hS, sum_filter, sum_product]
      exact sum_congr rfl fun i _ => (sum_product (range l) (range m) fun t =>
        if G i σ t.1 t.2 then A * E (x i σ (t.2 * l - t.1)) else 0).symm
    rw [e, ← mul_sum, ← sum_image (g := f) (f := E) hInj]
    exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg himage fun y _ _ => hE y) hA
  calc ∑ i ∈ range T, ∑ a ∈ range l, ∑ σ, ∑ p ∈ range m, w i σ a p
      ≤ ∑ i ∈ range T, ∑ a ∈ range l, ∑ σ : Fin M,
          ((∑ p ∈ range m, if G i σ a p then A * E (x i σ (p * l - a)) else 0) +
            (2 * h + 1 : ℕ) * B) :=
        sum_le_sum fun i hi => sum_le_sum fun a ha => sum_le_sum fun σ _ => hsplit i hi a ha σ
    _ = (∑ σ : Fin M, ∑ i ∈ range T, ∑ a ∈ range l, ∑ p ∈ range m,
          if G i σ a p then A * E (x i σ (p * l - a)) else 0) +
          T * l * M * ((2 * h + 1 : ℕ) * B) := by
        simp only [sum_add_distrib, sum_const, card_range, card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        congr 1
        · exact (sum_congr rfl fun i _ => sum_comm).trans sum_comm
        · ring
    _ ≤ M * (A * ∑ y ∈ Z, E y) + T * l * M * ((2 * h + 1 : ℕ) * B) := by
        refine add_le_add ((sum_le_sum fun σ _ => hgoodsum σ).trans_eq ?_) le_rfl
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

end SigmaModel.GapStripEntropy
