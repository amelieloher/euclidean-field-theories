module

public import SigmaModel.Proofs.Screen.PairWedge.Geometry
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Symmetric product cutoffs and the uniform multiplier budgets of L5918–L5923. -/

public section

namespace SigmaModel.ScreenPairWedge

open FormCalc

variable {t w ell : ℕ} {X : Finset (Site t w)} {T : Finset (Finset (Site t w))}

noncomputable section

@[expose] def pairχ (F : TileFamily X ell T) (D E : T) (l : Fin 2 → Site t w) : ℝ :=
  tileCutoff F D (l 0) * tileCutoff F E (l 1) +
    tileCutoff F E (l 0) * tileCutoff F D (l 1)

theorem pairχ_symm (F : TileFamily X ell T) (D E : T)
    (σ : Equiv.Perm (Fin 2)) (l : Fin 2 → Site t w) :
    pairχ F D E (l ∘ σ) = pairχ F D E l := by
  have h₀ : σ 0 = 0 ∨ σ 0 = 1 := by omega
  have h₁ : σ 1 = 0 ∨ σ 1 = 1 := by omega
  rcases h₀ with h₀ | h₀ <;> rcases h₁ with h₁ | h₁
  · exact False.elim (by have := σ.injective (h₀.trans h₁.symm); omega)
  · simp [pairχ, h₀, h₁]
  · simp only [pairχ, Function.comp_apply, h₀, h₁]
    ring
  · exact False.elim (by have := σ.injective (h₀.trans h₁.symm); omega)

theorem tileCutoff_zero (F : TileFamily X ell T) (he : 0 < ell) (D : T)
    {x : Site t w} (hx : x ∈ X) (h : x ∉ enlargement F D) :
    tileCutoff F D x = 0 := by
  by_contra hn
  exact h (Finset.mem_filter.mpr ⟨hx, by exact_mod_cast tileCutoff_near F he D hn⟩)

theorem pairχ_support (F : TileFamily X ell T) (he : 0 < ell) (D E : T)
    (l : Fin 2 → Site t w) (hX : ∀ k, l k ∈ X)
    (h : ∃ k, l k ∉ enlargement F D ∪ enlargement F E) :
    pairχ F D E l = 0 := by
  obtain ⟨k, hk⟩ := h
  have hd := tileCutoff_zero F he D (hX k) (fun h => hk (Finset.mem_union_left _ h))
  have hE := tileCutoff_zero F he E (hX k) (fun h => hk (Finset.mem_union_right _ h))
  have hk' : k = 0 ∨ k = 1 := by omega
  rcases hk' with rfl | rfl <;> simp [pairχ, hd, hE]

theorem pairχ_cross (F : TileFamily X ell T) (he : 0 < ell) (D E : T)
    (hd : Disjoint (enlargement F D) (enlargement F E))
    (l : Fin 2 → Site t w) (hX : ∀ k, l k ∈ X)
    (h : l 0 ∈ enlargement F D ↔ l 1 ∈ enlargement F D) :
    pairχ F D E l = 0 := by
  by_cases hl : l 0 ∈ enlargement F D
  · have h₀ := tileCutoff_zero F he E (hX 0) (Finset.disjoint_left.mp hd hl)
    have h₁ := tileCutoff_zero F he E (hX 1) (Finset.disjoint_left.mp hd (h.mp hl))
    simp [pairχ, h₀, h₁]
  · have h₀ := tileCutoff_zero F he D (hX 0) hl
    have h₁ := tileCutoff_zero F he D (hX 1) (fun h₁ => hl (h.mpr h₁))
    simp [pairχ, h₀, h₁]

theorem pairχ_one (F : TileFamily X ell T) (he : 0 < ell) (D E : T)
    (hd : Disjoint (enlargement F D) (enlargement F E))
    (l : Fin 2 → Site t w)
    (h : (l 0 ∈ D.val ∧ l 1 ∈ E.val) ∨ (l 1 ∈ D.val ∧ l 0 ∈ E.val)) :
    pairχ F D E l = 1 := by
  have h' (x : Site t w) (hx : x ∈ D.val) :
      tileCutoff F D x = 1 ∧ tileCutoff F E x = 0 :=
    ⟨tileCutoff_one F he D hx,
      tileCutoff_zero F he E (F.sub D hx)
        (Finset.disjoint_left.mp hd (tile_sub_enlargement F D hx))⟩
  have h'' (x : Site t w) (hx : x ∈ E.val) :
      tileCutoff F E x = 1 ∧ tileCutoff F D x = 0 :=
    ⟨tileCutoff_one F he E hx,
      tileCutoff_zero F he D (F.sub E hx)
        (Finset.disjoint_left.mp hd.symm (tile_sub_enlargement F E hx))⟩
  rcases h with ⟨h0, h1⟩ | ⟨h1, h0⟩
  · simp [pairχ, (h' _ h0).1, (h' _ h0).2, (h'' _ h1).1, (h'' _ h1).2]
  · simp [pairχ, (h' _ h1).1, (h' _ h1).2, (h'' _ h0).1, (h'' _ h0).2]

private theorem sum_pair_sq {I J : Type} [Fintype I] [Fintype J]
    (e : I → J × J) (he : Function.Injective e) (f g : J → ℝ) :
    ∑ i, (f (e i).1 * g (e i).2 + f (e i).2 * g (e i).1) ^ 2 ≤
      4 * (∑ j, f j ^ 2) * ∑ j, g j ^ 2 := by
  classical
  calc
    _ ≤ ∑ z : J × J, (f z.1 * g z.2 + f z.2 * g z.1) ^ 2 :=
      Finset.sum_le_sum_of_injOn e he.injOn (Finset.subset_univ _) (fun _ _ => le_rfl)
        (fun _ _ _ => sq_nonneg _)
    _ ≤ ∑ z : J × J, 2 * ((f z.1 * g z.2) ^ 2 + (f z.2 * g z.1) ^ 2) :=
      Finset.sum_le_sum fun z _ => by nlinarith [sq_nonneg (f z.1 * g z.2 - f z.2 * g z.1)]
    _ = _ := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
      have h₁ : ∑ z : J × J, (f z.1 * g z.2) ^ 2 = (∑ j, f j ^ 2) * ∑ j, g j ^ 2 := by
        simp_rw [mul_pow, Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul]
      have h₂ : ∑ z : J × J, (f z.2 * g z.1) ^ 2 = (∑ j, f j ^ 2) * ∑ j, g j ^ 2 := by
        simp_rw [mul_pow, Fintype.sum_prod_type, ← Finset.sum_mul, ← Finset.mul_sum]
      rw [h₁, h₂]
      ring

theorem pairχ_sq (F : TileFamily X ell T) (he : 0 < ell) {I : Type} [Fintype I]
    (e : I → T × T) (hi : Function.Injective e) (l : Fin 2 → Site t w) :
    ∑ i, pairχ F (e i).1 (e i).2 l ^ 2 ≤ 4 * 225 ^ 2 := by
  refine (sum_pair_sq e hi (fun D => tileCutoff F D (l 0))
    (fun D => tileCutoff F D (l 1))).trans ?_
  calc
    _ ≤ (4 : ℝ) * 225 * 225 :=
      mul_le_mul (mul_le_mul_of_nonneg_left (tileCutoff_sum_sq F he (l 0)) (by norm_num))
        (tileCutoff_sum_sq F he (l 1)) (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)
    _ = _ := by ring

theorem pairχ_diff (F : TileFamily X ell T) (he : 0 < ell) {I : Type} [Fintype I]
    (e : I → T × T) (hi : Function.Injective e) {x y : Site t w} (hxy : siteDist x y = 1)
    (l : Fin 1 → Site t w) :
    ∑ i, (pairχ F (e i).1 (e i).2 (Fin.cons x l) -
      pairχ F (e i).1 (e i).2 (Fin.cons y l)) ^ 2 ≤ (1000 / ell : ℝ) ^ 2 := by
  have hd (i : I) : pairχ F (e i).1 (e i).2 (Fin.cons x l) -
      pairχ F (e i).1 (e i).2 (Fin.cons y l) =
      (tileCutoff F (e i).1 x - tileCutoff F (e i).1 y) * tileCutoff F (e i).2 (l 0) +
      (tileCutoff F (e i).2 x - tileCutoff F (e i).2 y) * tileCutoff F (e i).1 (l 0) := by
    simp only [pairχ, Fin.cons_zero, Fin.cons_one]
    ring
  simp_rw [hd]
  refine (sum_pair_sq e hi (fun D => tileCutoff F D x - tileCutoff F D y)
    (fun D => tileCutoff F D (l 0))).trans ?_
  calc
    _ ≤ 4 * (450 * (1 / ell : ℝ) ^ 2) * 225 := by
      gcongr
      · exact tileCutoff_sum_diff F he hxy
      · exact tileCutoff_sum_sq F he (l 0)
    _ ≤ _ := by
      rw [show (1000 / (ell : ℝ)) ^ 2 = 1000 ^ 2 * (1 / ell : ℝ) ^ 2 by ring]
      nlinarith only [sq_nonneg (1 / (ell : ℝ))]

end

end SigmaModel.ScreenPairWedge
