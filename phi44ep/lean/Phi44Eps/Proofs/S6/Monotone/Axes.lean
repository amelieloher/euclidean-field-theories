module

public import Phi44Eps.Statements.S6.BubbleStatements
public import Phi44Eps.Statements.S6.Reflection
import Phi44Eps.Proofs.S5.FreeInequalities.Inequalities
import Phi44Eps.Proofs.S6.Monotone.Reflection
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Normed.Group.Constructions

/-!
# Monotonicity of the two-point function (paper, Lemma 6.8, line 1536)

`IsReflectionMonotone G` collects what the proof reads: `G ≥ 0`, `G` is invariant under the lattice reflections that fix the origin, and `G(ϑy) ≤ G(y)` if `y` and the origin are
strictly on the same side. The three claims follow for every such `G`.

* `apply_le_of_abs_le`: the reflections in `x_i = k + ½` give the first claim, one step at a time.
* `axis_le`: the reflections in `x_i - x_j = k` move the coordinates to one axis.
* `le_average`: the cube `{0 ≤ x_i ≤ l/3}` has more than `(l/3)³` sites, and `G ≥ G(le₁)` there. So the constant is `27`.
-/

public section

open Finset
open scoped ENNReal

namespace Phi44Eps.Proofs

namespace TwoPointFold

/-- The properties of `G_R` that the proof of Lemma 6.8 uses. -/
structure IsReflectionMonotone (G : Site → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ G x
  symm : ∀ P : LatticePlane, P.reflect 0 = 0 → ∀ x, G (P.reflect x) = G x
  reflect_le : ∀ (P : LatticePlane) (y : Site), P.SameSide 0 y → G (P.reflect y) ≤ G y

namespace IsReflectionMonotone

variable {G : Site → ℝ} (hG : IsReflectionMonotone G)
include hG

/-! ### Monotonicity in the coordinates -/

private theorem update_succ_le (z : Site) (i : Fin 3) (hz : 0 ≤ z i) : G (Function.update z i (z i + 1)) ≤ G z := by
  have h : (LatticePlane.coord i (2 * z i + 1)).reflect z = Function.update z i (z i + 1) := by
    funext k
    by_cases hk : k = i
    · subst hk; simp only [LatticePlane.reflect, ite_true, Function.update_self]; ring
    · simp only [LatticePlane.reflect, hk, ite_false, ne_eq, not_false_eq_true, Function.update_of_ne]
  rw [← h]
  refine hG.reflect_le _ z ?_
  simp only [LatticePlane.SameSide, LatticePlane.height, Pi.zero_apply]
  exact mul_pos_of_neg_of_neg (by omega) (by omega)

private theorem update_le (z : Site) (i : Fin 3) (hz : 0 ≤ z i) {b : ℤ} (hb : z i ≤ b) : G (Function.update z i b) ≤ G z := by
  induction b, hb using Int.leInduction with
  | base => rw [Function.update_eq_self]
  | succ n hn ih =>
    refine le_trans ?_ ih
    have := hG.update_succ_le (Function.update z i n) i (by rw [Function.update_self]; omega)
    simpa only [Function.update_self, Function.update_idem] using this

private theorem update_abs (z : Site) (i : Fin 3) : G (Function.update z i |z i|) = G z := by
  rcases abs_choice (z i) with h | h
  · rw [h, Function.update_eq_self]
  · have h1 : (LatticePlane.coord i 0).reflect z = Function.update z i |z i| := by
      funext k
      by_cases hk : k = i
      · subst hk; simp [LatticePlane.reflect, h]
      · simp [LatticePlane.reflect, hk]
    rw [← h1]
    refine hG.symm _ ?_ z
    funext k
    simp [LatticePlane.reflect]

private theorem apply_abs (x : Site) : G (fun k => |x k|) = G x := by
  have h : (fun k => |x k|) = Function.update (Function.update (Function.update x 0 |x 0|) 1 |x 1|) 2 |x 2| := by
    funext k
    fin_cases k <;> simp [Function.update]
  have h2 := hG.update_abs (Function.update (Function.update x 0 |x 0|) 1 |x 1|) 2
  have h1 := hG.update_abs (Function.update x 0 |x 0|) 1
  simp only [ne_eq, Fin.reduceEq, not_false_eq_true, Function.update_of_ne] at h1 h2
  rw [h, h2, h1, hG.update_abs]

private theorem apply_le_of_le {x y : Site} (hx : ∀ i, 0 ≤ x i) (h : ∀ i, x i ≤ y i) : G y ≤ G x := by
  have hy : y = Function.update (Function.update (Function.update x 0 (y 0)) 1 (y 1)) 2 (y 2) := by
    funext k
    fin_cases k <;> simp [Function.update]
  rw [hy]
  refine (hG.update_le _ 2 ?_ ?_).trans ((hG.update_le _ 1 ?_ ?_).trans (hG.update_le x 0 (hx 0) (h 0)))
  · simpa [Function.update] using hx 2
  · simpa [Function.update] using h 2
  · simpa [Function.update] using hx 1
  · simpa [Function.update] using h 1

/-- The first claim of Lemma 6.8. -/
theorem apply_le_of_abs_le {x y : Site} (h : ∀ i, |x i| ≤ |y i|) : G y ≤ G x := by
  rw [← hG.apply_abs x, ← hG.apply_abs y]
  exact hG.apply_le_of_le (fun i => abs_nonneg _) h

/-! ### Comparison with the axis -/

private theorem swap (i j : Fin 3) (hij : i ≠ j) (x : Site) : G (x ∘ Equiv.swap i j) = G x := by
  have h : (LatticePlane.diag i j hij 0).reflect x = x ∘ Equiv.swap i j := by
    funext k
    by_cases hk : k = i
    · subst hk; simp [LatticePlane.reflect]
    · by_cases hk' : k = j
      · subst hk'; simp [LatticePlane.reflect, hk]
      · simp [LatticePlane.reflect, hk, hk', Equiv.swap_apply_of_ne_of_ne hk hk']
  rw [← h]
  refine hG.symm _ ?_ x
  funext k
  simp [LatticePlane.reflect]

/-- `G(a + b, 0, c) ≤ G(a, b, c)`. -/
private theorem merge_le {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) (c : ℤ) : G ![a + b, 0, c] ≤ G ![a, b, c] := by
  rcases ha.eq_or_lt with rfl | ha
  · refine le_of_eq ?_
    rw [← hG.swap 0 1 (by decide), zero_add]
    congr 1
    funext k
    fin_cases k <;> simp [Equiv.swap_apply_def]
  rcases hb.eq_or_lt with rfl | hb
  · rw [add_zero]
  have h : (LatticePlane.diag 0 1 (by decide) a).reflect ![a, b, c] = ![a + b, 0, c] := by
    funext k
    fin_cases k <;> simp [LatticePlane.reflect, add_comm]
  rw [← h]
  refine hG.reflect_le _ _ ?_
  simp only [LatticePlane.SameSide, LatticePlane.height, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact mul_pos_of_neg_of_neg (by omega) (by omega)

/-- The second claim of Lemma 6.8. -/
theorem axis_le {l : ℕ} {x : Site} (h : ∑ i, |x i| ≤ (l : ℤ)) : G (Pi.single 0 (l : ℤ)) ≤ G x := by
  have h0 := abs_nonneg (x 0)
  have h1 := abs_nonneg (x 1)
  have h2 := abs_nonneg (x 2)
  rw [Fin.sum_univ_three] at h
  have hx : (fun k => |x k|) = ![|x 0|, |x 1|, |x 2|] := by
    funext k
    fin_cases k <;> rfl
  have hs : G ![|x 0| + |x 1|, |x 2|, 0] = G ![|x 0| + |x 1|, 0, |x 2|] := by
    rw [← hG.swap 1 2 (by decide)]
    congr 1
    funext k
    fin_cases k <;> simp [Equiv.swap_apply_def]
  rw [← hG.apply_abs x, hx]
  refine le_trans ?_ (hG.merge_le h0 h1 |x 2|)
  rw [← hs]
  refine le_trans (hG.apply_le_of_le (fun i => ?_) fun i => ?_) (hG.merge_le (add_nonneg h0 h1) h2 0)
  · fin_cases i <;> simp
    omega
  · fin_cases i <;> simp
    omega

/-! ### The average over a box -/

private theorem single_eq (i : Fin 3) (n : ℤ) : G (Pi.single i n) = G (Pi.single 0 n) := by
  by_cases hi : i = 0
  · rw [hi]
  rw [← hG.swap i 0 hi]
  congr 1
  funext k
  simp only [Function.comp_apply, Pi.single_apply]
  congr 1
  rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_left]

/-- The third claim of Lemma 6.8. -/
theorem le_average {l : ℕ} {x : Site} (hl : 1 ≤ l) (hx : (l : ℝ) ≤ siteSupNorm x) : G x ≤ 27 / (l : ℝ) ^ 3 * ∑ y ∈ box l, G y := by
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  -- `G(x) ≤ G(le₁)`
  have h1 : G x ≤ G (Pi.single 0 (l : ℤ)) := by
    obtain ⟨i, hi⟩ : ∃ i, (l : ℤ) ≤ |x i| := by
      by_contra! hc
      refine absurd hx (not_le.2 ((pi_norm_lt_iff hl0).2 fun i => ?_))
      rw [Int.norm_eq_abs]
      exact_mod_cast hc i
    rw [← hG.single_eq i]
    refine hG.apply_le_of_abs_le fun k => ?_
    by_cases hk : k = i
    · subst hk; simpa using hi
    · simp [hk]
  -- the small cube
  let S : Finset Site := Fintype.piFinset fun _ => Icc (0 : ℤ) (l / 3 : ℕ)
  have hS : S ⊆ box l := Fintype.piFinset_subset _ _ fun _ => Icc_subset_Icc (by omega) (by omega)
  have hcard : (#S : ℝ) = ((l / 3 : ℕ) + 1 : ℝ) ^ 3 := by
    have : #S = (l / 3 + 1) ^ 3 := by
      simp only [S, Fintype.card_piFinset, Int.card_Icc, prod_const, card_univ, Fintype.card_fin]
      congr 1
    rw [this]
    push_cast
    rfl
  have h2 : (#S : ℝ) * G (Pi.single 0 (l : ℤ)) ≤ ∑ y ∈ box l, G y := by
    rw [← nsmul_eq_mul]
    refine (card_nsmul_le_sum S _ _ fun y hy => hG.axis_le ?_).trans (sum_le_sum_of_subset_of_nonneg hS fun y _ _ => hG.nonneg y)
    have hy' (i : Fin 3) : |y i| ≤ (l / 3 : ℕ) := by
      have := mem_Icc.1 (Fintype.mem_piFinset.1 hy i)
      rw [abs_of_nonneg this.1]
      exact this.2
    have := hy' 0
    have := hy' 1
    have := hy' 2
    rw [Fin.sum_univ_three]
    omega
  have h3 : (l : ℝ) ^ 3 / 27 ≤ #S := by
    have h4 : (l : ℝ) / 3 ≤ (l / 3 : ℕ) + 1 := by
      have : l ≤ 3 * (l / 3 + 1) := by omega
      have : (l : ℝ) ≤ 3 * ((l / 3 : ℕ) + 1) := by exact_mod_cast this
      linarith
    rw [hcard]
    calc (l : ℝ) ^ 3 / 27 = ((l : ℝ) / 3) ^ 3 := by ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) h4 3
  have h5 : (l : ℝ) ^ 3 / 27 * G x ≤ ∑ y ∈ box l, G y :=
    (mul_le_mul h3 h1 (hG.nonneg _) (Nat.cast_nonneg _)).trans h2
  calc G x = 27 / (l : ℝ) ^ 3 * ((l : ℝ) ^ 3 / 27 * G x) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h5 (by positivity)

end IsReflectionMonotone

end TwoPointFold

open TwoPointFold

/-- **Lemma 6.8, Monotonicity** (`l.bubble.mono`, line 1536), with the constant `27`. -/
theorem twoPointMonotone : Phi44Eps.TwoPointMonotone.Stmt := by
  refine ⟨27, fun ε hε hε5 g hg lam hlam D hD => ?_⟩
  have hε' : ε ∈ Set.Icc (0 : ℝ) (1 / 5) := ⟨hε, hε5⟩
  have hgb : IsFerroParam g (-lam) := ⟨hg, fun h => neg_pos.2 (hlam h)⟩
  obtain ⟨hex, hrefl⟩ := twoPointReflection ε hε hε5 g hg lam hlam D hD
  have h0 (y : Site) : twoPoint (latticeLaw ε g lam D 0) (0 - y) = twoPoint (latticeLaw ε g lam D 0) y := twoPoint_sub hε' hgb hD 0 y
  have hG : IsReflectionMonotone (twoPoint (latticeLaw ε g lam D 0)) := by
    refine ⟨fun x => ?_, fun P hP x => twoPoint_reflect_zero hε' hgb hD hP x, fun P y h => ?_⟩
    · have h := ((freeStateInequalities g (-lam) _ hgb (isInteractionKernel_of_isCutoff hε' lam hD)).2.griffiths 2 0 ![0, x] ![]).1
      rwa [spinMoment_pair] at h
    · have := hrefl P 0 y h
      rwa [h0, h0] at this
  exact ⟨hex, fun x y h => hG.apply_le_of_abs_le h, fun l x h => hG.axis_le h, fun l x hl hx => hG.le_average hl hx⟩

end Phi44Eps.Proofs
