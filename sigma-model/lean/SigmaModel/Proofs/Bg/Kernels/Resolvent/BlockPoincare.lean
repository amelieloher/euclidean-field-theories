module

public import SigmaModel.Statements.Bg.Kernels.BlockPoincare
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Convex.Mul
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FinCases
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Weighted block Poincaré inequalities

`BlockPoincare` and `SquareBlockPoincare` at L2334 and L6663–L6667.

-/

public section

namespace SigmaModel.Bg

private lemma weighted_fluctuation_le {ι V : Type} [Fintype ι]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (w : ι → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hw1 : ∑ x, w x = 1) (f : ι → V) (x : ι) :
    ‖f x - (∑ y, w y • f y)‖ ^ 2 ≤ ∑ y, w y * ‖f x - f y‖ ^ 2 := by
  let mean := ∑ y, w y • f y
  change ‖f x - mean‖ ^ 2 ≤ _
  have hdiff : f x - mean = ∑ y, w y • (f x - f y) := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw1, one_smul, mean]
  have hnorm : ‖f x - mean‖ ≤ ∑ y, w y * ‖f x - f y‖ := by
    rw [hdiff]
    refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun y _ => ?_)
    rw [norm_smul, Real.norm_of_nonneg (hw y)]
  calc
    _ ≤ (∑ y, w y * ‖f x - f y‖) ^ 2 := by gcongr
    _ ≤ _ := by
      simpa using (convexOn_pow 2).map_sum_le (t := Finset.univ) (w := w)
        (p := fun y => ‖f x - f y‖) (fun y _ => hw y) hw1 (fun _ _ => norm_nonneg _)

theorem BlockPoincare.proof : BlockPoincare.Stmt := by
  intro ι E V _ _ _ _ ends D w hw hw1 hpath f mean energy
  have hpair : ∀ x y, ‖f x - f y‖ ^ 2 ≤ D * energy := by
    intro x y
    obtain ⟨k, v, edge, hk, h0, h1, hv⟩ := hpath x y
    have htel : f (v (Fin.last k)) - f (v 0)
        = ∑ j : Fin k, (f (v j.succ) - f (v j.castSucc)) := by
      have := Fin.sum_univ_castSucc (fun j : Fin (k + 1) => f (v j))
      have := Fin.sum_univ_succ (fun j : Fin (k + 1) => f (v j))
      rw [Finset.sum_sub_distrib]
      rw [eq_sub_iff_add_eq, sub_add_eq_add_sub, sub_eq_iff_eq_add]
      simp_all [add_comm]
    have hstep : ∀ j : Fin k, ‖f (v j.succ) - f (v j.castSucc)‖ ^ 2 =
        ‖f (ends (edge j)).1 - f (ends (edge j)).2‖ ^ 2 := by
      intro j
      rcases hv j with h | h <;> rw [h]
      rw [norm_sub_rev]
    rw [← h0, ← h1, norm_sub_rev, htel]
    calc ‖∑ j : Fin k, (f (v j.succ) - f (v j.castSucc))‖ ^ 2
        ≤ (∑ j : Fin k, ‖f (v j.succ) - f (v j.castSucc)‖) ^ 2 := by
          gcongr
          exact norm_sum_le _ _
      _ ≤ (Finset.univ : Finset (Fin k)).card *
          ∑ j : Fin k, ‖f (v j.succ) - f (v j.castSucc)‖ ^ 2 :=
          sq_sum_le_card_mul_sum_sq
      _ = k * ∑ j : Fin k, ‖f (ends (edge j)).1 - f (ends (edge j)).2‖ ^ 2 := by simp [hstep]
      _ ≤ D * energy := by
          have h2 : ∑ j : Fin k, ‖f (ends (edge j)).1 - f (ends (edge j)).2‖ ^ 2 ≤ energy := by
            rw [← Finset.sum_map Finset.univ edge (fun e => ‖f (ends e).1 - f (ends e).2‖ ^ 2)]
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ =>
              sq_nonneg _
          have h3 : (0 : ℝ) ≤ ∑ j : Fin k, ‖f (ends (edge j)).1 - f (ends (edge j)).2‖ ^ 2 :=
            Finset.sum_nonneg fun _ _ => sq_nonneg _
          exact mul_le_mul (by exact_mod_cast hk) h2 h3 (by positivity)
  have hone : ∀ x, ‖f x - mean‖ ^ 2 ≤ D * energy := by
    intro x
    calc
      ‖f x - mean‖ ^ 2 ≤ ∑ y, w y * ‖f x - f y‖ ^ 2 :=
        weighted_fluctuation_le w hw hw1 f x
      _ ≤ ∑ y, w y * (D * energy) := by gcongr with y; exacts [hw y, hpair x y]
      _ = D * energy := by rw [← Finset.sum_mul, hw1, one_mul]
  refine ⟨?_, ?_⟩
  · calc ∑ x, ‖f x - mean‖ ^ 2 ≤ ∑ _x : ι, D * energy :=
        Finset.sum_le_sum fun x _ => hone x
      _ = _ := by simp [mul_assoc]
  · calc ∑ x, ‖f x‖ ^ 2 ≤ ∑ _x : ι, 2 * (D * energy + ‖mean‖ ^ 2) := by
          refine Finset.sum_le_sum fun x _ => ?_
          have h1 : ‖f x‖ ≤ ‖f x - mean‖ + ‖mean‖ := by
            simpa using norm_add_le (f x - mean) mean
          nlinarith [hone x, norm_nonneg (f x), norm_nonneg (f x - mean), norm_nonneg mean,
            sq_nonneg (‖f x - mean‖ - ‖mean‖)]
      _ = _ := by simp; ring

private lemma lineEnergy_bound {n : ℕ} {V : Type} [NormedAddCommGroup V]
    (f : Fin (n + 1) → V) (i j : Fin (n + 1)) :
    ‖f i - f j‖ ^ 2 ≤ (n + 1 : ℝ) * ∑ k : Fin (n + 1),
      if h : (k : ℕ) + 1 < n + 1 then ‖f ⟨k + 1, h⟩ - f k‖ ^ 2 else 0 := by
  let g (k : ℕ) := f ⟨min k n, by omega⟩
  have hg (k : ℕ) (hk : k < n + 1) : g k = f ⟨k, hk⟩ := by
    exact congrArg f (Fin.ext (min_eq_left (Nat.le_of_lt_succ hk)))
  let d (k : ℕ) := ‖g (k + 1) - g k‖ ^ 2
  have hordered (u v : Fin (n + 1)) (huv : u ≤ v) :
      ‖f v - f u‖ ^ 2 ≤ (n + 1 : ℝ) * ∑ k : Fin (n + 1),
        if h : (k : ℕ) + 1 < n + 1 then ‖f ⟨k + 1, h⟩ - f k‖ ^ 2 else 0 := by
    let s := Finset.Ico (u : ℕ) v
    have htel : ∑ k ∈ s, (g (k + 1) - g k) = f v - f u := by
      rw [Finset.sum_Ico_eq_sub _ huv, Finset.sum_range_sub, Finset.sum_range_sub,
        hg v v.isLt, hg u u.isLt]
      abel
    let e (k : ℕ) := if h : k + 1 < n + 1 then
      ‖f ⟨k + 1, h⟩ - f ⟨k, by omega⟩‖ ^ 2 else 0
    have henergy : ∑ k ∈ s, d k ≤ ∑ k ∈ Finset.range (n + 1), e k := by
      have hsub : s ⊆ Finset.range (n + 1) := by
        intro k hk
        exact Finset.mem_range.mpr ((Finset.mem_Ico.mp hk).2.trans v.isLt)
      calc
        _ = ∑ k ∈ s, e k := by
          refine Finset.sum_congr rfl fun k hk => ?_
          have h : k + 1 < n + 1 := by have := (Finset.mem_Ico.mp hk).2; omega
          simp only [e, dite_eq_left h, d, hg (k + 1) h, hg k (by omega)]
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => by
          dsimp [e]
          split <;> positivity
    rw [← Fin.sum_univ_eq_sum_range e] at henergy
    rw [← htel]
    calc
      _ ≤ (∑ k ∈ s, ‖g (k + 1) - g k‖) ^ 2 := by
        gcongr
        exact norm_sum_le _ _
      _ ≤ (s.card : ℝ) * ∑ k ∈ s, d k := sq_sum_le_card_mul_sum_sq
      _ ≤ _ := by
        apply mul_le_mul _ henergy (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
        exact_mod_cast (show s.card ≤ n + 1 by
          simp [s, Nat.card_Ico]
          omega)
  rcases le_total i j with h | h
  · rw [norm_sub_rev]
    exact hordered i j h
  · exact hordered j i h

private noncomputable def forwardEnergy {n : ℕ} {V : Type} [NormedAddCommGroup V]
    (f : Fin (n + 1) → V) (i : Fin (n + 1)) : ℝ :=
  if h : (i : ℕ) + 1 < n + 1 then ‖f ⟨i + 1, h⟩ - f i‖ ^ 2 else 0

private lemma square_pair_sum {n : ℕ} {V : Type} [NormedAddCommGroup V]
    (f : Fin (n + 1) → Fin (n + 1) → V) :
    (∑ i, ∑ j, ∑ k, ∑ l, ‖f i j - f k l‖ ^ 2) ≤
      2 * (n + 1 : ℝ) ^ 4 *
        ((∑ j, ∑ i, forwardEnergy (fun i => f i j) i) +
          (∑ k, ∑ l, forwardEnergy (f k) l)) := by
  let E₀ (j : Fin (n + 1)) := ∑ i, forwardEnergy (fun i => f i j) i
  let E₁ (k : Fin (n + 1)) := ∑ l, forwardEnergy (f k) l
  have hp (i j k l : Fin (n + 1)) :
      ‖f i j - f k l‖ ^ 2 ≤ 2 * (n + 1 : ℝ) * (E₀ j + E₁ k) := by
    have h₀ : ‖f i j - f k j‖ ^ 2 ≤ (n + 1 : ℝ) * E₀ j :=
      lineEnergy_bound (fun i => f i j) i k
    have h₁ : ‖f k j - f k l‖ ^ 2 ≤ (n + 1 : ℝ) * E₁ k :=
      lineEnergy_bound (f k) j l
    have ht : ‖f i j - f k l‖ ≤ ‖f i j - f k j‖ + ‖f k j - f k l‖ := by
      simpa only [sub_add_sub_cancel] using norm_add_le (f i j - f k j) (f k j - f k l)
    calc
      _ ≤ (‖f i j - f k j‖ + ‖f k j - f k l‖) ^ 2 := by gcongr
      _ ≤ _ := by nlinarith [sq_nonneg (‖f i j - f k j‖ - ‖f k j - f k l‖)]
  calc
    _ ≤ ∑ _i : Fin (n + 1), ∑ j, ∑ k, ∑ _l : Fin (n + 1),
          2 * (n + 1 : ℝ) * (E₀ j + E₁ k) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
          Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => hp i j k l
    _ = _ := by
      change _ = 2 * (n + 1 : ℝ) ^ 4 * ((∑ j, E₀ j) + (∑ k, E₁ k))
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.mul_sum]
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.mul_sum, Nat.cast_succ]
      ring

private lemma sum_square {n : ℕ} (p : (Fin 2 → Fin (n + 1)) → ℝ) :
    ∑ x, p x = ∑ i, ∑ j, p ![i, j] := by
  rw [← Fintype.sum_prod_type (fun ij => p ![ij.1, ij.2])]
  refine Fintype.sum_equiv (finTwoArrowEquiv _) _ _ fun x => congrArg p ?_
  funext μ
  fin_cases μ <;> rfl

private lemma square_energy {n : ℕ} {V : Type} [NormedAddCommGroup V]
    (f : (Fin 2 → Fin (n + 1)) → V) :
    (∑ x, ∑ μ, if h : (x μ : ℕ) + 1 < n + 1 then
      ‖f (Function.update x μ ⟨(x μ : ℕ) + 1, h⟩) - f x‖ ^ 2 else 0) =
    (∑ j, ∑ i, forwardEnergy (fun i => f ![i, j]) i) +
      (∑ i, ∑ j, forwardEnergy (fun j => f ![i, j]) j) := by
  rw [sum_square]
  simp only [Fin.sum_univ_two, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    change (if h : (i : ℕ) + 1 < n + 1 then
      ‖f (Function.update ![i, j] 0 ⟨(i : ℕ) + 1, h⟩) - f ![i, j]‖ ^ 2 else 0) = _
    unfold forwardEnergy
    split <;> rename_i h
    · have he : Function.update ![i, j] 0 ⟨(i : ℕ) + 1, h⟩ = ![⟨(i : ℕ) + 1, h⟩, j] := by
        funext μ
        fin_cases μ <;> simp
      rw [he]
    · rfl
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    change (if h : (j : ℕ) + 1 < n + 1 then
      ‖f (Function.update ![i, j] 1 ⟨(j : ℕ) + 1, h⟩) - f ![i, j]‖ ^ 2 else 0) = _
    unfold forwardEnergy
    split <;> rename_i h
    · have he : Function.update ![i, j] 1 ⟨(j : ℕ) + 1, h⟩ = ![i, ⟨(j : ℕ) + 1, h⟩] := by
        funext μ
        fin_cases μ <;> simp
      rw [he]
    · rfl

theorem SquareBlockPoincare.proof : SquareBlockPoincare.Stmt := by
  intro A hA L V _ _ S w hw hw1 f mean energy
  let N := (L + 1 : ℝ)
  have hN : 0 < N := by dsimp [N]; positivity
  have hcard : (Fintype.card S : ℝ) = N ^ 2 := by
    rw [Fintype.card_congr (finTwoArrowEquiv (Fin (L + 1)))]
    simp [N, sq]
  have hpairs : (∑ x : S, ∑ y : S, ‖f x - f y‖ ^ 2) ≤ 2 * N ^ 4 * energy := by
    change (∑ x : Fin 2 → Fin (L + 1), ∑ y : Fin 2 → Fin (L + 1),
      ‖f x - f y‖ ^ 2) ≤ _
    simp_rw [sum_square]
    rw [show energy = _ from square_energy f]
    exact square_pair_sum (fun i j => f ![i, j])
  have hfluct : (∑ x : S, ‖f x - mean‖ ^ 2) ≤ 2 * A * N ^ 2 * energy := by
    calc
      _ ≤ ∑ x : S, ∑ y : S, w y * ‖f x - f y‖ ^ 2 :=
        Finset.sum_le_sum fun x _ => weighted_fluctuation_le w (fun y => (hw y).1) hw1 f x
      _ ≤ ∑ x : S, ∑ y : S, (A / N ^ 2) * ‖f x - f y‖ ^ 2 :=
        Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun y _ =>
          mul_le_mul_of_nonneg_right (hw y).2 (sq_nonneg _)
      _ = (A / N ^ 2) * ∑ x : S, ∑ y : S, ‖f x - f y‖ ^ 2 := by
        simp only [Finset.mul_sum]
      _ ≤ (A / N ^ 2) * (2 * N ^ 4 * energy) :=
        mul_le_mul_of_nonneg_left hpairs (by positivity)
      _ = _ := by field_simp
  refine ⟨hfluct, ?_⟩
  calc
    _ ≤ ∑ x : S, (2 * ‖f x - mean‖ ^ 2 + 2 * ‖mean‖ ^ 2) := by
      refine Finset.sum_le_sum fun x _ => ?_
      have hnorm : ‖f x‖ ≤ ‖f x - mean‖ + ‖mean‖ := by
        simpa using norm_add_le (f x - mean) mean
      calc
        _ ≤ (‖f x - mean‖ + ‖mean‖) ^ 2 := by gcongr
        _ ≤ _ := by nlinarith [sq_nonneg (‖f x - mean‖ - ‖mean‖)]
    _ = 2 * (∑ x : S, ‖f x - mean‖ ^ 2) + N ^ 2 * (2 * ‖mean‖ ^ 2) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, hcard]
    _ ≤ _ := by dsimp only [N] at *; linarith

end SigmaModel.Bg
