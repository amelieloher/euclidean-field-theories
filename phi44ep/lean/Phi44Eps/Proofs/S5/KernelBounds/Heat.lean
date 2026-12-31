module

public import Phi44Eps.Statements.S5.KernelStatements
import Phi44Eps.Proofs.Foundations.HeatLine.Basic
import Phi44Eps.Proofs.Foundations.HeatLine.Bounds
import Phi44Eps.Proofs.Foundations.HeatLine.Product
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp

/-!
# Bounds of the heat kernel of `ℤ³`

The target is `heatKernelBounds` (`paper/phi44eps.tex`, e.ferro.heat, line 970, and line 974). The heat kernel is the product of three heat kernels of `ℤ`, and a product of
lattice differences acts on each factor separately. So the bounds follow from those of `LineHeatKernel.partBounds`; the exponential factors combine since `|x| ≤ |x|₁`, and
the factorials since `(k+l)! ≤ 2^{k+l} k! l!`.
-/

public section

namespace Phi44Eps.Proofs

namespace KernelBounds

theorem abs_coord_le_siteNorm (x : Site) (k : Fin 3) : |(x k : ℝ)| ≤ siteNorm x := by
  rw [siteNorm_eq, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun k => (x k : ℝ) ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ k))

theorem siteNorm_le_sum (x : Site) : siteNorm x ≤ ∑ k, |(x k : ℝ)| := by
  rw [siteNorm_eq]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  simp only [Fin.sum_univ_three]
  nlinarith [sq_abs (x 0 : ℝ), sq_abs (x 1 : ℝ), sq_abs (x 2 : ℝ), mul_nonneg (abs_nonneg (x 0 : ℝ)) (abs_nonneg (x 1 : ℝ)),
    mul_nonneg (abs_nonneg (x 0 : ℝ)) (abs_nonneg (x 2 : ℝ)), mul_nonneg (abs_nonneg (x 1 : ℝ)) (abs_nonneg (x 2 : ℝ))]

theorem siteNorm_le_siteOneNorm (x : Site) : siteNorm x ≤ siteOneNorm x := by
  refine (siteNorm_le_sum x).trans (le_of_eq ?_)
  simp only [siteOneNorm, Nat.cast_sum, Nat.cast_natAbs, Int.cast_abs]

/-- The differences of a product of functions of one coordinate each. -/
private theorem iteratedLatticeDiff_prod (f : ℤ → ℝ) (dirs : List (Fin 3)) :
    iteratedLatticeDiff dirs (fun x : Site => ∏ k, f (x k)) = fun x : Site => ∏ k, (lineDiff^[dirs.count k] f) (x k) := by
  induction dirs with
  | nil => simp [iteratedLatticeDiff]
  | cons j l ih =>
    change latticeDiff j (iteratedLatticeDiff l _) = _
    rw [ih]
    funext x
    simp only [latticeDiff, Fin.prod_univ_three]
    fin_cases j <;> simp [Function.iterate_succ_apply', lineDiff] <;> ring

private theorem sum_count (dirs : List (Fin 3)) : ∑ k, dirs.count k = dirs.length := by
  induction dirs with
  | nil => simp
  | cons j l ih =>
    simp only [Fin.sum_univ_three] at ih ⊢
    fin_cases j <;> simp <;> omega

private theorem upper (k : ℕ) (a : ℝ) (ha : 0 < a) : ∃ C : ℝ, ∀ t : ℝ, 1 ≤ t → ∀ (x : Site) (dirs : List (Fin 3)), dirs.length = k →
    |iteratedLatticeDiff dirs (heatKernel t) x| ≤ C * t ^ (-((3 + k : ℝ) / 2)) * Real.exp (-(a * siteNorm x / √t)) := by
  choose C hC using fun j : ℕ => lineHeatKernelBounds.1 j a ha
  set M : ℝ := ∑ j ∈ Finset.range (k + 1), |C j| with hM
  have hM0 : 0 ≤ M := by positivity
  refine ⟨M ^ 3, fun t ht x dirs hd => ?_⟩
  have ht0 : 0 < t := one_pos.trans_le ht
  have hs : 0 < √t := Real.sqrt_pos.mpr ht0
  have hprod : heatKernel t = fun x : Site => ∏ j, lineHeatKernel t (x j) := funext (heatKernelProduct t)
  rw [hprod, iteratedLatticeDiff_prod, Finset.abs_prod]
  have hsum := sum_count dirs
  rw [hd] at hsum
  have h (j : Fin 3) : |(lineDiff^[dirs.count j] (lineHeatKernel t)) (x j)| ≤
      M * t ^ (-((1 + (dirs.count j : ℝ)) / 2)) * Real.exp (-(a * |(x j : ℝ)| / √t)) := by
    refine (hC _ t ht (x j)).trans ?_
    have hj : dirs.count j ∈ Finset.range (k + 1) := by
      rw [Finset.mem_range, Nat.lt_succ_iff, ← hsum]
      exact Finset.single_le_sum (f := fun j => dirs.count j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    have : C (dirs.count j) ≤ M :=
      (le_abs_self _).trans (Finset.single_le_sum (f := fun i => |C i|) (fun _ _ => abs_nonneg _) hj)
    gcongr
  refine (Finset.prod_le_prod₀ (fun j _ => abs_nonneg _) fun j _ => h j).trans ?_
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_sum,
    ← Real.rpow_sum_of_pos ht0]
  have he : ∑ j : Fin 3, -((1 + (dirs.count j : ℝ)) / 2) = -((3 + k : ℝ) / 2) := by
    rw [← hsum]
    simp only [Fin.sum_univ_three]
    push_cast
    ring
  rw [he]
  gcongr
  rw [Finset.sum_neg_distrib, neg_le_neg_iff, ← Finset.sum_div, ← Finset.mul_sum]
  gcongr
  exact siteNorm_le_sum x

/-- The lower bound, for all `t ≥ 1`. -/
theorem exists_le_heatKernel (a : ℝ) (ha : 0 < a) : ∃ c > (0 : ℝ), ∀ t : ℝ, 1 ≤ t → ∀ x : Site, siteNorm x ≤ a * √t →
    c * t ^ (-(3 / 2 : ℝ)) ≤ heatKernel t x := by
  obtain ⟨c, hc, h⟩ := lineHeatKernelBounds.2.1 a ha
  refine ⟨c ^ 3, by positivity, fun t ht x hx => ?_⟩
  have ht0 : 0 < t := one_pos.trans_le ht
  have hp : (t ^ (-(1 / 2) : ℝ)) ^ 3 = t ^ (-(3 / 2) : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le]
    norm_num
  rw [heatKernelProduct t x, ← hp, ← mul_pow]
  have hj := Finset.prod_le_prod₀ (s := Finset.univ) (f := fun _ : Fin 3 => c * t ^ (-(1 / 2) : ℝ))
    (fun j _ => by positivity) fun j _ => h t ht (x j) ((abs_coord_le_siteNorm x j).trans hx)
  rwa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hj

private theorem factorial_add_le (m n : ℕ) : (m + n).factorial ≤ 2 ^ (m + n) * (m.factorial * n.factorial) := by
  rw [← Nat.add_choose_mul_factorial_mul_factorial m n, mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.choose_le_two_pow _ _)

private theorem factorial_add_add_le (l m n : ℕ) :
    ((l + m + n).factorial : ℝ) ≤ 6 ^ (l + m + n) * (l.factorial * m.factorial * n.factorial) := by
  have h : (l + m + n).factorial ≤ 4 ^ (l + m + n) * (l.factorial * m.factorial * n.factorial) :=
    calc (l + m + n).factorial ≤ 2 ^ (l + m + n) * ((l + m).factorial * n.factorial) := factorial_add_le _ _
      _ ≤ 2 ^ (l + m + n) * (2 ^ (l + m) * (l.factorial * m.factorial) * n.factorial) := by
        gcongr; exact factorial_add_le _ _
      _ ≤ 2 ^ (l + m + n) * (2 ^ (l + m + n) * (l.factorial * m.factorial) * n.factorial) := by
        have : 2 ^ (l + m) ≤ 2 ^ (l + m + n) := Nat.pow_le_pow_right (by norm_num) (by omega)
        gcongr
      _ = 4 ^ (l + m + n) * (l.factorial * m.factorial * n.factorial) := by
        rw [show 4 = 2 * 2 by rfl, mul_pow]; ring
  calc ((l + m + n).factorial : ℝ) ≤ 4 ^ (l + m + n) * (l.factorial * m.factorial * n.factorial) := by exact_mod_cast h
    _ ≤ _ := by gcongr; norm_num

theorem heatKernel_le_pow_div_factorial {t : ℝ} (ht : 0 ≤ t) (x : Site) :
    heatKernel t x ≤ (6 * t) ^ siteOneNorm x / (siteOneNorm x).factorial := by
  rw [heatKernelProduct t x]
  refine (Finset.prod_le_prod₀ (fun j _ => HeatLine.lineHeatKernel_nonneg ht _) fun j _ =>
    lineHeatKernelBounds.2.2 t ht (x j)).trans ?_
  simp only [siteOneNorm, Fin.prod_univ_three, Fin.sum_univ_three]
  have h := factorial_add_add_le (x 0).natAbs (x 1).natAbs (x 2).natAbs
  rw [div_mul_div_comm, div_mul_div_comm, ← pow_add, ← pow_add, div_le_div_iff₀ (by positivity) (by positivity), mul_pow]
  calc t ^ ((x 0).natAbs + (x 1).natAbs + (x 2).natAbs) * (((x 0).natAbs + (x 1).natAbs + (x 2).natAbs).factorial : ℝ)
      ≤ t ^ ((x 0).natAbs + (x 1).natAbs + (x 2).natAbs) * (6 ^ ((x 0).natAbs + (x 1).natAbs + (x 2).natAbs) *
          ((x 0).natAbs.factorial * (x 1).natAbs.factorial * (x 2).natAbs.factorial)) := by gcongr
    _ = _ := by ring

end KernelBounds

/-- **Bounds of the heat kernel** (`Phi44Eps.HeatKernelBounds.Stmt`, e.ferro.heat, line 970, and line 974). -/
theorem heatKernelBounds : Phi44Eps.HeatKernelBounds.Stmt := by
  refine ⟨KernelBounds.upper, fun a ha => ?_, fun t ht _ x => KernelBounds.heatKernel_le_pow_div_factorial ht x⟩
  obtain ⟨c, hc, h⟩ := KernelBounds.exists_le_heatKernel a ha
  exact ⟨c, hc, 1, fun t ht _ x hx => h t ht x hx⟩

end Phi44Eps.Proofs
