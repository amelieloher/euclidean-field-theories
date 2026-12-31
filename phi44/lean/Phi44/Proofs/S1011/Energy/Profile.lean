module

public import Phi44.Statements.S1011.TunedEnergies
public import Phi44.Statements.S7.GaussianReference
import Phi44.Proofs.S7.Levels.Geometry
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Exponential decay of the quartic profile and its stiffness derivative, paper line 3543. -/

open Finset
open scoped Matrix

namespace Phi44.Proofs

private theorem profile_product_mass {s N : ℕ} [NeZero s] [NeZero N]
    (a K : ℝ) (ha : 0 < a) (ys : Fin 4 → TorusSite N)
    (F : TorusSite (s * N) → Fin 4 → ℝ)
    (hF : ∀ x j, |F x j| ≤ K / s *
      Real.exp (-a * torusDist1 x (scaleSite s (ys j)) / s)) :
    ∑ x, |∏ j, F x j| ≤ K ^ 4 * (2 * (1 + (a / 4)⁻¹)) ^ 4 *
      Real.exp (-(a / 4) * (torusDist (ys 0) (ys 1) + torusDist (ys 0) (ys 2) +
        torusDist (ys 0) (ys 3))) := by
  have hs : (1 : ℝ) ≤ s := by exact_mod_cast NeZero.pos s
  have hs₀ : (0 : ℝ) < s := zero_lt_one.trans_le hs
  let d := torusDist (ys 0) (ys 1) + torusDist (ys 0) (ys 2) + torusDist (ys 0) (ys 3)
  let e (x : TorusSite (s * N)) (j : Fin 4) := (torusDist1 x (scaleSite s (ys j)) : ℝ)
  let A := (K / s) ^ 4 * Real.exp (-(a / 4) * d)
  have hterm (x : TorusSite (s * N)) :
      |∏ j, F x j| ≤ A * Real.exp (-(a / 4) * e x 0 / s) := by
    have ht (j : Fin 4) : (s : ℝ) * torusDist (ys 0) (ys j) ≤ e x 0 + e x j := by
      refine (mul_le_mul_of_nonneg_left (levels_dist_le_dist1 ..) hs₀.le).trans ?_
      dsimp only [e]
      exact_mod_cast (show s * torusDist1 (ys 0) (ys j) ≤
          torusDist1 x (scaleSite s (ys 0)) + torusDist1 x (scaleSite s (ys j)) by
        rw [← levels_dist1_scale, levels_dist1_symm x (scaleSite s (ys 0))]
        exact levels_dist1_triangle _ _ _)
    have htriangle : (s : ℝ) * d + e x 0 ≤ 4 * ∑ j, e x j := by
      rw [Fin.sum_univ_four]
      have he (j : Fin 4) : 0 ≤ e x j := Nat.cast_nonneg _
      dsimp only [d]
      linarith only [ht 1, ht 2, ht 3, he 1, he 2, he 3]
    have hexponent : -a * (∑ j, e x j) / s ≤ -(a / 4) * d + -(a / 4) * e x 0 / s := by
      apply (div_le_iff₀ hs₀).mpr
      rw [add_mul, div_mul_cancel₀ _ hs₀.ne']
      nlinarith only [mul_le_mul_of_nonneg_left htriangle ha.le]
    rw [Finset.abs_prod]
    refine (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun j _ => hF x j)).trans ?_
    change (∏ j : Fin 4, K / s * Real.exp (-a * e x j / s)) ≤ _
    simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.exp_sum, ← Finset.sum_div, ← Finset.mul_sum]
    dsimp only [A]
    rw [mul_assoc ((K / s) ^ 4), ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexponent) (by positivity)
  have hsum : ∑ x : TorusSite (s * N), Real.exp (-(a / 4) * e x 0 / s) ≤
      (2 * (1 + (a / 4)⁻¹)) ^ 4 * (s : ℝ) ^ 4 := by
    simp only [e, levels_dist1_symm _ (scaleSite s (ys 0))]
    exact levels_sum_exp_dist1_mesh (a / 4) s (by positivity) hs (scaleSite s (ys 0))
  calc
    _ ≤ A * ∑ x : TorusSite (s * N), Real.exp (-(a / 4) * e x 0 / s) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun x _ => hterm x)
    _ ≤ A * ((2 * (1 + (a / 4)⁻¹)) ^ 4 * (s : ℝ) ^ 4) :=
      mul_le_mul_of_nonneg_left hsum (by dsimp only [A]; positivity)
    _ = _ := by dsimp only [A, d]; field_simp [hs₀.ne']

/-- Lemma 11.2, exponential decay of the quartic profile. -/
public theorem tunedEnergiesPartProfile_of (h : GaussianReference.Stmt) :
    TunedEnergies.partProfile.Stmt := by
  obtain ⟨c, hc, K, hK, h⟩ := h
  let a := c / 2
  let B := K ^ 4 * (2 * (1 + (a / 4)⁻¹)) ^ 4
  refine ⟨a / 4, by positivity, 5 * B, by dsimp only [B, a]; positivity, ?_⟩
  intro b _ hb ho N _ hN i ν hν t ht ys
  let s := b ^ i
  let J (x : TorusSite (s * N)) (j : Fin 4) (v : ℝ) := condMean b 0 i N v t x (ys j)
  let J' (x : TorusSite (s * N)) (j : Fin 4) := deriv (J x j) ν
  obtain ⟨_, _, hD, _, _, _, hP, _⟩ := (h b hb ho).1 N hN i ν hν t ht
  have hdiff (x : TorusSite (s * N)) (j : Fin 4) : HasDerivAt (J x j) (J' x j) ν :=
    (hD 0 (Nat.zero_le _) x (ys j)).hasDerivAt
  have hentry (x : TorusSite (s * N)) (j : Fin 4) :
      |J x j ν| + |J' x j| ≤ K / (s : ℝ) *
        Real.exp (-a * torusDist1 x (scaleSite s (ys j)) / (s : ℝ)) := by
    have hs : (0 : ℝ) < (s : ℕ) := by exact_mod_cast NeZero.pos s
    have he := hP 0 (Nat.zero_le _) x (ys j)
    simp only [Nat.sub_zero, ← Nat.cast_pow] at he
    change |J x j ν| + |J' x j| + _ ≤
      K * (s : ℝ)⁻¹ * Real.exp (-c * torusDist x (scaleSite s (ys j)) / (s : ℝ)) at he
    refine (le_add_of_nonneg_right ?_).trans (he.trans ?_)
    · positivity
    · rw [div_eq_mul_inv K]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.mpr
      apply div_le_div_of_nonneg_right _ hs.le
      have hh := levels_dist1_le_two_dist x (scaleSite s (ys j))
      dsimp only [a]
      nlinarith only [mul_le_mul_of_nonneg_left hh hc.le]
  let E := Real.exp (-(a / 4) * (torusDist (ys 0) (ys 1) + torusDist (ys 0) (ys 2) +
    torusDist (ys 0) (ys 3)))
  have hp : |quarticProfile b i N ν t ys| ≤ B * E :=
    (abs_sum_le_sum_abs ..).trans (profile_product_mass a K (by positivity) ys
      (fun x j => J x j ν) (fun x j => (le_add_of_nonneg_right (abs_nonneg _)).trans (hentry x j)))
  let F (k : Fin 4) (x : TorusSite (s * N)) (j : Fin 4) :=
    if j = k then J' x j else J x j ν
  have hd : deriv (fun v => quarticProfile b i N v t ys) ν = ∑ x, ∑ k, ∏ j, F k x j := by
    have hd' := HasDerivAt.fun_sum (u := (univ : Finset (TorusSite (s * N))))
      (fun x _ => HasDerivAt.fun_finsetProd (u := univ) (fun j _ => hdiff x j))
    calc
      _ = ∑ x, ∑ k : Fin 4, (∏ j ∈ univ.erase k, J x j ν) • J' x k := hd'.deriv
      _ = _ := ?_
    refine sum_congr rfl fun x _ => sum_congr rfl fun k _ => ?_
    simp only [smul_eq_mul]
    rw [← prod_erase_mul _ (fun j => F k x j) (mem_univ k)]
    simp only [F, ite_eq_left]
    congr 1
    exact prod_congr rfl fun j hj => by simp only [ite_eq_right (ne_of_mem_erase hj)]
  have hF (k : Fin 4) : ∑ x, |∏ j, F k x j| ≤ B * E := by
    apply profile_product_mass a K (by positivity) ys
    intro x j
    by_cases hj : j = k
    · simp only [F, ite_eq_left hj]
      exact (le_add_of_nonneg_left (abs_nonneg _)).trans (hentry x j)
    · simp only [F, ite_eq_right hj]
      exact (le_add_of_nonneg_right (abs_nonneg _)).trans (hentry x j)
  have hder : |deriv (fun v => quarticProfile b i N v t ys) ν| ≤ 4 * (B * E) := by
    rw [hd]
    calc
      _ ≤ ∑ x, ∑ k, |∏ j, F k x j| :=
        (abs_sum_le_sum_abs ..).trans (sum_le_sum fun _ _ => abs_sum_le_sum_abs ..)
      _ = ∑ k, ∑ x, |∏ j, F k x j| := sum_comm
      _ ≤ ∑ _ : Fin 4, B * E := sum_le_sum fun k _ => hF k
      _ = _ := by simp
  change _ ≤ (5 * B) * E
  linarith only [hp, hder]

end Phi44.Proofs
