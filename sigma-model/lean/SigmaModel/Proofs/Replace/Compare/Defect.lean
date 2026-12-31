module

public import SigmaModel.Proofs.Replace.Compare.Matrix
public import SigmaModel.Proofs.Replace.Compare.Routing
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Sparse kernel perturbations in the comparison test (P2:L1306–1314). -/

public section

open SigmaModel.Compact SigmaModel.Bg.PathGeometry
open scoped Matrix

namespace SigmaModel.Replace.Compare

noncomputable section

variable {R : ℕ} [NeZero R]

/-- For a symmetric row integrand supported on pairs meeting A, count at most two
copies of the rows in A. -/
theorem pair_sum_le_twice_rows (A : Finset (Site R R)) (T : Site R R → Site R R → ℝ)
    (hT : ∀ x y, 0 ≤ T x y) (hsym : ∀ x y, T x y = T y x)
    (hzero : ∀ x ∉ A, ∀ y ∉ A, T x y = 0) :
    ∑ x, ∑ y, T x y ≤ 2 * ∑ x ∈ A, ∑ y, T x y := by
  classical
  have h (x y : Site R R) : T x y ≤
      (if x ∈ A then T x y else 0) + (if y ∈ A then T x y else 0) := by
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;>
      simp [hx, hy, hT x y, hzero]
  calc
    _ ≤ ∑ x, ∑ y, ((if x ∈ A then T x y else 0) + (if y ∈ A then T x y else 0)) :=
      Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => h x y
    _ = _ := by
      simp only [Finset.sum_add_distrib]
      rw [Finset.sum_comm (f := fun x y => if y ∈ A then T x y else 0)]
      have hrow (x : Site R R) : (∑ y, if x ∈ A then T x y else 0) =
          if x ∈ A then ∑ y, T x y else 0 := by
        split <;> simp_all
      have hrow' (x : Site R R) : (∑ y, if x ∈ A then T y x else 0) =
          if x ∈ A then ∑ y, T x y else 0 := by
        simp_rw [hsym _ x]
        exact hrow x
      simp_rw [hrow, hrow', ← Finset.sum_filter]
      simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
      ring

@[expose] def rowSq (rate : ℝ) (D : Matrix (Site R R) (Site R R) ℝ) (x : Site R R) :=
  ⨆ y, Real.exp (2*rate*siteDist x y) * |D x y|^2

private theorem rowSq_nonneg (rate : ℝ) (D : Matrix (Site R R) (Site R R) ℝ) (x : Site R R) :
    0 ≤ rowSq rate D x := by
  apply le_trans (show 0 ≤ Real.exp (2*rate*siteDist x x) * |D x x|^2 by positivity)
  exact le_ciSup_of_le (Finite.bddAbove_range _) x le_rfl

private theorem row_bound (rate : ℝ) (D : Matrix (Site R R) (Site R R) ℝ)
    (x y : Site R R) :
    |D x y| ≤ Real.sqrt (rowSq rate D x) * Real.exp (-rate*siteDist x y) := by
  have h := le_ciSup_of_le (Finite.bddAbove_range
    (fun y => Real.exp (2*rate*siteDist x y) * |D x y|^2)) y le_rfl
  have h' := Real.sqrt_le_sqrt h
  change Real.sqrt (Real.exp (2*rate*siteDist x y) * |D x y|^2) ≤
    Real.sqrt (rowSq rate D x) at h'
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq_eq_abs, abs_abs,
    Real.sqrt_eq_rpow, ← Real.exp_mul, show 2*rate*(siteDist x y:ℝ)*(1/2)=
      rate*siteDist x y by ring] at h'
  rw [show -rate*(siteDist x y:ℝ)= -(rate*siteDist x y) by ring, Real.exp_neg,
    ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  simpa [mul_comm] using h'

/-- A sparse row-square bound implies a bilinear estimate for a field supported in A,
when the other field has a graph-Lipschitz bound from A. -/
theorem sparse_pair_bound {rate : ℝ} (hrate : 0 < rate) :
    ∃ B : ℝ, 0 < B ∧
    ∀ R : ℕ, ∀ [NeZero R], ∀ (D : Matrix (Site R R) (Site R R) ℝ),
      D.transpose = D → (∀ x, ∑ y, D x y = 0) →
      ∀ (A : Finset (Site R R)) (z q : Site R R → Amb 3)
        (b s : ℝ), 0 ≤ b → 0 ≤ s →
        (∀ x ∉ A, z x = 0) →
        (∀ x ∈ A, ∀ y, ‖q y - q x‖ ≤ b * siteDist x y) →
        (∑ x ∈ A, rowSq rate D x) ≤ s^2 →
        |matrixPair D z q| ≤ B * b * s * Real.sqrt (∑ e : Bond R, ‖diff z e‖^2) := by
  obtain ⟨B, hB, hmoment⟩ := exp_second_moment hrate
  refine ⟨B, hB, ?_⟩
  intro R inst D hsym hzero A z q b s hb hs hz hq hrows
  classical
  let T (x y : Site R R) := |D x y| * ‖z x-z y‖ * ‖q x-q y‖
  have hT (x y : Site R R) : 0 ≤ T x y := by dsimp [T]; positivity
  have hsym' (x y : Site R R) : T x y = T y x := by
    dsimp [T]
    rw [show D x y = D y x from congrFun (congrFun hsym y) x,
      norm_sub_rev (z x), norm_sub_rev (q x)]
  have hzero' (x : Site R R) (hx : x ∉ A) (y : Site R R) (hy : y ∉ A) :
      T x y = 0 := by simp [T, hz x hx, hz y hy]
  have hpair : |matrixPair D z q| ≤ ∑ x ∈ A, ∑ y, T x y := by
    rw [matrixPair_eq_differences hsym hzero, abs_div, abs_neg,
      abs_of_pos (a := (2:ℝ)) (by norm_num)]
    apply (div_le_iff₀ (by norm_num : 0 < (2:ℝ))).mpr
    calc
      _ ≤ ∑ x, ∑ y, T x y := by
        apply (Finset.abs_sum_le_sum_abs _ _).trans
        apply Finset.sum_le_sum
        intro x _
        apply (Finset.abs_sum_le_sum_abs _ _).trans
        apply Finset.sum_le_sum
        intro y _
        rw [abs_mul]
        change _ ≤ |D x y| * ‖z x-z y‖ * ‖q x-q y‖
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm (z x-z y) (q x-q y))
          (abs_nonneg _)
      _ ≤ 2*∑ x ∈ A, ∑ y, T x y := pair_sum_le_twice_rows A T hT hsym' hzero'
      _ = _ := by ring
  let G := ∑ e : Bond R, ‖diff z e‖^2
  have hG : 0 ≤ G := by dsimp [G]; positivity
  have hshift (d : Site R R) :
      ∑ x ∈ A, ‖z (x+d)-z x‖^2 ≤ (siteDist 0 d : ℝ)^2 * G := by
    apply (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
      (fun _ _ _ => sq_nonneg _)).trans
    simpa [Real.rpow_two, G] using sum_shift_rpow_le z d (show (1:ℝ) ≤ 2 by norm_num)
  have hrow (d : Site R R) :
      ∑ x ∈ A, T x (x+d) ≤
        b*s*Real.sqrt G * ((siteDist 0 d : ℝ)^2 * Real.exp (-rate*siteDist 0 d)) := by
    let k := (siteDist 0 d : ℝ)
    have hk (x : Site R R) : (siteDist x (x+d) : ℝ) = k := by
      simp [dist_centered, k]
    have hterm (x : Site R R) (hx : x ∈ A) : T x (x+d) ≤
        (b*k*Real.exp (-rate*k)) * (Real.sqrt (rowSq rate D x) * ‖z (x+d)-z x‖) := by
      have hq' := hq x hx (x+d)
      have hD := row_bound rate D x (x+d)
      rw [hk] at hq' hD
      unfold T
      rw [norm_sub_rev (q x), norm_sub_rev (z x)]
      calc
        _ ≤ (Real.sqrt (rowSq rate D x) * Real.exp (-rate*k)) *
            ‖z (x+d)-z x‖ * (b*k) := by gcongr
        _ = _ := by ring
    have hCS := Real.sum_mul_le_sqrt_mul_sqrt A
      (fun x => Real.sqrt (rowSq rate D x)) (fun x => ‖z (x+d)-z x‖)
    simp_rw [Real.sq_sqrt (rowSq_nonneg rate D _)] at hCS
    have hsq : Real.sqrt (∑ x ∈ A, rowSq rate D x) ≤ s :=
      (Real.sqrt_le_iff).mpr ⟨hs,hrows⟩
    have hnorm : Real.sqrt (∑ x ∈ A, ‖z (x+d)-z x‖^2) ≤ k * Real.sqrt G := by
      apply (Real.sqrt_le_sqrt (hshift d)).trans
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, abs_of_nonneg (by positivity)]
    calc
      _ ≤ ∑ x ∈ A, (b*k*Real.exp (-rate*k)) *
          (Real.sqrt (rowSq rate D x) * ‖z (x+d)-z x‖) := Finset.sum_le_sum hterm
      _ ≤ (b*k*Real.exp (-rate*k)) * (s * (k*Real.sqrt G)) := by
        rw [← Finset.mul_sum]
        gcongr
        exact hCS.trans (mul_le_mul hsq hnorm (Real.sqrt_nonneg _) hs)
      _ = _ := by ring
  calc
    _ ≤ ∑ x ∈ A, ∑ y, T x y := hpair
    _ = ∑ x ∈ A, ∑ d, T x (x+d) := by
      apply Finset.sum_congr rfl
      intro x _
      exact (Equiv.sum_comp (Equiv.addLeft x) (T x)).symm
    _ = ∑ d, ∑ x ∈ A, T x (x+d) := Finset.sum_comm
    _ ≤ ∑ d, b*s*Real.sqrt G *
        ((siteDist 0 d : ℝ)^2 * Real.exp (-rate*siteDist 0 d)) :=
      Finset.sum_le_sum fun d _ => hrow d
    _ ≤ B*b*s*Real.sqrt G := by
      rw [← Finset.mul_sum]
      calc
        _ ≤ (b*s*Real.sqrt G)*B := by gcongr; exact hmoment R 0
        _ = _ := by ring

end
end SigmaModel.Replace.Compare
