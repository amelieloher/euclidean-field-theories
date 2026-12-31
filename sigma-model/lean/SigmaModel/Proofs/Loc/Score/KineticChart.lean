module

public import SigmaModel.Proofs.Loc.Score.Chart
public import SigmaModel.Proofs.Loc.Score.Contraction
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Differentiating the kinetic quadratic form for `LocChordScore`, L3050–L3053. -/

public section

namespace SigmaModel.LocScore

open Bg

private theorem form_deriv {G : Type*} [Fintype G] {n : ℕ}
    (K : G → G → ℝ) (hK : ∀ x y, K x y = K y x)
    (b : ℝ) (j : G) (q : Config G n) (R : Amb n →L[ℝ] Amb n) (hR : SpinSkew R) :
    HasDerivAt (fun t =>
      b / 2 * ∑ x, inner ℝ (siteCurve j R q t x : Amb n)
        (∑ y, K x y • (siteCurve j R q t y : Amb n)))
      (b * inner ℝ (R (q j)) (∑ y, K j y • (q y : Amb n))) 0 := by
  classical
  let v : G → Amb n := fun x => if x = j then R (q j) else 0
  let Kq (x : G) := ∑ y, K x y • (q y : Amb n)
  let Kv (x : G) := ∑ y, K x y • v y
  have hrot (x : G) := hasDerivAt_siteCurve j hR q x
  have hd (x : G) := HasDerivAt.fun_sum (u := Finset.univ) fun y _ =>
    (hrot y).const_smul (K x y)
  have hd' := (HasDerivAt.fun_sum (u := Finset.univ)
    fun x _ => (hrot x).inner ℝ (hd x)).const_mul (b / 2)
  simp only [Pi.smul_apply, siteCurve_zero j hR] at hd'
  convert hd' using 1
  change b * inner ℝ (R (q j)) (Kq j) =
    b / 2 * ∑ x, (inner ℝ (q x : Amb n) (Kv x) + inner ℝ (v x) (Kq x))
  have hKv (x : G) : Kv x = K x j • R (q j) := by simp [Kv, v, smul_ite]
  have hOne : (∑ x, inner ℝ (q x : Amb n) (Kv x)) = inner ℝ (R (q j)) (Kq j) := by
    simp only [hKv, Kq, inner_sum, real_inner_smul_right]
    exact Finset.sum_congr rfl fun x _ => by rw [hK x j, real_inner_comm (q x : Amb n)]
  have hTwo : (∑ x, inner ℝ (v x) (Kq x)) = inner ℝ (R (q j)) (Kq j) := by
    rw [Finset.sum_eq_single j]
    · simp [v]
    · intro x _ hx
      simp [v, hx]
    · intro h
      exact (h (Finset.mem_univ _)).elim
  rw [Finset.sum_add_distrib, hOne, hTwo]
  ring

theorem chartKinetic_deriv {G : Type*} [Fintype G] {n : ℕ}
    (K : G → G → ℝ) (hK : ∀ x y, K x y = K y x)
    {b : ℝ} (hb : 0 < b) (j : G) (q : Config G n) (e : Sph n) (d : Amb n)
    (hd : inner ℝ (e : Amb n) d = 0) (hξ : 0 < inner ℝ (e : Amb n) (q j : Amb n)) :
    let R := chartGenerator b e (q j) d
    HasDerivAt (fun t =>
      b / 2 * ∑ x, inner ℝ (siteCurve j R q t x : Amb n)
        (∑ y, K x y • (siteCurve j R q t y : Amb n)))
      (inner ℝ d (∑ y, K j y • chartCoord b e (q y)) -
        inner ℝ (chartCoord b e (q j)) d *
          ((∑ y, K j y * inner ℝ (e : Amb n) (q y : Amb n)) /
            inner ℝ (e : Amb n) (q j : Amb n))) 0 := by
  intro R
  have h := form_deriv K hK b j q R (chartGenerator_skew b e (q j) d)
  convert h using 1
  dsimp only [R]
  rw [chartGenerator_apply hb hd hξ, chartVelocity_pairing hb hd hξ]
  have hLinear : chartCoord b e (∑ y, K j y • (q y : Amb n)) =
      ∑ y, K j y • chartCoord b e (q y) := by
    simp only [← chartLinear_apply, map_sum, map_smul]
  simp only [hLinear, inner_sum, real_inner_smul_right]

private theorem weightedMeanDefect {G : Type*} [Fintype G] (K ξ r : G → ℝ)
    {a h R B : ℝ} (ha : 0 ≤ a) (hr : ∀ j, 0 ≤ r j) (hh : 0 ≤ h)
    (hz : (∑ j, K j) = 0) (hK : (∑ j, Real.exp (a * r j) * |K j|) ≤ B)
    (hξ : ∀ j, |ξ j - 1| ≤ 2) (hnear : ∀ j, r j ≤ R → |ξ j - 1| ≤ h) :
    |∑ j, K j * ξ j| ≤ (h + 2 * Real.exp (-a * R)) * B := by
  classical
  have hEq : (∑ j, K j * ξ j) = ∑ j, K j * (ξ j - 1) := by
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hz, sub_zero]
  rw [hEq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (b := ∑ j, (h + 2 * Real.exp (-a * R)) *
    (Real.exp (a * r j) * |K j|)) (Finset.sum_le_sum fun j _ => ?_) ?_
  swap
  · rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hK (by positivity)
  rw [abs_mul]
  have he : 1 ≤ Real.exp (a * r j) :=
    Real.one_le_exp (mul_nonneg ha (hr j))
  by_cases hj : r j ≤ R
  · calc
      _ ≤ |K j| * h := mul_le_mul_of_nonneg_left (hnear j hj) (abs_nonneg _)
      _ = h * |K j| := mul_comm _ _
      _ ≤ _ := mul_le_mul (by linarith [Real.exp_pos (-a * R)])
        (le_mul_of_one_le_left (abs_nonneg _) he) (abs_nonneg _) (by positivity)
  · have hExp : 1 ≤ Real.exp (-a * R) * Real.exp (a * r j) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by nlinarith [mul_nonneg ha (sub_nonneg.mpr (le_of_not_ge hj))])
    calc
      _ ≤ |K j| * 2 := mul_le_mul_of_nonneg_left (hξ j) (abs_nonneg _)
      _ ≤ |K j| * 2 * (Real.exp (-a * R) * Real.exp (a * r j)) :=
        le_mul_of_one_le_right (by positivity) hExp
      _ ≤ _ := by
        rw [show |K j| * 2 * (Real.exp (-a * R) * Real.exp (a * r j)) =
            (2 * Real.exp (-a * R)) * (Real.exp (a * r j) * |K j|) by ring]
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

theorem chartKinetic_error {G : Type} [AddCommGroup G] [Fintype G] {n : ℕ}
    (T : Periods G) (K : G → G → ℝ) (j : G) (e : Sph n) (q : Config G n) (d : Amb n)
    {b a R B H : ℝ} (hb : 0 < b) (ha : 0 ≤ a) (hB : 0 ≤ B) (hH : 0 ≤ H)
    (hzero : (∑ k, K j k) = 0)
    (hbound : (∑ k, Real.exp (a * T.graphDist j k) * |K j k|) ≤ H)
    (hξ : 1 / 2 ≤ inner ℝ (e : Amb n) (q j : Amb n))
    (hz : ‖chartCoord b e (q j)‖ ≤ B)
    (hloc : ∀ k, (T.graphDist j k : ℝ) ≤ R →
      0 ≤ inner ℝ (e : Amb n) (q k : Amb n) ∧ ‖chartCoord b e (q k)‖ ≤ B)
    (htail : Real.exp (-a * R) ≤ b⁻¹) :
    |inner ℝ (chartCoord b e (q j)) d *
      ((∑ y, K j y * inner ℝ (e : Amb n) (q y : Amb n)) /
        inner ℝ (e : Amb n) (q j : Amb n))| ≤
      2 * B * (B ^ 2 + 2) * H * ‖d‖ * b⁻¹ := by
  let ξ (k : G) := inner ℝ (e : Amb n) (q k : Amb n)
  have hl (k : G) : |ξ k - 1| ≤ 2 := by
    have h := abs_real_inner_le_norm (e : Amb n) (q k : Amb n)
    rw [spinNorm, spinNorm, one_mul] at h
    have h' : |ξ k| ≤ 1 := h
    exact (by simpa using abs_sub_le (ξ k) 0 1 : |ξ k - 1| ≤ |ξ k| + 1).trans
      (by linarith)
  have hnear (k : G) (hk : (T.graphDist j k : ℝ) ≤ R) : |ξ k - 1| ≤ B ^ 2 / b := by
    have h := chartHeight_deficit hb (hloc k hk).1
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (chartHeight_upper e (q k)))]
    exact h.trans (div_le_div_of_nonneg_right
      ((sq_le_sq₀ (norm_nonneg _) hB).mpr (hloc k hk).2) hb.le)
  have he := weightedMeanDefect (K j) ξ (fun k => T.graphDist j k) ha
    (fun _ => Nat.cast_nonneg _) (by positivity : 0 ≤ B ^ 2 / b) hzero hbound hl hnear
  have he' : |(∑ y, K j y * ξ y)| ≤ (B ^ 2 + 2) * H * b⁻¹ := calc
    _ ≤ (B ^ 2 / b + 2 * Real.exp (-a * R)) * H := he
    _ ≤ (B ^ 2 / b + 2 * b⁻¹) * H := by gcongr
    _ = _ := by rw [div_eq_mul_inv]; ring
  have hi : (ξ j)⁻¹ ≤ 2 := by
    rw [← one_div, div_le_iff₀ (lt_of_lt_of_le (by norm_num) hξ)]
    linarith
  change |inner ℝ (chartCoord b e (q j)) d * ((∑ y, K j y * ξ y) / ξ j)| ≤ _
  rw [abs_mul, div_eq_mul_inv, abs_mul, abs_of_nonneg (inv_nonneg.mpr (by linarith : 0 ≤ ξ j))]
  calc
    _ ≤ (B * ‖d‖) * (((B ^ 2 + 2) * H * b⁻¹) * 2) :=
      mul_le_mul ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right hz (norm_nonneg _)))
        (mul_le_mul he' hi (by positivity) (by positivity)) (by positivity) (by positivity)
    _ = _ := by ring

end SigmaModel.LocScore
