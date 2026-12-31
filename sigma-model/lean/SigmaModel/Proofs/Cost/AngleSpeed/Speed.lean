module

public import SigmaModel.Proofs.Cost.AngleSpeed.MatrixSpeed
public import SigmaModel.Proofs.Cost.AngleSpeed.PowerTaylor

/-!
# CostAngleSpeed (L5001, L5033–L5038, L5055–L5059)

Uniform deterministic bound on normalized horizontal speed moments.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator
open Matrix Finset

namespace SigmaModel.CostAngleSpeed

private theorem point_power_error (a K α t d : ℝ) (hα : 1 / 2 ≤ α) (hα' : α ≤ 1)
    (ht : 0 ≤ t) (ht' : t ^ 2 ≤ 1) (hd : 1 - t ^ 2 ≤ d)
    (hK : 0 ≤ K)
    (hTaylor : ∀ x : ℝ, 0 ≤ x → x ≤ 2 →
      |x ^ (a / 2) - 1 - (a / 2) * (x - 1)| ≤ K * (x - 1) ^ 2) :
    |(t / Real.sqrt α) ^ a - 1 - (a / 2) * (t ^ 2 / α - 1)| ≤
      8 * K * ((1 - α) ^ 2 + d ^ 2) := by
  have hα₀ : 0 < α := by linarith
  have hx : 0 ≤ t ^ 2 / α := by positivity
  have hx' : t ^ 2 / α ≤ 2 := by
    apply (div_le_iff₀ hα₀).mpr
    linarith
  have he : (t / Real.sqrt α) ^ a = (t ^ 2 / α) ^ (a / 2) := by
    calc
      _ = ((t / Real.sqrt α) ^ 2) ^ (a / 2) := by
        rw [← Real.rpow_natCast_mul (by positivity)]
        congr 1
        norm_num
        ring
      _ = _ := by rw [div_pow, Real.sq_sqrt hα₀.le]
  rw [he]
  have hh := hTaylor (t ^ 2 / α) hx hx'
  have hd₀ : 0 ≤ d := by linarith
  have habs : |t ^ 2 / α - 1| ≤ 2 * ((1 - α) + d) := by
    rw [div_sub_one hα₀.ne']
    rw [abs_div, abs_of_pos hα₀]
    apply (div_le_iff₀ hα₀).mpr
    have h : |t ^ 2 - α| ≤ (1 - α) + d := by
      apply abs_le.mpr
      constructor <;> linarith
    have hprod := mul_nonneg (show 0 ≤ 2 * α - 1 by linarith)
      (show 0 ≤ (1 - α) + d by linarith)
    exact h.trans (by nlinarith)
  have hs : (t ^ 2 / α - 1) ^ 2 ≤ 8 * ((1 - α) ^ 2 + d ^ 2) := by
    have h := pow_le_pow_left₀ (abs_nonneg _) habs 2
    rw [sq_abs] at h
    nlinarith [sq_nonneg ((1 - α) - d)]
  exact hh.trans (by nlinarith [mul_le_mul_of_nonneg_left hs hK])

private theorem average_power_error {ι : Type*} [Fintype ι] [Nonempty ι]
    (a K α : ℝ) (ha : 0 ≤ a) (hα : 1 / 2 ≤ α) (hα' : α ≤ 1)
    (t d : ι → ℝ) (ht : ∀ x, 0 ≤ t x) (ht' : ∀ x, t x ^ 2 ≤ 1)
    (hd : ∀ x, 1 - t x ^ 2 ≤ d x) (hK : 0 ≤ K)
    (hTaylor : ∀ x : ℝ, 0 ≤ x → x ≤ 2 →
      |x ^ (a / 2) - 1 - (a / 2) * (x - 1)| ≤ K * (x - 1) ^ 2) :
    |(Fintype.card ι : ℝ)⁻¹ * (∑ x, (t x / Real.sqrt α) ^ a) - 1| ≤
      (a / 2) * |((Fintype.card ι : ℝ)⁻¹ * (∑ x, t x ^ 2)) / α - 1| +
        8 * K * ((1 - α) ^ 2 + (Fintype.card ι : ℝ)⁻¹ * ∑ x, d x ^ 2) := by
  let m := (Fintype.card ι : ℝ)
  have hm : 0 < m := by
    have h : 0 < Fintype.card ι := Fintype.card_pos
    dsimp [m]
    exact_mod_cast h
  let R := fun x : ι => (t x / Real.sqrt α) ^ a - 1 - (a / 2) * (t x ^ 2 / α - 1)
  have hsum : |m⁻¹ * ∑ x, R x| ≤ 8 * K * ((1 - α) ^ 2 + m⁻¹ * ∑ x, d x ^ 2) := by
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hm.le)]
    calc
      _ ≤ m⁻¹ * ∑ x, |R x| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hm.le)
      _ ≤ m⁻¹ * ∑ x, 8 * K * ((1 - α) ^ 2 + d x ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ =>
          point_power_error a K α (t x) (d x) hα hα' (ht x) (ht' x) (hd x) hK hTaylor)
          (inv_nonneg.mpr hm.le)
      _ = _ := by
        rw [← Finset.mul_sum, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
        change m⁻¹ * (8 * K * (m * (1 - α) ^ 2 + ∑ x, d x ^ 2)) = _
        field_simp
  have hR : m⁻¹ * (∑ x, (t x / Real.sqrt α) ^ a) - 1 =
      (a / 2) * ((m⁻¹ * ∑ x, t x ^ 2) / α - 1) + m⁻¹ * ∑ x, R x := by
    simp only [R, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one,
      ← mul_sum, ← sum_div]
    change _ = _ + m⁻¹ * ((∑ x, (t x / Real.sqrt α) ^ a) - m -
      (a / 2) * ((∑ x, t x ^ 2) / α - m))
    field_simp
    ring
  change |m⁻¹ * (∑ x, (t x / Real.sqrt α) ^ a) - 1| ≤ _
  rw [hR]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ a / 2)]
  exact add_le_add_right hsum _

private theorem stiffness_taylor (n : ℕ) (hn : 3 ≤ n) (K : ℝ) (hK : 0 ≤ K)
    (hTaylor : ∀ x : ℝ, 0 ≤ x → x ≤ 2 →
      |x ^ ((n : ℝ) / ((n : ℝ) - 2)) - 1 -
        ((n : ℝ) / ((n : ℝ) - 2)) * (x - 1)| ≤ K * (x - 1) ^ 2)
    (α : ℝ) (hα : 1 / 2 ≤ α) (hα' : α ≤ 1) :
    |1 - ((n : ℝ) - 2) * ((1 - α ^ ((n : ℝ) / ((n : ℝ) - 2))) / n) - α| ≤
      K * (1 - α) ^ 2 := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : 0 < (n : ℝ) := by linarith
  have hn₂ : 0 < (n : ℝ) - 2 := by linarith
  let p := (n : ℝ) / ((n : ℝ) - 2)
  have h := hTaylor α (by linarith) (by linarith)
  change |α ^ p - 1 - p * (α - 1)| ≤ _ at h
  have he : 1 - ((n : ℝ) - 2) * ((1 - α ^ p) / n) - α =
      ((n : ℝ) - 2) / n * (α ^ p - 1 - p * (α - 1)) := by
    dsimp [p]
    field_simp
    ring
  change |1 - ((n : ℝ) - 2) * ((1 - α ^ p) / n) - α| ≤ _
  rw [he, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ((n : ℝ) - 2) / n)]
  calc
    _ ≤ ((n : ℝ) - 2) / n * (K * (α - 1) ^ 2) := by gcongr
    _ ≤ 1 * (K * (α - 1) ^ 2) := by
      gcongr
      exact (div_le_iff₀ hn₀).mpr (by linarith)
    _ = _ := by ring

end SigmaModel.CostAngleSpeed

namespace SigmaModel

theorem CostAngleSpeed.proof : CostAngleSpeed.Stmt := by
  intro n hn a ha
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : 1 ≤ (n : ℝ) / ((n : ℝ) - 2) :=
    (le_div_iff₀ (by linarith)).mpr (by linarith)
  obtain ⟨K, hK, hTaylor⟩ := CostAngleSpeed.power_quadratic_remainder (a / 2) (by linarith)
  obtain ⟨D, hD, hStiff⟩ := CostAngleSpeed.power_quadratic_remainder _ hp
  refine ⟨a * ((n : ℝ) + 1 + D) + 8 * K, by positivity, ?_⟩
  intro ι _ _ e v α hα hα' A hA hh hN P M
  let m := (Fintype.card ι : ℝ)
  let t (x : ι) := ‖Matrix.toEuclideanLin A (v x : Amb n)‖
  let d (x : ι) := ‖(v x : Amb n) - (e : Amb n)‖ ^ 2
  let s := (1 - α ^ ((n : ℝ) / ((n : ℝ) - 2))) / n
  let E := ‖P * M * P - s • P‖
  have ht : ∀ x, t x ^ 2 ≤ 1 := fun x =>
    sub_nonneg.mp (CostAngleSpeed.speed_deficit e (v x) A hA hh hN).1
  have hd : ∀ x, 1 - t x ^ 2 ≤ d x := fun x =>
    (CostAngleSpeed.speed_deficit e (v x) A hA hh hN).2
  have hpow := CostAngleSpeed.average_power_error a K α (by linarith) hα hα' t d
    (fun _ => norm_nonneg _) ht hd hK hTaylor
  change |m⁻¹ * (∑ x, (t x / Real.sqrt α) ^ a) - 1| ≤
    (a * ((n : ℝ) + 1 + D) + 8 * K) * (E + (1 - α) ^ 2 +
      m⁻¹ * ∑ x, ‖(v x : Amb n) - (e : Amb n)‖ ^ 4)
  have hsq := CostAngleSpeed.mean_speed_error e v A hA hh hN s
  change |m⁻¹ * (∑ x, t x ^ 2) - (1 - ((n : ℝ) - 2) * s)| ≤ ((n : ℝ) + 1) * E at hsq
  have hst := CostAngleSpeed.stiffness_taylor n hn D hD hStiff α hα hα'
  change |1 - ((n : ℝ) - 2) * s - α| ≤ D * (1 - α) ^ 2 at hst
  have habs : |m⁻¹ * (∑ x, t x ^ 2) - α| ≤ ((n : ℝ) + 1) * E + D * (1 - α) ^ 2 := by
    have h := abs_sub_le (m⁻¹ * ∑ x, t x ^ 2) (1 - ((n : ℝ) - 2) * s) α
    exact h.trans (add_le_add hsq hst)
  have hα₀ : 0 < α := by linarith
  have hnorm : |(m⁻¹ * (∑ x, t x ^ 2)) / α - 1| ≤
      2 * (((n : ℝ) + 1) * E + D * (1 - α) ^ 2) := by
    rw [div_sub_one hα₀.ne', abs_div, abs_of_pos hα₀]
    apply (div_le_iff₀ hα₀).mpr
    apply habs.trans
    have hpos : 0 ≤ ((n : ℝ) + 1) * E + D * (1 - α) ^ 2 :=
      add_nonneg (mul_nonneg (by linarith) (norm_nonneg _)) (mul_nonneg hD (sq_nonneg _))
    nlinarith [mul_nonneg hpos (show 0 ≤ 2 * α - 1 by linarith)]
  have hd' : ∀ x : ι, d x ^ 2 = ‖(v x : Amb n) - (e : Amb n)‖ ^ 4 := by
    intro x
    dsimp [d]
    ring
  simp only [hd'] at hpow
  have hE : 0 ≤ E := norm_nonneg _
  have hch : 0 ≤ m⁻¹ * ∑ x, ‖(v x : Amb n) - (e : Amb n)‖ ^ 4 := by
    dsimp [m]
    positivity
  refine hpow.trans ?_
  let W := m⁻¹ * ∑ x, ‖(v x : Amb n) - (e : Amb n)‖ ^ 4
  let C := a * ((n : ℝ) + 1 + D) + 8 * K
  change (a / 2) * |m⁻¹ * (∑ x, t x ^ 2) / α - 1| +
    8 * K * ((1 - α) ^ 2 + W) ≤ C * (E + (1 - α) ^ 2 + W)
  have hmul := mul_le_mul_of_nonneg_left hnorm (show 0 ≤ a / 2 by linarith)
  have ha₀ : 0 ≤ a := by linarith
  have hN₀ : 0 ≤ (n : ℝ) + 1 := by linarith
  have h1 : a * ((n : ℝ) + 1) ≤ C := by
    dsimp [C]
    nlinarith [mul_nonneg ha₀ hD]
  have h2 : a * D + 8 * K ≤ C := by
    dsimp [C]
    nlinarith [mul_nonneg ha₀ hN₀]
  have h3 : 8 * K ≤ C := by
    dsimp [C]
    nlinarith [mul_nonneg ha₀ (add_nonneg hN₀ hD)]
  calc
    _ ≤ (a / 2) * (2 * (((n : ℝ) + 1) * E + D * (1 - α) ^ 2)) +
        8 * K * ((1 - α) ^ 2 + W) := add_le_add_left hmul _
    _ = (a * ((n : ℝ) + 1)) * E + (a * D + 8 * K) * (1 - α) ^ 2 + 8 * K * W := by ring
    _ ≤ C * E + C * (1 - α) ^ 2 + C * W :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_right h1 hE)
        (mul_le_mul_of_nonneg_right h2 (sq_nonneg _))) (mul_le_mul_of_nonneg_right h3 hch)
    _ = _ := by ring

end SigmaModel


