module

public import SigmaModel.Proofs.Mob.ProjectionGram.LocalGeometry
public import SigmaModel.Statements.Mob.Direction

/-! Transfer of the local angular moment estimate to microscopic directions, L5286–L5322. -/

public section

open Matrix
open scoped Matrix Matrix.Norms.L2Operator

namespace SigmaModel.MobProjectionGramAux

noncomputable section

variable {ι : Type*} [Fintype ι] [Nonempty ι]

private theorem avg_abs_sub_le (f g : ι → ℝ) :
    |(Fintype.card ι : ℝ)⁻¹ * ∑ i, f i - (Fintype.card ι : ℝ)⁻¹ * ∑ i, g i| ≤
      (Fintype.card ι : ℝ)⁻¹ * ∑ i, |f i - g i| := by
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)

private theorem scaled_power_difference {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hA' : A ≤ 1) (hB' : B ≤ 1) {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 2) (r : ℕ) :
    |(s * A) ^ (2 * r) - (s * B) ^ (2 * r)| ≤
      (4 : ℝ) ^ r * r * |A ^ 2 - B ^ 2| := by
  rw [mul_pow, mul_pow, ← mul_sub, abs_mul, abs_of_nonneg (pow_nonneg hs _),
    pow_mul A, pow_mul B]
  have h := abs_pow_sub_pow_le (a := A ^ 2) (b := B ^ 2) (n := r)
  rw [abs_of_nonneg (sq_nonneg A), abs_of_nonneg (sq_nonneg B)] at h
  have hmax : max (A ^ 2) (B ^ 2) ≤ 1 := max_le (by nlinarith) (by nlinarith)
  have hpow := pow_le_one₀ (show 0 ≤ max (A ^ 2) (B ^ 2) by positivity) hmax (n := r - 1)
  have h' : |(A ^ 2) ^ r - (B ^ 2) ^ r| ≤ |A ^ 2 - B ^ 2| * r := by
    exact h.trans (mul_le_of_le_one_right (by positivity) hpow)
  rw [pow_mul s]
  have hs2 : s ^ 2 ≤ 4 := by nlinarith
  calc
    _ ≤ (4 : ℝ) ^ r * (|A ^ 2 - B ^ 2| * r) := by
      exact mul_le_mul (pow_le_pow_left₀ (sq_nonneg _) hs2 _) h'
        (abs_nonneg _) (by positivity)
    _ = _ := by ring

omit [Nonempty ι] in
private theorem homogeneous_observed {n : ℕ} (u : Sph n) (z : ι → Sph n)
    (s : ℝ) (r : ℕ) (hr : 0 < r) (K : ℝ)
    (hobs : ∀ w : Amb n, ‖w‖ = 1 → inner ℝ (u : Amb n) w = 0 →
      |(Fintype.card ι : ℝ)⁻¹ * ∑ i,
        (s * ‖toEuclideanLin (mobProjection (z i : Amb n)) w‖) ^ (2 * r) - 1| ≤ K)
    (w : Amb n) (hw : inner ℝ (u : Amb n) w = 0) :
    |(Fintype.card ι : ℝ)⁻¹ * ∑ i,
        (s * ‖toEuclideanLin (mobProjection (z i : Amb n)) w‖) ^ (2 * r) -
        ‖w‖ ^ (2 * r)| ≤ K * ‖w‖ ^ (2 * r) := by
  by_cases hz : w = 0
  · simp [hz, show 2 * r ≠ 0 by omega]
  have hp : 0 < ‖w‖ := norm_pos_iff.mpr hz
  let v := ‖w‖⁻¹ • w
  have hv : ‖v‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le), inv_mul_cancel₀ hp.ne']
  have hvt : inner ℝ (u : Amb n) v = 0 := by
    rw [real_inner_smul_right, hw, mul_zero]
  have hwv : w = ‖w‖ • v := by dsimp [v]; rw [smul_smul, mul_inv_cancel₀ hp.ne', one_smul]
  have h := hobs v hv hvt
  have he (i : ι) : (s * ‖toEuclideanLin (mobProjection (z i : Amb n)) w‖) ^ (2 * r) =
      ‖w‖ ^ (2 * r) * (s * ‖toEuclideanLin (mobProjection (z i : Amb n)) v‖) ^ (2 * r) := by
    conv_lhs => rw [hwv]
    rw [map_smul, norm_smul, Real.norm_of_nonneg hp.le, mul_left_comm s, mul_pow]
  simp_rw [he, ← Finset.mul_sum, mul_left_comm (Fintype.card ι : ℝ)⁻¹]
  rw [← mul_sub_one, abs_mul, abs_of_nonneg (pow_nonneg hp.le _)]
  exact (mul_le_mul_of_nonneg_left h (pow_nonneg hp.le _)).trans_eq (mul_comm _ _)

theorem local_power_comparison {n : ℕ} (e : Amb n) (v : ι → Amb n)
    (u : Sph n) (z : ι → Sph n) (s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 2)
    (r : ℕ) (hr : 0 < r) (K : ℝ) (hK : 0 ≤ K)
    (hv : ∀ i, v i = 0 ∨ ‖v i‖ = 1)
    {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hobs : ∀ w : Amb n, ‖w‖ = 1 → inner ℝ (u : Amb n) w = 0 →
      |(Fintype.card ι : ℝ)⁻¹ * ∑ i,
        (s * ‖toEuclideanLin (mobProjection (z i : Amb n)) w‖) ^ (2 * r) - 1| ≤ K)
    (w : Amb n) (hw : ‖w‖ = 1) (ht : inner ℝ e w = 0) :
    |(Fintype.card ι : ℝ)⁻¹ * ∑ i,
        (s * ‖toEuclideanLin (mobProjection (v i)) w‖) ^ (2 * r) - 1| ≤
      K + (4 : ℝ) ^ r * r *
        ((Fintype.card ι : ℝ)⁻¹ * ∑ i,
          (7 * ε⁻¹ * (‖e - (u : Amb n)‖ ^ 2 + ‖v i - (z i : Amb n)‖ ^ 2) +
            ε * ‖(z i : Amb n) - u‖ ^ 2)) + r * ‖e - (u : Amb n)‖ ^ 2 := by
  let w₀ := toEuclideanLin (mobProjection (u : Amb n)) w
  have hu : ‖(u : Amb n)‖ = 1 := by simp
  have hw₀ : ‖w₀‖ ≤ 1 := (projection_vector_norm _ _ hu.le).trans_eq hw
  let f := fun i => (s * ‖toEuclideanLin (mobProjection (v i)) w‖) ^ (2 * r)
  let g := fun i => (s * ‖toEuclideanLin (mobProjection (z i : Amb n)) w₀‖) ^ (2 * r)
  have hstep := homogeneous_observed u z s r hr K hobs w₀
    (projection_tangent _ _ (Or.inr hu))
  have hstep' : |(Fintype.card ι : ℝ)⁻¹ * ∑ i, g i - ‖w₀‖ ^ (2 * r)| ≤ K :=
    hstep.trans (mul_le_of_le_one_right hK (pow_le_one₀ (norm_nonneg _) hw₀))
  have hdiff (i : ι) :
      |f i - g i| ≤ (4 : ℝ) ^ r * r *
        (7 * ε⁻¹ * (‖e - (u : Amb n)‖ ^ 2 + ‖v i - (z i : Amb n)‖ ^ 2) +
          ε * ‖(z i : Amb n) - u‖ ^ 2) := by
    have hv₁ : ‖v i‖ ≤ 1 := by rcases hv i with h | h <;> simp [h]
    have hz : ‖(z i : Amb n)‖ = 1 := by simp
    refine (scaled_power_difference (norm_nonneg _) (norm_nonneg _)
      ((projection_vector_norm _ _ hv₁).trans_eq hw)
      ((projection_vector_norm _ _ hz.le).trans hw₀) hs hs' r).trans ?_
    exact mul_le_mul_of_nonneg_left (projected_length_compare e (v i) u (z i) w
      (hv i) hw ht hε hε₁) (by positivity)
  have hsum := (avg_abs_sub_le f g).trans
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hdiff i) (by positivity))
  rw [← Finset.mul_sum, mul_left_comm (Fintype.card ι : ℝ)⁻¹] at hsum
  have hd : |inner ℝ (u : Amb n) w| ≤ ‖e - (u : Amb n)‖ := by
    have h := abs_real_inner_le_norm (e - (u : Amb n)) w
    rw [inner_sub_left, ht, zero_sub, abs_neg, hw, mul_one] at h
    exact h
  have hsq : |‖w₀‖ ^ 2 - 1| ≤ ‖e - (u : Amb n)‖ ^ 2 := by
    rw [show ‖w₀‖ ^ 2 = ‖w‖ ^ 2 - inner ℝ (u : Amb n) w ^ 2 from
      projection_norm_sq _ _ (Or.inr hu), hw]
    rw [show (1 : ℝ) ^ 2 - inner ℝ (u : Amb n) w ^ 2 - 1 =
      -(inner ℝ (u : Amb n) w ^ 2) by ring, abs_neg, abs_of_nonneg (sq_nonneg _),
      ← sq_abs (inner ℝ (u : Amb n) w)]
    exact pow_le_pow_left₀ (abs_nonneg _) hd 2
  have hrpow : |‖w₀‖ ^ (2 * r) - 1| ≤ r * ‖e - (u : Amb n)‖ ^ 2 := by
    rw [pow_mul]
    conv_lhs => arg 1; arg 2; rw [← one_pow r]
    refine (abs_pow_sub_pow_le (‖w₀‖ ^ 2) 1 r).trans ?_
    rw [abs_of_nonneg (sq_nonneg ‖w₀‖), abs_one, max_eq_right (by nlinarith [norm_nonneg w₀]),
      one_pow, mul_one]
    exact (mul_le_mul_of_nonneg_right hsq (by positivity)).trans_eq (mul_comm _ _)
  change |(Fintype.card ι : ℝ)⁻¹ * ∑ i, f i - 1| ≤ _
  have he : (Fintype.card ι : ℝ)⁻¹ * ∑ i, f i - 1 =
      ((Fintype.card ι : ℝ)⁻¹ * ∑ i, f i - (Fintype.card ι : ℝ)⁻¹ * ∑ i, g i) +
      ((Fintype.card ι : ℝ)⁻¹ * ∑ i, g i - ‖w₀‖ ^ (2 * r)) +
        (‖w₀‖ ^ (2 * r) - 1) := by ring
  rw [he]
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add hsum hstep')) hrpow) |>.trans_eq (by ring)

end

end SigmaModel.MobProjectionGramAux
