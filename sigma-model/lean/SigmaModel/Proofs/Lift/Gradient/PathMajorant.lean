module

public import SigmaModel.Proofs.Lift.Gradient.Paths
public import SigmaModel.Proofs.Tools.TorusDist.Sums
public import SigmaModel.Proofs.Tools.TorusDist.Distance

/-!
# Exponentially weighted path majorants (L4151–L4157)

The weighted sum of shortest path lengths is bounded uniformly in the period.
-/

public section

namespace SigmaModel.LiftGradientPaths

open Classical DriftHighPrediction

noncomputable section

private theorem exp_length_bound {a : ℝ} (ha : 0 < a) {Y : Type}
    [AddCommGroup Y] [Fintype Y] (T : Periods Y) (o : Y) :
    ∑ y, Real.exp (-a * T.dist o y) * (T.graphDist o y : ℝ) ≤
      (4 / a) * latticeExpSum (a / 2) := by
  have h (y : Y) : Real.exp (-a * T.dist o y) * (T.graphDist o y : ℝ) ≤
      (4 / a) * Real.exp (-(a / 2) * T.dist o y) := by
    let d := T.dist o y
    have hd : 0 ≤ d := Tools.dist_nonneg T o y
    have he := Real.add_one_le_exp (a / 2 * d)
    have hle : 2 * d ≤ (4 / a) * Real.exp (a / 2 * d) := by
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ ha).2
      linarith
    calc
      _ ≤ Real.exp (-a * d) * (2 * d) :=
        mul_le_mul_of_nonneg_left (Tools.graphDist_le_two_dist T o y) (by positivity)
      _ ≤ Real.exp (-a * d) * ((4 / a) * Real.exp (a / 2 * d)) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
      _ = _ := by rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
  refine (Finset.sum_le_sum fun y _ => h y).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left
    (by simpa only [tsum_fintype] using (dist_exp_mass T (half_pos ha) o).2)
    (by positivity)

/-- Exponential weights on translated paths give a uniform edge mass and bound
the corresponding weighted sum of differences of any normed group valued array. -/
theorem exists_exp_path_majorant {a : ℝ} (ha : 0 < a)
    {E : Type*} [SeminormedAddCommGroup E] :
    ∃ K : ℝ, 0 < K ∧
      ∀ {Y : Type} [AddCommGroup Y] [Fintype Y] (T : Periods Y),
      ∃ W : Y → EdgeOf Y → ℝ,
        (∀ o f, 0 ≤ W o f) ∧
        (∀ o, ∑ f, W o f ≤ K) ∧
        (∀ o f z, W (o + z) (f.1 + z, f.2) = W o f) ∧
        ∀ (F : Y → E) o,
          ∑ y, Real.exp (-a * T.dist o y) * ‖F y - F o‖ ≤
            ∑ f, W o f * ‖F (f.1 + T.step f.2) - F f.1‖ := by
  refine ⟨(4 / a) * latticeExpSum (a / 2),
    mul_pos (by positivity) (latticeExpSum_pos (half_pos ha)), ?_⟩
  intro Y _ _ T
  obtain ⟨Q, hQ, hm, hs, hb⟩ := exists_path_weights (E := E) T
  let W (o : Y) (f : EdgeOf Y) :=
    ∑ y, Real.exp (-a * T.dist o y) * Q o y f
  refine ⟨W, fun o f => Finset.sum_nonneg fun y _ =>
    mul_nonneg (Real.exp_nonneg _) (hQ o y f), ?_, ?_, ?_⟩
  · intro o
    dsimp only [W]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hm]
    exact exp_length_bound ha T o
  · intro o f z
    dsimp only [W]
    rw [← (Equiv.addRight z).sum_comp]
    apply Finset.sum_congr rfl
    intro y _
    change Real.exp (-a * T.dist (o + z) (y + z)) *
      Q (o + z) (y + z) (f.1 + z, f.2) = _
    rw [Tools.dist_translate, hs]
    simp
  · intro F o
    calc
      _ ≤ ∑ y, Real.exp (-a * T.dist o y) *
          ∑ f, Q o y f * ‖F (f.1 + T.step f.2) - F f.1‖ :=
        Finset.sum_le_sum fun y _ =>
          mul_le_mul_of_nonneg_left (hb F o y) (Real.exp_nonneg _)
      _ = _ := by
        simp_rw [Finset.mul_sum, ← mul_assoc]
        rw [Finset.sum_comm]
        simp_rw [← Finset.sum_mul, W]

/-- The polynomial edge profile in the one-step estimate has bounded mass
on every finite quotient. -/
theorem exists_poly_edge_mass : ∃ S : ℝ, 0 < S ∧
    ∀ {Y : Type} [AddCommGroup Y] [Fintype Y] (T : Periods Y) (o : Y),
      ∑ f : EdgeOf Y, (1 + T.dist o f.1)⁻¹ ^ 10 ≤ S := by
  let M := ∑' r : ℕ, (1 + (r : ℝ)) ^ (-10 + 1 : ℝ)
  refine ⟨1 + 2 * (2 : ℝ) ^ 10 * (4 * M), ?_, ?_⟩
  · have hM : 0 ≤ M := tsum_nonneg fun r => by positivity
    positivity
  intro Y _ _ T o
  have h (y : Y) : (1 + T.dist o y)⁻¹ ^ 10 ≤
      (2 : ℝ) ^ 10 * (1 + (T.graphDist o y : ℝ)) ^ (-10 : ℝ) := by
    have hd := Tools.dist_nonneg T o y
    have hg := Tools.graphDist_le_two_dist T o y
    have he : (1 + T.dist o y)⁻¹ ≤ 2 * (1 + (T.graphDist o y : ℝ))⁻¹ := by
      rw [← one_div, ← one_div, mul_one_div]
      exact (div_le_div_iff₀ (by positivity) (by positivity)).2 (by linarith)
    have hp := pow_le_pow_left₀ (by positivity : 0 ≤ (1 + T.dist o y)⁻¹) he 10
    rw [mul_pow] at hp
    rw [Real.rpow_neg (by positivity), Real.rpow_ofNat]
    simpa only [inv_pow] using hp
  have hm := (Tools.sum_poly_graphDist (p := -10) (by norm_num) T o).2
  rw [tsum_fintype] at hm
  have hs : ∑ y, (1 + T.dist o y)⁻¹ ^ 10 ≤ (2 : ℝ) ^ 10 * (4 * M) := by
    refine (Finset.sum_le_sum fun y _ => h y).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hm (by positivity)
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← Finset.mul_sum]
  linarith only [mul_le_mul_of_nonneg_left hs (by norm_num : (0 : ℝ) ≤ 2)]

end

end SigmaModel.LiftGradientPaths
