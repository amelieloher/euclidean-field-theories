module

public import SigmaModel.Proofs.Tools.TorusDist.Sums
public import SigmaModel.Proofs.Tools.TorusDist.Distance
public import SigmaModel.Proofs.Tools.Kernels.BlockColumns
public import SigmaModel.Proofs.Lift.Gradient.Prediction

/-! Uniform row and column bounds for the edge kernel in L4256 and L4281. -/

public section

namespace SigmaModel.LiftLag

open Tools
open scoped Matrix NNReal

/-- Polynomial Euclidean quotient distance profiles have uniform mass. -/
theorem inverseDistance_mass : ∃ R : ℝ, 0 < R ∧
    ∀ {G : Type} [AddCommGroup G] [Fintype G] (T : Periods G) (o : G),
      ∑ y, (1 + T.dist o y)⁻¹ ^ 10 ≤ R := by
  let S := 4 * ∑' r : ℕ, (1 + (r : ℝ)) ^ (-9 : ℝ)
  refine ⟨1 + 2 ^ 10 * S, ?_, ?_⟩
  · have hS : 0 ≤ S := by
      dsimp [S]
      exact mul_nonneg (by norm_num) (tsum_nonneg fun _ => by positivity)
    positivity
  intro G _ _ T o
  have h := (sum_poly_graphDist (by norm_num : (-10 : ℝ) < -2) T o).2
  rw [tsum_fintype] at h
  have hs : ∑ y, (1 + (T.graphDist o y : ℝ)) ^ (-10 : ℝ) ≤ S := by
    simpa only [S, show (-10 : ℝ) + 1 = -9 by norm_num] using h
  have hpt (y : G) : (1 + T.dist o y)⁻¹ ^ 10 ≤
      2 ^ 10 * (1 + (T.graphDist o y : ℝ)) ^ (-10 : ℝ) := by
    have hd := dist_nonneg T o y
    have hg := graphDist_le_two_dist T o y
    rw [show (-10 : ℝ) = -(10 : ℕ) by norm_num, Real.rpow_neg (by positivity),
      Real.rpow_natCast, ← inv_pow, ← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    calc
      _ ≤ ((1 + (T.graphDist o y : ℝ)) / 2)⁻¹ :=
        (inv_le_inv₀ (by positivity) (by positivity)).2 (by linarith)
      _ = _ := by rw [inv_div, div_eq_mul_inv]
  calc
    _ ≤ ∑ y, 2 ^ 10 * (1 + (T.graphDist o y : ℝ)) ^ (-10 : ℝ) :=
      Finset.sum_le_sum fun y _ => hpt y
    _ ≤ 2 ^ 10 * S := by rw [← Finset.mul_sum]; gcongr
    _ ≤ _ := by linarith

/-- The positive edge majorant at a single step. -/
@[expose] noncomputable def edgeWeight {G H : Type} [AddCommGroup G] [AddCommGroup H]
    (g : StepGrid) (T : Periods G) (U : Periods H) (x : G) (e : EdgeOf H) : ℝ≥0 :=
  ⟨(1 + U.dist (T.blockOf g U x) e.1)⁻¹ ^ 10, by
    have := dist_nonneg U (T.blockOf g U x) e.1
    positivity⟩

theorem edgeWeight_sums {R : ℝ}
    (hR : ∀ {G : Type} [AddCommGroup G] [Fintype G] (T : Periods G) (o : G),
      ∑ y, (1 + T.dist o y)⁻¹ ^ 10 ≤ R)
    {G H : Type} [AddCommGroup G] [AddCommGroup H] [Fintype G] [Fintype H]
    {φ : ℝ → ℝ} {L : ℕ} {T : Periods G} {U : Periods H}
    (hg : (ordinaryGrid φ L).IsLawful) (hT : T.IsCoarse (ordinaryGrid φ L) U) :
    (∀ x, ∑ e, (edgeWeight (ordinaryGrid φ L) T U x e : ℝ) ≤ 2 * R) ∧
      ∀ e, ∑ x, (edgeWeight (ordinaryGrid φ L) T U x e : ℝ) ≤ (L : ℝ)^2 * R := by
  let K (x : G) (y : H) := (1 + U.dist (T.blockOf (ordinaryGrid φ L) U x) y)⁻¹ ^ 10
  have hrow (x : G) : ∑ y, K x y ≤ R := hR U _
  refine ⟨fun x => ?_, fun e => ?_⟩
  · change ∑ e : H × Fin 2, K x e.1 ≤ _
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hrow x) (by norm_num)
  · have h := ordinary_column_sum_le_of_covariant hg hT K
      (fun x y => by
        dsimp [K]
        have := dist_nonneg U (T.blockOf (ordinaryGrid φ L) U x) y
        positivity)
      (fun x y z => by
        dsimp [K]
        rw [LiftGradientProof.block_shift hg T U hT, dist_translate])
      (fun x => ⟨(hasSum_fintype (K x)).summable, by simpa only [tsum_fintype] using hrow x⟩) e.1
    change ∑ x, K x e.1 ≤ _
    simpa only [tsum_fintype] using h.2

end SigmaModel.LiftLag
