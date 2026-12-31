module

public import SigmaModel.Proofs.Tools.TorusDist.Sums
public import SigmaModel.Proofs.Tools.TorusDist.Distance
public import SigmaModel.Proofs.Tools.Kernels.BlockColumns
public import SigmaModel.Proofs.Exp.Failure.Geometry

/-! Period-independent polynomial row and column sums for the one-step
edge majorant used at L4256–L4259. -/

public section

namespace SigmaModel.LiftPreliminary

open scoped Matrix
open Tools

/-- The inverse tenth-power Euclidean distance weight has uniformly bounded mass. -/
theorem polynomial_mass : ∃ R : ℝ, 0 < R ∧
    ∀ {G : Type} [AddCommGroup G] [Fintype G] (T : Periods G) (x : G),
      ∑ y, (1 + T.dist x y)⁻¹ ^ 10 ≤ R := by
  let C := 4 * ∑' r : ℕ, (1 + (r : ℝ)) ^ (-9 : ℝ)
  refine ⟨max 1 (2 ^ 10 * C), lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro G _ _ T x
  have h := sum_poly_graphDist (p := -10) (by norm_num) T x
  calc
    _ ≤ ∑ y : G, (2 : ℝ)^10 * (1 + (T.graphDist x y : ℝ)) ^ (-10 : ℝ) := by
      apply Finset.sum_le_sum
      intro y _
      have hd := dist_nonneg T x y
      have hle : 1 + (T.graphDist x y : ℝ) ≤ 2 * (1 + T.dist x y) := by
        linarith [graphDist_le_two_dist T x y]
      have hi : (1 + T.dist x y)⁻¹ ≤ 2 * (1 + (T.graphDist x y : ℝ))⁻¹ := by
        rw [← div_eq_mul_inv, inv_eq_one_div]
        apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
        linarith
      have hp := pow_le_pow_left₀ (inv_nonneg.mpr (by linarith : 0 ≤ 1 + T.dist x y))
        hi 10
      rw [mul_pow] at hp
      rw [show (-10 : ℝ) = -((10 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg (by positivity), Real.rpow_natCast, inv_pow]
      simpa only [inv_pow] using hp
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      have he : ∑ y : G, (1 + (T.graphDist x y : ℝ)) ^ (-10 : ℝ) ≤ C := by
        simpa only [tsum_fintype, show (-10 : ℝ) + 1 = -9 by norm_num, C] using h.2
      exact (mul_le_mul_of_nonneg_left he (by positivity)).trans (le_max_right _ _)


/-- For a block parent, the edge majorant has row mass twice the site mass and
column mass at most the number of block offsets times the site mass. -/
theorem edge_mass {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    [Fintype G] [Fintype G'] {g : StepGrid} {T : Periods G} {U : Periods G'}
    (hg : g.IsLawful) (hT : T.IsCoarse g U) (R : ℝ)
    (hR : ∀ y : G', ∑ z : G', (1 + U.dist y z)⁻¹ ^ 10 ≤ R) :
    (∀ x : G, ∑ e : EdgeOf G', (1 + U.dist (T.blockOf g U x) e.1)⁻¹ ^ 10 ≤ 2 * R) ∧
    ∀ e : EdgeOf G', ∑ x : G, (1 + U.dist (T.blockOf g U x) e.1)⁻¹ ^ 10 ≤
      (g.block.card : ℝ) * R := by
  classical
  constructor
  · intro x
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hR _) (by norm_num)
  · intro e
    let eqv := ObsEnergy.blockSiteEquiv hg hT
    have he (p : G' × g.block) : T.blockOf g U (eqv p) = p.1 := by
      rw [ObsEnergy.blockSiteEquiv_apply]
      exact ExpFailure.blockOf_siteOf hg hT p.1 p.2.property
    have hcov (x : G) (y : G') (z : Lattice) :
        (1 + U.dist (T.blockOf g U (x + T.proj (g.mat *ᵥ z))) (y + U.proj z))⁻¹ ^ 10 =
          (1 + U.dist (T.blockOf g U x) y)⁻¹ ^ 10 := by
      obtain ⟨p, rfl⟩ := eqv.surjective x
      rw [he, ObsEnergy.blockSiteEquiv_apply, ← siteOf_translate hT,
        ExpFailure.blockOf_siteOf hg hT _ p.2.property, dist_translate]
    have hcol := column_sum_le_of_block_covariant hg hT
      (fun x y => (1 + U.dist (T.blockOf g U x) y)⁻¹ ^ 10)
      (fun x y => pow_nonneg (inv_nonneg.mpr
        (by linarith [dist_nonneg U (T.blockOf g U x) y])) _)
      hcov (fun x => ⟨Summable.of_finite, by simpa only [tsum_fintype] using hR _⟩) e.1
    simpa only [tsum_fintype] using hcol.2

end SigmaModel.LiftPreliminary
