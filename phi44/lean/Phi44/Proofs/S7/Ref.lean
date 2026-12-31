module

public import Phi44.Statements.S7.GaussianReference
public import Phi44.Proofs.S7.Ref.Gamma
public import Phi44.Proofs.S7.Ref.CovarianceDecay
public import Phi44.Proofs.S7.Ref.ProfileRow
import Phi44.Proofs.S7.Ref.ConstantMode
import Phi44.Proofs.S7.Ref.Stiffness
import Phi44.Proofs.Foundations.S7.RefMat.ReferenceInvertible

/-!
# Proposition 7.1: the Gaussian reference chain

The separate bounds in paper lines 615–636 are combined by taking
a common absolute decay rate and upper constant.
-/

open Matrix

namespace Phi44.Proofs

/-- Proposition 7.1 from the plane-wave, alias, inequality, Fourier,
contour, and random-walk statements for the reference. -/
public theorem gaussianReference_of (h1 : Phi44.GaussianReference.planeWave.Stmt)
    (h2 : Phi44.GaussianReference.alias.Stmt) (h3 : Phi44.GaussianReference.inequalities.Stmt)
    (h4 : Phi44.TorusFourier.Stmt) (h5 : Phi44.TorusPoissonSummation.Stmt)
    (h6 : Phi44.ContourShift.periodic.Stmt) (h7 : Phi44.RandomWalkKernel.gaussianBound.Stmt)
    (h8 : Phi44.RandomWalkKernel.torus.Stmt) : Phi44.GaussianReference.Stmt := by
  obtain ⟨p, hp, P, hP, hprec⟩ := refPrecision_decay h1 h2 h4 h5 h6
  obtain ⟨j, hj, J, hJ, hprofile⟩ := condMean_decay_graph h1 h2 h4 h5 h6
  obtain ⟨g, hg, G, hG, hgamma⟩ := refGamma_decay h1 h2 h3 h4 h5 h6
  obtain ⟨A, hA, hcov⟩ := refCov_decay h1 h7 h8
  obtain ⟨B, hB, hrow⟩ := refJ_row_sum_le h1 h2 h4 h5 h6
  let c := min (1 / 36 : ℝ) (min p (min j g))
  let C := 3072 + P + 6 * J + G + A + B
  have hc : 0 < c := lt_min (by norm_num) (lt_min hp (lt_min hj hg))
  have hcp : c ≤ p := (min_le_right ..).trans (min_le_left ..)
  have hcj : c ≤ j := (min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..))
  have hcg : c ≤ g := (min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..))
  have hC : 0 < C := by dsimp only [C]; positivity
  have hPC : P ≤ C := by dsimp only [C]; linarith only [hJ, hG, hA, hB]
  have hJC : 6 * J ≤ C := by dsimp only [C]; linarith only [hP, hG, hA, hB]
  have hGC : G ≤ C := by dsimp only [C]; linarith only [hP, hJ, hA, hB]
  have hAC : A ≤ C := by dsimp only [C]; linarith only [hP, hJ, hG, hB]
  have hBC : B ≤ C := by dsimp only [C]; linarith only [hP, hJ, hG, hA]
  have hFormC : (3072 : ℝ) ≤ C := by dsimp only [C]; linarith only [hP, hJ, hG, hA, hB]
  refine ⟨c, hc, C, hC, ?_⟩
  intro b _ hb hodd
  constructor
  · intro N _ hN m ν hν t ht
    have hνpos : 0 < ν := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hν.1
    obtain ⟨hl, hu⟩ := refPrecision_form_bounds_of_le h1 h2 h4 hb hodd hN m hν ht
      (min_le_left .. : c ≤ 1 / 36) hFormC
    refine ⟨((referenceMatricesPosDef N).2 b m ν t hνpos ht.1).2,
      refPrecision_differentiableAt_stiffness b m N ν t hνpos ht.1,
      fun i hi => condMean_differentiableAt_stiffness b i m N hi ν t hνpos ht.1, hl, hu,
      ?_, ?_, ?_,
      condMean_zero_mulVec_const h1 b m N hodd ν t hνpos ht.1,
      refPrecision_hasDerivAt_mass b m N ν t hνpos ht.1, ?_⟩
    · intro x y
      have hd : 0 ≤ torusDist x y := Real.sqrt_nonneg _
      have he := Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_right hcp hd] :
        -p * torusDist x y ≤ -c * torusDist x y)
      exact (hprec b N hb hodd hN m ν hν t ht x y).trans
        (mul_le_mul hPC he (Real.exp_pos _).le hC.le)
    · intro i hi x y
      let S : ℝ := (b : ℝ) ^ (m - i)
      let R := Real.exp (-j * (torusDist1 x (scaleSite (b ^ (m - i)) y) : ℝ) / S)
      have hS : 0 < S := pow_pos (Nat.cast_pos.mpr (NeZero.pos b)) _
      obtain ⟨hv, hd, hg'⟩ := hprofile b N hb hodd hN m ν hν t ht i hi x y
      have hsum : S * ∑ k, |condMean b i m N ν t (x + unitSite k) y - condMean b i m N ν t x y| ≤
          4 * (J * S⁻¹ * R) := by
        calc
          _ ≤ S * ∑ _k : Fin 4, J * (S ^ 2)⁻¹ * R :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hg' k) hS.le
          _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_ofNat]; field_simp
      have htot := add_le_add (add_le_add hv hd) hsum
      refine htot.trans ((show J * S⁻¹ * R + J * S⁻¹ * R + 4 * (J * S⁻¹ * R) =
        (6 * J) * S⁻¹ * R by ring).le.trans ?_)
      have hcmp : c * torusDist x (scaleSite (b ^ (m - i)) y) ≤
          j * (torusDist1 x (scaleSite (b ^ (m - i)) y) : ℝ) :=
        mul_le_mul hcj (torusDist_le_dist1 ..) (Real.sqrt_nonneg _) hj.le
      have he : R ≤ Real.exp (-c * torusDist x (scaleSite (b ^ (m - i)) y) / S) :=
        Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith only [hcmp]) hS.le)
      exact mul_le_mul (mul_le_mul_of_nonneg_right hJC (inv_nonneg.mpr hS.le)) he
        (Real.exp_pos _).le (by positivity)
    · intro h x y
      exact (hcov b N hb hodd m ν hν t ht h x y).trans
        (div_le_div_of_nonneg_right hAC (sq_nonneg _))
    · intro hm x
      exact (hrow b N hb hodd hN m ν hν t ht hm x).trans
        (div_le_div_of_nonneg_right hBC (Nat.cast_nonneg _))
  · intro N _ hN m ν hν t ht x y
    have hd : 0 ≤ torusDist x y := Real.sqrt_nonneg _
    have he := Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
      (by nlinarith only [mul_le_mul_of_nonneg_right hcg hd] :
        -g * torusDist x y ≤ -c * torusDist x y) (Nat.cast_nonneg b))
    exact (hgamma b N hb hodd hN m ν hν t ht x y).trans
      (mul_le_mul hGC he (Real.exp_pos _).le hC.le)

end Phi44.Proofs
