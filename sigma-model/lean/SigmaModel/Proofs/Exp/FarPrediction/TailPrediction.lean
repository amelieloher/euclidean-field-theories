module

public import SigmaModel.Proofs.Exp.FarPrediction.PredictorRow
public import SigmaModel.Proofs.Exp.FarPrediction.LocalSpins
public import SigmaModel.Proofs.Exp.FarPrediction.CutGeometry

/-! The omitted predictor tail with polynomially growing rotation fields (L1378–L1402). -/

public section

namespace SigmaModel.FarPrediction

open ExpCentreMean
open scoped Matrix

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G') (o : G')

theorem exterior_centre_distance (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    {x : G} (hx : X.T.blockOf X.g X.T' x = o) {Y : Lattice}
    (hY : ¬ keepBlock X o (X.T'.proj Y)) :
    X.M / (4 * (X.g.side : ℝ)) - 1 ≤ X.g.centreDist (X.T.lift x) Y / X.g.side := by
  have hh := site_parent_within hg hc x
  rw [hx] at hh
  have h₁ : PlaceWithin X.T (X.g.centreDist (X.T.lift x) Y) (X.T.sitePlace x)
      (X.g.blockPlace (X.T'.lift (X.T'.proj Y))) := by
    apply block_lift_within hc
    apply PlaceWithin.of_plane
    change placeDist (2 • X.T.lift x) (X.g.blockPlace Y) ≤ _
    rw [centre_place_distance]
  have hnear := hh.symm.trans h₁
  have hfar : (X.M : ℝ) / 4 < X.g.side + X.g.centreDist (X.T.lift x) Y := by
    by_contra! hn
    exact hY (hnear.mono hn)
  have hside : (0 : ℝ) < X.g.side := by exact_mod_cast hg.side_pos
  have h := div_le_div_of_nonneg_right hfar.le hside.le
  rw [add_div, div_self hside.ne'] at h
  rw [← div_div]
  linarith

open Classical in
/-- The full predictor row restricted to the exterior is exponentially small,
even after paying a fixed polynomial in the anchored distance. -/
theorem predictor_exterior_moment {a : ℝ} (ha : 0 < a) (d : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (G G' : Type)
      [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G') (o : G') (x : G),
      X.g.IsLawful → X.T.IsCoarse X.g X.T' → X.T.blockOf X.g X.T' x = o →
      ∀ (A : Lattice → Lattice → ℝ) (B : ℝ),
      Summable (fun Y => Real.exp (a * (X.g.centreDist (X.T.lift x) Y / X.g.side)) *
          |A (X.T.lift x) Y|) →
      (∑' Y, Real.exp (a * (X.g.centreDist (X.T.lift x) Y / X.g.side)) *
          |A (X.T.lift x) Y|) ≤ B →
      let w (Y : G') : ℝ := if keepBlock X o Y then 0 else (1 + (X.T'.graphDist Y o : ℝ)) ^ d
      Summable (fun Y => |foldKernel X.T.lift X.T'.proj A x Y| * w Y) ∧
      (∑' Y, |foldKernel X.T.lift X.T'.proj A x Y| * w Y) ≤
        D * B * Real.exp (-(a / 2) * (X.M / (4 * (X.g.side : ℝ)) - 1)) := by
  classical
  obtain ⟨D, hD, hd⟩ := polynomial_le_exp (by linarith : 0 < a / 2) d
  refine ⟨9 ^ d * D, by positivity, ?_⟩
  intro 𝕜 _ n G G' _ _ X o x hg hc hx A B hs hB
  let t (Y : Lattice) := X.g.centreDist (X.T.lift x) Y / X.g.side
  let f (Y : Lattice) := A (X.T.lift x) Y
  let w (Y : G') : ℝ := if keepBlock X o Y then 0 else (1 + (X.T'.graphDist Y o : ℝ)) ^ d
  let W := 9 ^ d * D * Real.exp (-(a / 2) * (X.M / (4 * (X.g.side : ℝ)) - 1))
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have ht (Y : Lattice) : 0 ≤ t Y := by dsimp [t, StepGrid.centreDist]; positivity
  have hbase : Summable (fun Y => |f Y|) := hs.of_nonneg_of_le (fun Y => abs_nonneg _) fun Y =>
    le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_exp (mul_nonneg ha.le (ht Y)))
  have hw (Y : G') : 0 ≤ w Y := by dsimp [w]; split_ifs <;> positivity
  have hb (Y : Lattice) : |f Y| * w (X.T'.proj Y) ≤ W * (Real.exp (a * t Y) * |f Y|) := by
    by_cases hY : keepBlock X o (X.T'.proj Y)
    · simp only [w, ite_eq_left hY, mul_zero]
      positivity
    · have hgraph := graphDist_pred_bound hg hx Y
      have hle : 1 + (X.T'.graphDist (X.T'.proj Y) o : ℝ) ≤ 9 * (1 + t Y) := by
        change (X.T'.graphDist (X.T'.proj Y) o : ℝ) ≤ 8 * (1 + t Y) at hgraph
        linarith [ht Y]
      have hpow := pow_le_pow_left₀ (by positivity :
        0 ≤ 1 + (X.T'.graphDist (X.T'.proj Y) o : ℝ)) hle d
      have hfar := exterior_centre_distance X o hg hc hx hY
      have hExp : Real.exp (a / 2 * t Y) ≤
          Real.exp (-(a / 2) * (X.M / (4 * (X.g.side : ℝ)) - 1)) * Real.exp (a * t Y) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        exact (by nlinarith [mul_nonneg ha.le (sub_nonneg.mpr hfar)])
      simp only [w, ite_eq_right hY]
      calc
        _ ≤ |f Y| * (9 * (1 + t Y)) ^ d := mul_le_mul_of_nonneg_left hpow (abs_nonneg _)
        _ = 9 ^ d * (|f Y| * (1 + t Y) ^ d) := by rw [mul_pow]; ring
        _ ≤ 9 ^ d * (|f Y| * (D * Real.exp (a / 2 * t Y))) := by
          gcongr
          exact hd _ (ht Y)
        _ ≤ _ := by
          dsimp [W]
          calc
            _ ≤ 9 ^ d * (|f Y| * (D *
                (Real.exp (-(a / 2) * (X.M / (4 * (X.g.side : ℝ)) - 1)) *
                  Real.exp (a * t Y)))) := by gcongr
            _ = _ := by ring
  have hmajor := hs.mul_left W
  have hweighted := hmajor.of_nonneg_of_le (fun Y => mul_nonneg (abs_nonneg _) (hw _)) hb
  obtain ⟨hfold, hfold'⟩ := fold_moments X.T'.proj hw hbase hweighted
  refine ⟨hfold, hfold'.trans ((hweighted.tsum_le_tsum hb hmajor).trans ?_)⟩
  rw [tsum_mul_left]
  exact (mul_le_mul_of_nonneg_left hB hW).trans_eq (by dsimp [W]; ring)

end SigmaModel.FarPrediction
