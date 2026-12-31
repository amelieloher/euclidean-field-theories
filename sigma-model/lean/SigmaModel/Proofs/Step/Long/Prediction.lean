module

public import SigmaModel.Proofs.Exp.FarPrediction.PredictorRow
public import SigmaModel.Proofs.Obs.Loads.Distance
public import SigmaModel.Proofs.Obs.Grid.IndexSpread
public import SigmaModel.Proofs.Tools.Place.Stencil
public import Mathlib.Analysis.Calculus.SmoothSeries
public import SigmaModel.Proofs.Obs.Loads.LoadSize
public import SigmaModel.Proofs.Exp.ResidualTerms.Geometry
public import SigmaModel.Proofs.Tools.TorusDist.Distance
public import SigmaModel.Statements.Step.Contract

/-! Weighted predictor derivatives for MovedLong (L1871–L1875).
The folded row moment gives a constant independent of the grid side. -/

public section

namespace SigmaModel.MovedLongAux

open scoped Matrix
open ObsLoads FarPrediction

/-- Parents of two sites have graph distance bounded in coarse units. -/
theorem block_dist_le {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    {T : Periods G} {T' : Periods G'} {g : StepGrid}
    (hg : g.IsLawful) (hT : Periods.IsCoarse g T T') (x y : G) :
    (T'.graphDist (T.blockOf g T' x) (T.blockOf g T' y) : ℝ) ≤
      4 * (1 + (T.graphDist x y : ℝ) / g.side) := by
  obtain ⟨z, hz, hn⟩ := graphDist_witness T x y
  let u := T.lift x
  have hu : T.proj u = x := T.proj_lift x
  have hv : T.proj (u + z) = y := by rw [map_add, hu, hz]; abel
  have hd := graphDist_le T' (z := g.index (u + z) - g.index u) (by rw [map_sub])
  have hd' : (T'.graphDist (T'.proj (g.index u)) (T'.proj (g.index (u + z))) : ℝ) ≤
      stepNorm (g.index (u + z) - g.index u) := by exact_mod_cast hd
  rw [← Tools.blockOf_proj hg hT u, ← Tools.blockOf_proj hg hT (u + z), hu, hv] at hd'
  have hi := (IndexSpread.proof g hg (u + z) u).1
  rw [show u + z - u = z by abel] at hi
  exact hd'.trans (hi.trans (by gcongr; simpa only [hn] using euclNorm_le_stepNorm z))

/-- Moving a polynomial row weight from the parent to an arbitrary anchor multiplies
the moment by the corresponding power of one plus their distance. -/
theorem shifted_moment {G : Type} [AddCommGroup G] (T : Periods G)
    (a : G → ℝ) (x o : G) (d : ℕ) {B : ℝ}
    (hs : Summable fun y => |a y| * (1 + (T.graphDist y x : ℝ)) ^ d)
    (hb : (∑' y, |a y| * (1 + (T.graphDist y x : ℝ)) ^ d) ≤ B) :
    Summable (fun y => |a y| * (1 + (T.graphDist y o : ℝ)) ^ d) ∧
      (∑' y, |a y| * (1 + (T.graphDist y o : ℝ)) ^ d) ≤
        B * (1 + (T.graphDist x o : ℝ)) ^ d := by
  let W := (1 + (T.graphDist x o : ℝ)) ^ d
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hle (y : G) : |a y| * (1 + (T.graphDist y o : ℝ)) ^ d ≤
      (|a y| * (1 + (T.graphDist y x : ℝ)) ^ d) * W := by
    have ht : (T.graphDist y o : ℝ) ≤
        (T.graphDist y x : ℝ) + (T.graphDist x o : ℝ) := by
      exact_mod_cast graphDist_triangle T y x o
    have h : 1 + (T.graphDist y o : ℝ) ≤
        (1 + (T.graphDist y x : ℝ)) * (1 + (T.graphDist x o : ℝ)) := by
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (T.graphDist y x))
        (Nat.cast_nonneg (α := ℝ) (T.graphDist x o))]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h d)
      (abs_nonneg _)).trans_eq (by rw [mul_pow, mul_assoc])
  have hs' := (hs.mul_right W).of_nonneg_of_le
    (fun y => mul_nonneg (abs_nonneg _) (by positivity)) hle
  refine ⟨hs', (hs'.tsum_le_tsum hle (hs.mul_right W)).trans ?_⟩
  rw [tsum_mul_right]
  exact mul_le_mul_of_nonneg_right hb hW

/-- Uniform positive-order derivative estimates for a rotated predictor, from its moments.
The moment hypothesis is for all orders to ensure smoothness of its full row action. -/
theorem predictor_derivatives (n : ℕ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {G : Type} [AddCommGroup G] (T : Periods G) (a : G → ℝ) (o x : G)
      (u B : ℝ) (m : ℕ) (A : Fin m → G → Skew n) (V : Config G n),
      0 ≤ u → m ≤ 8 → 0 ≤ B →
      (∀ k : ℕ, Summable fun y => |a y| * (1 + (T.graphDist y x : ℝ)) ^ k) →
      (∀ k ≤ 64, (∑' y, |a y| * (1 + (T.graphDist y x : ℝ)) ^ k) ≤ B) →
      (∀ j y v, ‖Matrix.toEuclideanLin (A j y : Matrix (Fin n) (Fin n) ℝ) v‖ ≤
        u * (1 + (T.graphDist y o : ℝ)) ^ 8 * ‖v‖) →
      let P := fun z => ∑' y, a y • (rotateSpins A z V y : Amb n)
      ContDiff ℝ 8 P ∧
        ∀ j ≤ 8, ‖iteratedFDeriv ℝ j P 0‖ ≤
          C * B * (u * (1 + (T.graphDist x o : ℝ)) ^ 8) ^ j := by
  obtain ⟨D, hD, hspin⟩ := rotated_spin_bound n 8
  refine ⟨(8 * D) ^ 8, one_le_pow₀ (by linarith), ?_⟩
  intro G _ T a o x u B m A V hu hm hB hs hb hA P
  have hw (k : ℕ) : Summable fun y => |a y| * (1 + (T.graphDist y o : ℝ)) ^ k :=
    (shifted_moment T a x o k (hs k) le_rfl).1
  let f (y : G) (z : Fin m → ℝ) := a y • (rotateSpins A z V y : Amb n)
  let b (k : ℕ) (y : G) := (D * m * u) ^ k *
    (|a y| * (1 + (T.graphDist y o : ℝ)) ^ (8 * k))
  have hsm (y : G) : ContDiff ℝ 8 (f y) := (hspin A V y).1.const_smul _
  have hbs (k : ℕ) : Summable (b k) := (hw (8 * k)).mul_left _
  have hbound (k : ℕ) (y : G) (z : Fin m → ℝ) (hk : (k : ℕ∞) ≤ 8) :
      ‖iteratedFDeriv ℝ k (f y) z‖ ≤ b k y := by
    have hk' : k ≤ 8 := by exact_mod_cast hk
    rw [show f y = a y • (fun z => (rotateSpins A z V y : Amb n)) from rfl,
      iteratedFDeriv_const_smul_apply ((hspin A V y).1.contDiffAt.of_le (by exact_mod_cast hk')),
      norm_smul, Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left
      ((hspin A V y).2 _ (by positivity) (fun j v => hA j y v) z k hk')
      (abs_nonneg _)).trans_eq ?_
    unfold b
    rw [pow_mul, show D * (m : ℝ) * (u * (1 + (T.graphDist y o : ℝ)) ^ 8) =
      D * m * u * (1 + (T.graphDist y o : ℝ)) ^ 8 by ring, mul_pow]
    ring
  refine ⟨contDiff_tsum hsm (fun k _ => hbs k) hbound, fun j hj => ?_⟩
  have hj' : (j : ℕ∞) ≤ 8 := by exact_mod_cast hj
  change ‖iteratedFDeriv ℝ j (fun z => ∑' y, f y z) 0‖ ≤ _
  rw [iteratedFDeriv_tsum_apply hsm (fun k _ => hbs k) hbound hj']
  have hsum := (hbs j).of_nonneg_of_le (fun _ => norm_nonneg _) (fun y => hbound j y 0 hj')
  have hh := (shifted_moment T a x o (8 * j) (hs _) (hb _ (by omega))).2
  calc
    _ ≤ ∑' y, ‖iteratedFDeriv ℝ j (f y) 0‖ := norm_tsum_le_tsum_norm hsum
    _ ≤ ∑' y, b j y := hsum.tsum_le_tsum (fun y => hbound j y 0 hj') (hbs j)
    _ ≤ (D * m * u) ^ j * (B * (1 + (T.graphDist x o : ℝ)) ^ (8 * j)) := by
      simp only [b, tsum_mul_left]
      exact mul_le_mul_of_nonneg_left hh (by positivity)
    _ = (D * m) ^ j * B * (u * (1 + (T.graphDist x o : ℝ)) ^ 8) ^ j := by
      simp only [pow_mul, mul_pow]
      ring
    _ ≤ _ := by
      have hm' : (m : ℝ) ≤ 8 := by exact_mod_cast hm
      have hh : D * (m : ℝ) ≤ 8 * D := by
        nlinarith [mul_le_mul_of_nonneg_left hm' (zero_le_one.trans hD)]
      have hp := (pow_le_pow_left₀ (by positivity : 0 ≤ D * (m : ℝ)) hh j).trans
        (pow_le_pow_right₀ (by linarith) hj)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp hB) (by positivity)

section Region

variable {𝕜 G G' : Type} [RCLike 𝕜] [AddCommGroup G] [AddCommGroup G'] {n : ℕ}
  (X : StepOn 𝕜 n G G') (x : G) (Q : Finset G)

open Classical in
theorem placeOf_eq (hx : x ∈ Q) : X.placeOf x Q = blocksOf X.g X.T X.T' Q := by
  unfold StepOn.placeOf
  exact Finset.insert_eq_of_mem (Finset.mem_image_of_mem _ hx)

/-- All parent blocks that are tested for attachment have their whole prediction window
inside the moved region. -/
theorem window_in_region (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hM : (X.g.side : ℝ) ≤ X.M) {Y : G'}
    (hY : Y ∈ wide X.g X.T' X.M 10 (X.placeOf x Q)) :
    wide X.g X.T' X.M 1 {Y} ⊆ X.regionOf x Q := by
  classical
  obtain ⟨Z, hZ, hd⟩ := (Tools.wide_mem_iff hg hc _ _ _ _).mp hY
  intro U hU
  obtain ⟨Y', hY', ht⟩ := (Tools.wide_mem_iff hg hc _ _ _ _).mp hU
  rw [Finset.mem_singleton.mp hY'] at ht
  apply (Tools.wide_mem_iff hg hc _ _ _ _).mpr
  refine ⟨Z, hZ, ?_⟩
  have h := Tools.placeDist_triangle X.T (X.g.blockPlace (X.T'.lift Z))
    (X.g.blockPlace (X.T'.lift Y)) (X.g.blockPlace (X.T'.lift U))
  linarith

/-- Cardinality and diameter of the widened moved region, in units of the old load. -/
theorem region_diameter : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {𝕜 G G' : Type} [RCLike 𝕜] [AddCommGroup G] [AddCommGroup G'] {n : ℕ}
      (X : StepOn 𝕜 n G G') (x : G) (Q : Finset G),
      X.g.IsLawful → X.T.IsCoarse X.g X.T' → 1 ≤ X.M → x ∈ Q →
      ∀ Y ∈ X.regionOf x Q,
        (X.T'.graphDist Y (X.T.blockOf X.g X.T' x) : ℝ) ≤
          C * X.M * (1 + (X.T.load X.M Q : ℝ)) := by
  classical
  obtain ⟨C, hC, hload⟩ := LoadSize.proof
  refine ⟨50 + 4 * C, by linarith, ?_⟩
  intro 𝕜 G G' _ _ _ n X x Q hg hc hM hx Y hY
  obtain ⟨Z, hZ, hdist⟩ := (Tools.wide_mem_iff hg hc _ _ _ _).mp hY
  rw [placeOf_eq X x Q hx] at hZ
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hZ
  rw [Tools.block_place_dist hg X.T X.T' hc] at hdist
  have hside : (1 : ℝ) ≤ X.g.side := by exact_mod_cast hg.side_pos
  have hdist' := mul_le_mul_of_nonneg_right
    (Tools.graphDist_le_two_dist X.T' (X.T.blockOf X.g X.T' y) Y)
    (Nat.cast_nonneg (α := ℝ) X.g.side)
  have hle : (X.T'.graphDist Y (X.T.blockOf X.g X.T' y) : ℝ) ≤ 40 * X.M + 6 := by
    rw [graphDist_symm]
    have hh := mul_le_mul_of_nonneg_left hside
      (Nat.cast_nonneg (α := ℝ) (X.T'.graphDist (X.T.blockOf X.g X.T' y) Y))
    have hdiv : (X.T'.graphDist (X.T.blockOf X.g X.T' y) Y : ℝ) ≤
        (40 * X.M + 6 * X.g.side) / X.g.side := by
      rw [le_div_iff₀ (by linarith)]
      nlinarith only [hdist', hdist]
    refine hdiv.trans ?_
    rw [add_div, mul_div_cancel_right₀ _ (show (X.g.side : ℝ) ≠ 0 by linarith)]
    have h := div_le_self (by positivity : 0 ≤ 40 * (X.M : ℝ)) hside
    linarith
  have hdiam := (hload G X.T X.M Q hM).2.2.2.2 y hy x hx
  have hd := block_dist_le hg hc y x
  have hdiv := div_le_self (Nat.cast_nonneg (α := ℝ) (X.T.graphDist y x)) hside
  have htri : (X.T'.graphDist Y (X.T.blockOf X.g X.T' x) : ℝ) ≤
      (X.T'.graphDist Y (X.T.blockOf X.g X.T' y) : ℝ) +
        X.T'.graphDist (X.T.blockOf X.g X.T' y) (X.T.blockOf X.g X.T' x) := by
    exact_mod_cast graphDist_triangle X.T' Y _ _
  have hM' : (1 : ℝ) ≤ X.M := by exact_mod_cast hM
  have hp : 0 ≤ C * (X.M : ℝ) * X.T.load X.M Q := by positivity
  nlinarith only [hle, hd, hdiv, hdiam, htri, hM', hp,
    mul_nonneg (show 0 ≤ (X.M : ℝ) by positivity)
      (show 0 ≤ (X.T.load X.M Q : ℝ) by positivity),
    mul_nonneg hC.le (show 0 ≤ (X.M : ℝ) by positivity)]

end Region

end SigmaModel.MovedLongAux
