module

public import SigmaModel.Proofs.Lift.FlatKinetic.CommonChart
public import SigmaModel.Proofs.Lift.FlatScore.ParentGeometry
public import SigmaModel.Proofs.Lift.FlatCost.Read
import SigmaModel.Proofs.Bg.Sphere.ZonalWeighted.Geometry
import SigmaModel.Proofs.Bg.Sphere.Shortest.Rotation

/-!
The common chart of L3868, L3881 and L3890–L3892 has equivalent fixed-frame and
parent-frame expressions. Use these identities to move between
`LiftFlatProof.commonPoint`, `LiftFlatScore.graphPoint` and `LiftFlat.common_graph`;
the readout itself is already given by `LiftFlatProof.read_eq_commonPoint`.
-/

public section

open scoped Matrix RealInnerProductSpace

namespace SigmaModel.Tools

open Bg

noncomputable section

variable {n : ℕ}

/-- The projected ambient graph agrees with the scaled tangent graph. -/
theorem commonGraph_eq_graphPoint (e : Sph n) (g : ℝ) (u : Amb n) :
    LiftFlatProof.graphPoint e (g • u) =
      LiftFlatScore.graphPoint e g (spinProj e u) := by
  rw [LiftFlatProof.graphPoint, Bg.ZonalWeighted.proj_smul,
    LiftFlatScore.graphPoint, LiftFlatScore.height, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs]

/-- The common readout is the shortest rotation of a fixed-pole scaled graph. -/
theorem commonPoint_eq_graphPoint (e : Sph n) (g : ℝ) (u v : Amb n) :
    LiftFlatProof.commonPoint (e, g • u, g • v) =
      shortestRotation e (LiftFlatScore.graphPoint e g (spinProj e u))
        (LiftFlatScore.graphPoint e g (spinProj e v)) := by
  rw [LiftFlatProof.commonPoint, commonGraph_eq_graphPoint, commonGraph_eq_graphPoint]

/-- On the graph domain an output is the same common chart with zero input coordinate. -/
theorem outputAt_eq_commonPoint {X Y : Type} (D : LiftChart X Y n)
    (e : Sph n) (w : LiftChart.Coord Y n → ℝ) (y : Y)
    (h : |spinNoise D.strength| * ‖spinProj e (LiftFlat.coordinatesAt w y)‖ ≤ 1) :
    (D.outputAt e w y : Amb n) =
      LiftFlatProof.commonPoint (e, spinNoise D.strength • LiftFlat.coordinatesAt w y, 0) := by
  let g := spinNoise D.strength
  let u := LiftFlat.coordinatesAt w y
  let V := D.outputAt e w y
  have hV : (V : Amb n) = LiftFlatScore.graphPoint e g (spinProj e u) :=
    LiftFlat.output_graph D e w y h
  have hheight : 0 ≤ inner ℝ (e : Amb n) (V : Amb n) := by
    rw [hV, LiftFlatScore.graphPoint_inner e g (Bg.ZonalWeighted.height_proj e u)]
    exact Real.sqrt_nonneg _
  change (V : Amb n) = LiftFlatProof.commonPoint (e, g • u, 0)
  rw [LiftFlatProof.commonPoint, commonGraph_eq_graphPoint, ← hV]
  have hzero : LiftFlatProof.graphPoint (e : Amb n) 0 = (e : Amb n) := by
    simp [LiftFlatProof.graphPoint, spinProj]
  rw [hzero]
  exact ((Bg.ShortestRotation.proof n e V (by linarith : -1 <
    inner ℝ (e : Amb n) (V : Amb n))).2.1).symm

/-- The readout in a single graph at the common pole, via the tangent sum in L3890. -/
theorem read_eq_flatGraph {X Y : Type} [Fintype X] (D : LiftChart X Y n)
    (e : Sph n) (w : LiftChart.Coord Y n → ℝ) (z : LiftChart.Coord X n → ℝ) (x : X)
    (hs : 0 < Real.log D.strength)
    (hc : ‖spinProj e (LiftFlat.coordinatesAt z x)‖ ≤ Real.log D.strength ^ 60)
    (hu : |spinNoise D.strength| *
      ‖spinProj e (LiftFlat.coordinatesAt w (D.parent x))‖ ≤ 1 / 4)
    (hv : |spinNoise D.strength| * ‖spinProj e (LiftFlat.coordinatesAt z x)‖ ≤ 1 / 4) :
    let g := spinNoise D.strength
    let u := spinProj e (LiftFlat.coordinatesAt w (D.parent x))
    let v := spinProj e (LiftFlat.coordinatesAt z x)
    let V := D.outputAt e w
    (D.read V (D.commonFrame e V *ᵥ z) x : Amb n) =
      LiftFlatScore.graphPoint e g (LiftFlat.tangentRead (g ^ 2) u v) := by
  dsimp only
  obtain ⟨hh, hp⟩ := LiftFlat.common_graph D e w z x hs hc hu hv
  exact LiftFlat.graph_repr _ _ hh.le hp

/-- The common point splits into its height at the pole and the exact tangent read. -/
theorem commonPoint_height_tangentRead (e : Sph n) (g : ℝ) (u v : Amb n)
    (hu : |g| * ‖spinProj e u‖ ≤ 1) :
    let u₀ := spinProj e u
    let v₀ := spinProj e v
    let a := LiftFlatScore.height g u₀
    let b := LiftFlatScore.height g v₀
    LiftFlatProof.commonPoint (e, g • u, g • v) =
      (a * b - g ^ 2 * inner ℝ u₀ v₀) • (e : Amb n) +
        g • LiftFlat.tangentRead (g ^ 2) u₀ v₀ := by
  intro u₀ v₀ a b
  let V : Sph n := ⟨LiftFlatScore.graphPoint e g u₀,
    LiftFlatScore.graphPoint_mem e (Bg.ZonalWeighted.height_proj e u) hu⟩
  let R := shortestRotation (e : Amb n) (V : Amb n)
  have hV : (V : Amb n) = a • (e : Amb n) + g • u₀ := rfl
  have hHeight : inner ℝ (e : Amb n) (V : Amb n) = a :=
    LiftFlatScore.graphPoint_inner e g (Bg.ZonalWeighted.height_proj e u)
  have hanti : -1 < inner ℝ (e : Amb n) (V : Amb n) := by
    rw [hHeight]
    exact (by norm_num : (-1 : ℝ) < 0).trans_le (Real.sqrt_nonneg _)
  have hRe : R (e : Amb n) = (V : Amb n) := (Bg.ShortestRotation.proof n e V hanti).2.1
  have hI : inner ℝ (V : Amb n) v₀ = g * inner ℝ u₀ v₀ := by
    rw [hV, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      show inner ℝ (e : Amb n) v₀ = 0 from Bg.ZonalWeighted.height_proj e v, mul_zero, zero_add]
  have hR : R v₀ = v₀ - (g * inner ℝ u₀ v₀ / (1 + a)) • ((e : Amb n) + V) := by
    rw [show R = shortestRotation e V from rfl,
      LiftFlat.rotation_on_tangent e V v₀ (Bg.ZonalWeighted.height_proj e v), hI, hHeight]
  rw [commonPoint_eq_graphPoint]
  change R (LiftFlatScore.graphPoint e g v₀) = _
  rw [LiftFlatScore.graphPoint, show LiftFlatScore.height g v₀ = b from rfl,
    map_add, map_smul, map_smul, hRe, hR, hV]
  unfold LiftFlat.tangentRead
  change _ = (a * b - g ^ 2 * inner ℝ u₀ v₀) • (e : Amb n) +
    g • (v₀ + (b - g ^ 2 * inner ℝ u₀ v₀ / (1 + a)) • u₀)
  have ha : 1 + a ≠ 0 := by
    have : 0 ≤ a := Real.sqrt_nonneg _
    linarith
  match_scalars <;> field_simp <;> ring

/-- On the small common chart the readout is a single positive graph at the pole. -/
theorem commonPoint_eq_flatGraph (e : Sph n) (g : ℝ) (u v : Amb n)
    (hu : |g| * ‖spinProj e u‖ ≤ 1 / 4)
    (hv : |g| * ‖spinProj e v‖ ≤ 1 / 4) :
    LiftFlatProof.commonPoint (e, g • u, g • v) =
      LiftFlatScore.graphPoint e g
        (LiftFlat.tangentRead (g ^ 2) (spinProj e u) (spinProj e v)) := by
  let u₀ := spinProj e u
  let v₀ := spinProj e v
  let a := LiftFlatScore.height g u₀
  let b := LiftFlatScore.height g v₀
  let ξ := LiftFlat.tangentRead (g ^ 2) u₀ v₀
  let q := LiftFlatProof.commonPoint (e, g • u, g • v)
  have hU : inner ℝ (e : Amb n) u₀ = 0 := Bg.ZonalWeighted.height_proj e u
  have hV : inner ℝ (e : Amb n) v₀ = 0 := Bg.ZonalWeighted.height_proj e v
  have hξ : inner ℝ (e : Amb n) ξ = 0 := by
    simp [ξ, LiftFlat.tangentRead, inner_add_right, real_inner_smul_right, hU, hV]
  have hform : q = (a * b - g ^ 2 * inner ℝ u₀ v₀) • (e : Amb n) + g • ξ :=
    commonPoint_height_tangentRead e g u v (hu.trans (by norm_num))
  have hqh : inner ℝ (e : Amb n) q = a * b - g ^ 2 * inner ℝ u₀ v₀ := by
    rw [hform]
    simp [inner_add_right, real_inner_smul_right, hξ]
  have hpq : spinProj e q = g • ξ := by
    rw [spinProj, hqh]
    conv_lhs => rw [hform]
    abel
  have hquarter (z : Amb n) (hz : |g| * ‖z‖ ≤ 1 / 4) :
      3 / 4 ≤ LiftFlatScore.height g z := by
    have h := pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (norm_nonneg _)) hz 2
    rw [mul_pow, sq_abs] at h
    have hs := Real.sq_sqrt (show 0 ≤ 1 - g ^ 2 * ‖z‖ ^ 2 by linarith)
    exact (sq_le_sq₀ (by norm_num) (Real.sqrt_nonneg _)).mp (by
      rw [hs]
      linarith)
  have hab : (3 / 4 : ℝ) * (3 / 4) ≤ a * b :=
    mul_le_mul (hquarter u₀ hu) (hquarter v₀ hv) (by norm_num) (Real.sqrt_nonneg _)
  have hsmall : g ^ 2 * (‖u₀‖ * ‖v₀‖) ≤ 1 / 16 := by
    have h := mul_le_mul hu hv (mul_nonneg (abs_nonneg _) (norm_nonneg _)) (by norm_num)
    rw [← sq_abs g]
    nlinarith only [h]
  have hinner : 0 < inner ℝ (e : Amb n) q := by
    rw [hqh]
    have hi := (le_abs_self (inner ℝ u₀ v₀)).trans (abs_real_inner_le_norm u₀ v₀)
    linarith [mul_le_mul_of_nonneg_left hi (sq_nonneg g)]
  let U : Sph n := ⟨LiftFlatScore.graphPoint e g u₀,
    LiftFlatScore.graphPoint_mem e hU (hu.trans (by norm_num))⟩
  let V : Sph n := ⟨LiftFlatScore.graphPoint e g v₀,
    LiftFlatScore.graphPoint_mem e hV (hv.trans (by norm_num))⟩
  have hanti : -1 < inner ℝ (e : Amb n) (U : Amb n) := by
    rw [show (U : Amb n) = LiftFlatScore.graphPoint e g u₀ from rfl,
      LiftFlatScore.graphPoint_inner e g hU]
    exact (by norm_num : (-1 : ℝ) < 0).trans_le (Real.sqrt_nonneg _)
  have hq : q ∈ Metric.sphere (0 : Amb n) 1 := by
    rw [show q = shortestRotation e (U : Amb n) (V : Amb n) from
      commonPoint_eq_graphPoint e g u v, mem_sphere_zero_iff_norm]
    rw [(Bg.ShortestRotation.proof n e U hanti).1]
    simp
  exact LiftFlat.graph_repr e ⟨q, hq⟩ hinner.le hpq

end
end SigmaModel.Tools
