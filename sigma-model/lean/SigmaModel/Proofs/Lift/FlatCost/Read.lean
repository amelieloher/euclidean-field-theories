module

public import SigmaModel.Proofs.Lift.FlatCost.Graph
public import SigmaModel.Proofs.Lift.FlatCost.Frame
import SigmaModel.Proofs.Bg.Sphere.ZonalWeighted.Geometry
import SigmaModel.Proofs.Bg.Sphere.Shortest.Rotation

/-!
# Positive common graph readout for LiftFlatCost and LiftFlatPoly (L3881, L3890–L3892)
-/

@[expose] public section

open scoped Matrix RealInnerProductSpace

namespace SigmaModel.LiftFlat

open Bg (spinProj shortestRotation)
open Bg.ZonalWeighted

noncomputable section

def tangentRead {n : ℕ} (t : ℝ) (u z : Amb n) : Amb n :=
  z + (graphHeight t z - t * inner ℝ u z / (1 + graphHeight t u)) • u

theorem contDiffAt_tangentRead {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {p : E} {k : WithTop ℕ∞}
    {t : E → ℝ} {u z : E → Amb n} (ht : ContDiffAt ℝ k t p)
    (hu : ContDiffAt ℝ k u p) (hz : ContDiffAt ℝ k z p)
    (hU : 0 < 1 - t p * ‖u p‖ ^ 2) (hZ : 0 < 1 - t p * ‖z p‖ ^ 2) :
    ContDiffAt ℝ k (fun x => tangentRead (t x) (u x) (z x)) p := by
  have hp : 0 < 1 + graphHeight (t p) (u p) := by unfold graphHeight; positivity
  exact hz.add (((contDiffAt_graphHeight ht hz hZ).sub ((ht.mul (hu.inner ℝ hz)).div
    (contDiffAt_const.add (contDiffAt_graphHeight ht hu hU)) hp.ne')).smul hu)

theorem proj_norm_le {n : ℕ} (e : Sph n) (z : Amb n) : ‖spinProj e z‖ ≤ ‖z‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq_proj]
  linarith [sq_nonneg (height e z)]

private theorem norm_graph_point {n : ℕ} (v : Sph n) (z : Bg.SpinTangent v) (h : ℝ)
    (hz : |h| * ‖z‖ ≤ 1) :
    ‖Bg.spinGraphChart v (h • z)‖ = 1 := by
  apply graph_norm v
  · exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (h • z).property
  · simpa [norm_smul, Real.norm_eq_abs] using hz

private theorem graph_point_eq {n : ℕ} (v : Sph n) (z : Bg.SpinTangent v) (h : ℝ) :
    Bg.spinGraphChart v (h • z) =
      graphHeight (h ^ 2) (z : Amb n) • (v : Amb n) + h • (z : Amb n) := by
  simp [Bg.spinGraphChart, graphHeight, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

theorem output_graph {X Y : Type} {n : ℕ} (D : LiftChart X Y n)
    (e : Sph n) (w : Y × Fin n → ℝ) (y : Y)
    (hh : |spinNoise D.strength| * ‖spinProj e (coordinatesAt w y)‖ ≤ 1) :
    (D.outputAt e w y : Amb n) =
      graphHeight (spinNoise D.strength ^ 2) (spinProj e (coordinatesAt w y)) • (e : Amb n) +
        spinNoise D.strength • spinProj e (coordinatesAt w y) := by
  let z := spinChartProject e w y
  have hn := norm_graph_point e z (spinNoise D.strength) hh
  have hm : Bg.spinGraphChart e (spinNoise D.strength • z) ∈ Metric.sphere (0 : Amb n) 1 := by
    simpa [Metric.mem_sphere, dist_zero_right] using hn
  rw [show (D.outputAt e w y : Amb n) = Bg.spinGraphChart e (spinNoise D.strength • z) by
    unfold LiftChart.outputAt
    dsimp only
    rw [dite_eq_left hm]]
  exact graph_point_eq e z _

private theorem clip_eq {n : ℕ} {e : Sph n} {s : ℝ} (hs : 0 < s)
    (z : Bg.SpinTangent e) (hz : ‖z‖ ≤ s ^ 60) : spinChartClip (s ^ 3) z = z := by
  have hd : ‖z‖ / (s ^ 3) ^ 20 ≤ 1 := by
    rw [div_le_iff₀ (pow_pos (pow_pos hs _) _), one_mul, ← pow_mul]
    exact hz
  unfold spinChartClip Bg.descendingCutoff
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr hd) (by norm_num)), sub_zero, one_smul]

private theorem read_base_graph {X Y : Type} {n : ℕ} (D : LiftChart X Y n)
    (V : Config Y n) (z : X × Fin n → ℝ) (x : X)
    (hs : 0 < Real.log D.strength)
    (hc : ‖spinChartProject (V (D.parent x)) z x‖ ≤ Real.log D.strength ^ 60)
    (hh : |spinNoise D.strength| * ‖spinChartProject (V (D.parent x)) z x‖ ≤ 1) :
    (D.read V z x : Amb n) =
      graphHeight (spinNoise D.strength ^ 2) (spinChartProject (V (D.parent x)) z x : Amb n) •
        (V (D.parent x) : Amb n) +
      spinNoise D.strength • (spinChartProject (V (D.parent x)) z x : Amb n) := by
  let v := V (D.parent x)
  let p := spinChartProject v z x
  have hn := norm_graph_point v p (spinNoise D.strength) hh
  have hm : Bg.spinGraphChart v (spinNoise D.strength • p) ∈ Metric.sphere (0 : Amb n) 1 := by
    simpa [Metric.mem_sphere, dist_zero_right] using hn
  change (spinChartPoint v _ _ p : Amb n) = _
  rw [show (spinChartPoint v (spinNoise D.strength) (Real.log D.strength ^ 3) p : Amb n) =
    Bg.spinGraphChart v (spinNoise D.strength • p) by
      unfold spinChartPoint
      dsimp only
      rw [clip_eq hs p hc, dite_eq_left hm]]
  exact graph_point_eq v p _

private theorem height_of_output {n : ℕ} (e : Sph n) (u : Amb n) (g : ℝ)
    (hu : height e u = 0) :
    height e (graphHeight (g ^ 2) u • (e : Amb n) + g • u) = graphHeight (g ^ 2) u := by
  rw [height_add, height_smul, height_smul, height_self, hu, mul_zero, add_zero, mul_one]

theorem common_graph {X Y : Type} [Fintype X] {n : ℕ} (D : LiftChart X Y n)
    (e : Sph n) (w : Y × Fin n → ℝ) (z : X × Fin n → ℝ) (x : X)
    (hs : 0 < Real.log D.strength)
    (hc : ‖spinProj e (coordinatesAt z x)‖ ≤ Real.log D.strength ^ 60)
    (hu : |spinNoise D.strength| * ‖spinProj e (coordinatesAt w (D.parent x))‖ ≤ 1 / 4)
    (hz : |spinNoise D.strength| * ‖spinProj e (coordinatesAt z x)‖ ≤ 1 / 4) :
    let u := spinProj e (coordinatesAt w (D.parent x))
    let z₀ := spinProj e (coordinatesAt z x)
    let g := spinNoise D.strength
    let ξ := tangentRead (g ^ 2) u z₀
    let V := D.outputAt e w
    let q := D.read V (D.commonFrame e V *ᵥ z) x
    0 < inner ℝ (e : Amb n) (q : Amb n) ∧ Bg.spinProj e q = g • ξ := by
  intro u z₀ g ξ V q
  let v := V (D.parent x)
  let R := shortestRotation (e : Amb n) v
  have huv : height e u = 0 := height_proj e _
  have hzv : height e z₀ = 0 := height_proj e _
  have hv : (v : Amb n) = graphHeight (g ^ 2) u • (e : Amb n) + g • u :=
    output_graph D e w _ (hu.trans (by norm_num))
  have hHeight : height e v = graphHeight (g ^ 2) u := by
    conv_lhs => rw [hv]
    exact height_of_output e u g huv
  have hnv : -1 < height e v := by
    rw [hHeight]
    exact (by norm_num : (-1 : ℝ) < 0).trans_le (Real.sqrt_nonneg _)
  have hNR : ∀ p, ‖R p‖ = ‖p‖ := (Bg.ShortestRotation.proof n e v hnv).1
  have hp : (spinChartProject v (D.commonFrame e V *ᵥ z) x : Amb n) = R z₀ := by
    change spinProj v (coordinatesAt (D.commonFrame e V *ᵥ z) x) = R z₀
    rw [coordinatesAt_frame, rotation_proj e v hnv]
  have hq : (q : Amb n) = graphHeight (g ^ 2) z₀ • (v : Amb n) + g • R z₀ := by
    have hN : ‖spinChartProject v (D.commonFrame e V *ᵥ z) x‖ = ‖z₀‖ := by
      change ‖(spinChartProject v (D.commonFrame e V *ᵥ z) x : Amb n)‖ = _
      rw [hp, hNR]
    have hb := read_base_graph D V (D.commonFrame e V *ᵥ z) x hs (hN.trans_le hc)
      (by rw [hN]; exact hz.trans (by norm_num))
    rw [hp] at hb
    change (q : Amb n) = _ at hb
    simpa only [graphHeight, hNR] using hb
  have hI : inner ℝ (v : Amb n) z₀ = g * inner ℝ u z₀ := by
    rw [hv, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    rw [show inner ℝ (e : Amb n) z₀ = 0 from hzv, mul_zero, zero_add]
  have hR : R z₀ = z₀ - (g * inner ℝ u z₀ / (1 + graphHeight (g ^ 2) u)) •
      ((e : Amb n) + v) := by
    rw [rotation_on_tangent e v z₀ hzv, hI]
    change _ - (_ / (1 + height e v)) • _ = _
    rw [hHeight]
  have hHeightR : height e (R z₀) = -g * inner ℝ u z₀ := by
    rw [hR, show height e (z₀ - _) = height e z₀ - height e _ from
      map_sub (innerSL ℝ (e : Amb n)) _ _, hzv, zero_sub, height_smul, height_add, height_self,
      hHeight, div_mul_cancel₀ _ (by unfold graphHeight; positivity)]
    ring
  have hProjV : spinProj e (v : Amb n) = g • u := by
    change (v : Amb n) - height e v • (e : Amb n) = _
    rw [hHeight]
    conv_lhs => rw [hv]
    abel
  have hProjR : spinProj e (R z₀) = z₀ -
      (g ^ 2 * inner ℝ u z₀ / (1 + graphHeight (g ^ 2) u)) • u := by
    let P := ContinuousLinearMap.id ℝ (Amb n) - (innerSL ℝ (e : Amb n)).smulRight (e : Amb n)
    have he : P e = 0 := by change spinProj (e : Amb n) (e : Amb n) = _; simp [spinProj]
    have hZ : P z₀ = z₀ := by
      change spinProj e z₀ = _
      simp [spinProj, show inner ℝ (e : Amb n) z₀ = 0 from hzv]
    change P (R z₀) = _
    rw [hR, map_sub, map_smul, map_add, he, zero_add, hZ, show P v = _ from hProjV, smul_smul]
    congr 2
    ring
  constructor
  · change 0 < height e (q : Amb n)
    rw [hq, height_add, height_smul, height_smul, hHeight, hHeightR]
    have hb (x : Amb n) (hx : |g| * ‖x‖ ≤ 1 / 4) : 3 / 4 ≤ graphHeight (g ^ 2) x := by
      have h := pow_le_pow_left₀ (mul_nonneg (abs_nonneg g) (norm_nonneg x)) hx 2
      rw [mul_pow, sq_abs] at h
      have hsq := Real.sq_sqrt (show 0 ≤ 1 - g ^ 2 * ‖x‖ ^ 2 by linarith)
      change graphHeight (g ^ 2) x ^ 2 = _ at hsq
      apply (sq_le_sq₀ (by norm_num) (Real.sqrt_nonneg _)).mp
      change (3 / 4 : ℝ) ^ 2 ≤ graphHeight (g ^ 2) x ^ 2
      rw [hsq]
      linarith
    have hi := le_trans (le_abs_self (inner ℝ u z₀)) (abs_real_inner_le_norm u z₀)
    have hsmall := mul_le_mul hu hz (mul_nonneg (abs_nonneg _) (norm_nonneg _)) (by norm_num)
    have hsmall' : g ^ 2 * (‖u‖ * ‖z₀‖) ≤ 1 / 16 := by
      rw [← sq_abs g]; nlinarith only [hsmall]
    nlinarith [mul_le_mul_of_nonneg_left hi (sq_nonneg g), hb u hu, hb z₀ hz,
      mul_le_mul (hb u hu) (hb z₀ hz) (by norm_num) (by unfold graphHeight; positivity)]
  · let P := ContinuousLinearMap.id ℝ (Amb n) - (innerSL ℝ (e : Amb n)).smulRight (e : Amb n)
    change P (q : Amb n) = _
    rw [hq, map_add, map_smul, map_smul, show P v = _ from hProjV,
      show P (R z₀) = _ from hProjR]
    simp only [ξ, tangentRead, smul_add, smul_sub, smul_smul, sub_smul]
    module

end

end SigmaModel.LiftFlat
