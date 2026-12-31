module

public import SigmaModel.Statements.Lift.Chart
import SigmaModel.Proofs.Bg.Sphere.ZonalWeighted.Geometry

/-!
`LiftChartReadout`, the positive graph chart with clipping on its plateau (L3868, L3875–L3879).
-/

public section

open scoped RealInnerProductSpace

namespace SigmaModel

private theorem liftReadout_project {X Y : Type} [Fintype X] [Fintype Y] {n : ℕ}
    (D : LiftChart X Y n) (q : Config X n) (V : Config Y n) (x : X) :
    let e := V (D.parent x)
    (spinChartProject e (D.coordinates q V) x : Amb n) =
      (spinNoise D.strength)⁻¹ • Bg.spinProj (e : Amb n) (q x : Amb n) := by
  intro e
  change Bg.spinProj (e : Amb n)
    (WithLp.toLp 2 (fun i =>
      ((spinNoise D.strength)⁻¹ • Bg.spinProj (e : Amb n) (q x : Amb n) : Amb n) i)) = _
  rw [show WithLp.toLp 2 (fun i =>
    ((spinNoise D.strength)⁻¹ • Bg.spinProj (e : Amb n) (q x : Amb n) : Amb n) i) =
      (spinNoise D.strength)⁻¹ • Bg.spinProj (e : Amb n) (q x : Amb n) by rfl]
  rw [Bg.ZonalWeighted.proj_smul]
  have h := Bg.ZonalWeighted.height_proj e (q x : Amb n)
  change inner ℝ (e : Amb n) (Bg.spinProj (e : Amb n) (q x : Amb n)) = 0 at h
  conv_lhs => rw [Bg.spinProj, h, zero_smul, sub_zero]

private theorem liftReadout_clip {n : ℕ} {e : Sph n} {s : ℝ} (hs : 0 < s)
    (z : Bg.SpinTangent e) (hz : ‖z‖ ≤ s ^ 60) : spinChartClip (s ^ 3) z = z := by
  have hp : 0 < (s ^ 3) ^ 20 := pow_pos (pow_pos hs _) _
  have hd : ‖z‖ / (s ^ 3) ^ 20 ≤ 1 := by
    apply (div_le_iff₀ hp).2
    rw [one_mul, ← pow_mul]
    exact hz
  unfold spinChartClip Bg.descendingCutoff
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr hd) (by norm_num)), sub_zero, one_smul]

/-- Reading the scaled projected coordinates recovers every spin in the stated chart. -/
theorem LiftChartReadout.proof : LiftChartReadout.Stmt := by
  intro X Y _ _ n D hb q V h
  have he : 0 < Real.exp (1 : ℝ) := Real.exp_pos _
  have hs : 0 < Real.log D.strength := by
    have ht := Real.log_le_log he hb
    rw [Real.log_exp] at ht
    exact zero_lt_one.trans_le ht
  have hg : spinNoise D.strength ≠ 0 :=
    inv_ne_zero (Real.sqrt_pos.2 (he.trans_le hb)).ne'
  funext x
  let e := V (D.parent x)
  let z := spinChartProject e (D.coordinates q V) x
  have hz := liftReadout_project D q V x
  change (z : Amb n) = _ at hz
  have hz' : ‖z‖ ≤ Real.log D.strength ^ 60 := by
    change ‖(z : Amb n)‖ ≤ _
    rw [hz]
    exact (h x).2
  have hclip := liftReadout_clip hs z hz'
  have hscale : ((spinNoise D.strength • z : Bg.SpinTangent e) : Amb n) =
      Bg.spinProj (e : Amb n) (q x : Amb n) := by
    change spinNoise D.strength • (z : Amb n) = _
    rw [hz, smul_smul, mul_inv_cancel₀ hg, one_smul]
  have hr : Bg.spinGraphChart e (spinNoise D.strength • z) = (q x : Amb n) := by
    change Bg.ZonalWeighted.graph e
      ((spinNoise D.strength • z : Bg.SpinTangent e) : Amb n) = _
    rw [hscale]
    exact Bg.ZonalWeighted.graph_proj e (q x) (h x).1.le
  change spinChartPoint e (spinNoise D.strength) (Real.log D.strength ^ 3) z = q x
  simp only [spinChartPoint, hclip, hr, (q x).property, dite_true]

end SigmaModel
