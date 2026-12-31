module

public import SigmaModel.Statements.Lift.Expansion
public import SigmaModel.Proofs.Lift.FlatScore.ParentGeometry
import SigmaModel.Proofs.Bg.Sphere.Shortest.Rotation

/-!
# Small-noise model for the parent readout

The coordinates in L3866–L3892 are divided by the common clipping radius.
This expresses the spins as a constant pole plus a small multiple of smooth,
uniformly bounded fields.
-/

@[expose] public section

open scoped Matrix RealInnerProductSpace

namespace SigmaModel.LiftFlatScore

open Bg

noncomputable section

variable {n L : ℕ} [NeZero L] (D : LiftStepData n L)

abbrev Fine := (liftAux L D.strength).Grp 0
abbrev Coarse := (liftAux L D.strength).Grp 1

def radius : ℝ := Real.log D.strength ^ 60

def scale : ℝ := spinNoise D.strength * radius D

def parentRaw (e : Sph n) (j : Coarse D) : D.CommonCoords →L[ℝ] Amb n :=
  (radius D)⁻¹ • ((projection e).comp
    ((siteVector j).comp (ContinuousLinearMap.fst ℝ _ _)))

def inputRaw (e : Sph n) (x : Fine D) : D.CommonCoords →L[ℝ] Amb n :=
  (radius D)⁻¹ • ((projection e).comp
    ((siteVector x).comp (ContinuousLinearMap.snd ℝ _ _)))

def inputClip (e : Sph n) (x : Fine D) (p : D.CommonCoords) : Amb n :=
  unitClip (inputRaw D e x p)

def modelParent (e : Sph n) (j : Coarse D) (p : D.CommonCoords) : Amb n :=
  graphPoint e (scale D) (parentRaw D e j p)

def parentOffset (e : Sph n) (j : Coarse D) (p : D.CommonCoords) : Amb n :=
  parentRaw D e j p + (scale D * heightCorrection (scale D) (parentRaw D e j p)) • (e : Amb n)

def modelTangent (e : Sph n) (x : Fine D) (p : D.CommonCoords) : Amb n :=
  shortestRotation (e : Amb n) (modelParent D e (D.chart.parent x) p) (inputClip D e x p)

def modelHeight (e : Sph n) (x : Fine D) (p : D.CommonCoords) : ℝ :=
  heightCorrection (scale D) (inputClip D e x p)

def inputOffset (e : Sph n) (x : Fine D) (p : D.CommonCoords) : Amb n :=
  parentOffset D e (D.chart.parent x) p + modelTangent D e x p +
    (scale D * modelHeight D e x p) • modelParent D e (D.chart.parent x) p

theorem modelParent_form {e : Sph n} {j : Coarse D} {p : D.CommonCoords}
    (hs : |scale D| * ‖parentRaw D e j p‖ ≤ 1) :
    modelParent D e j p = (e : Amb n) + scale D • parentOffset D e j p := by
  have h : (scale D) ^ 2 * ‖parentRaw D e j p‖ ^ 2 ≤ 1 := by
    simpa only [mul_pow, sq_abs, one_pow] using
      pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (norm_nonneg _)) hs 2
  unfold modelParent graphPoint parentOffset
  rw [height_eq _ _ (sub_nonneg.mpr h)]
  module

theorem parent_inner (e : Sph n) (j : Coarse D) (p : D.CommonCoords) :
    inner ℝ (e : Amb n) (parentRaw D e j p) = 0 := by
  change inner ℝ (e : Amb n) ((radius D)⁻¹ • projection e (siteVector j p.1)) = 0
  rw [real_inner_smul_right, inner_projection, mul_zero]

theorem modelParent_eq {e : Sph n} {j : Coarse D} {p : D.CommonCoords}
    (hrs : 0 < Real.log D.strength) (hs : |scale D| * ‖parentRaw D e j p‖ ≤ 1) :
    (D.chart.outputAt e p.1 j : Amb n) = modelParent D e j p :=
  outputAt_eq D.chart e (pow_pos hrs 60).ne' p.1 j hs

theorem modelParent_positive {e : Sph n} {j : Coarse D} {p : D.CommonCoords}
    (hs : |scale D| * ‖parentRaw D e j p‖ < 1) :
    0 < inner ℝ (e : Amb n) (modelParent D e j p) := by
  unfold modelParent
  rw [graphPoint_inner e _ (parent_inner D e j p)]
  have h := pow_lt_pow_left₀ hs (mul_nonneg (abs_nonneg _) (norm_nonneg _)) (by decide : 2 ≠ 0)
  rw [mul_pow, sq_abs, one_pow] at h
  exact Real.sqrt_pos.2 (sub_pos.mpr h)

theorem modelTangent_eq {e : Sph n} {x : Fine D} {p : D.CommonCoords}
    (hrs : 0 < Real.log D.strength) (hs : |scale D| * ‖parentRaw D e (D.chart.parent x) p‖ < 1) :
    D.chart.clip (D.chart.outputAt e p.1)
      (D.chart.commonFrame e (D.chart.outputAt e p.1) *ᵥ p.2) x =
      radius D • modelTangent D e x p := by
  let V := D.chart.outputAt e p.1
  have hp : (V (D.chart.parent x) : Amb n) = modelParent D e (D.chart.parent x) p :=
    modelParent_eq D hrs hs.le
  have hinner : -1 < inner ℝ (e : Amb n) (V (D.chart.parent x) : Amb n) := by
    rw [hp]
    exact lt_trans (by norm_num) (modelParent_positive D hs)
  rw [clip_eq_rotated _ _ _ _ _ hrs hinner]
  change radius D • shortestRotation e (V (D.chart.parent x))
    (inputClip D e x p) = _
  rw [hp, modelTangent]

theorem modelTangent_norm {e : Sph n} {x : Fine D} {p : D.CommonCoords}
    (hrs : 0 < Real.log D.strength) (hs : |scale D| * ‖parentRaw D e (D.chart.parent x) p‖ < 1) :
    ‖modelTangent D e x p‖ = ‖inputClip D e x p‖ := by
  let V := D.chart.outputAt e p.1
  have hp : (V (D.chart.parent x) : Amb n) = modelParent D e (D.chart.parent x) p :=
    modelParent_eq D hrs hs.le
  have hinner : -1 < inner ℝ (e : Amb n) (V (D.chart.parent x) : Amb n) := by
    rw [hp]
    exact lt_trans (by norm_num) (modelParent_positive D hs)
  unfold modelTangent
  rw [← hp]
  exact (ShortestRotation.proof n e (V (D.chart.parent x)) hinner).1 _

theorem commonRead_model {e : Sph n} {x : Fine D} {p : D.CommonCoords}
    (hrs : 0 < Real.log D.strength)
    (hs : |scale D| * ‖parentRaw D e (D.chart.parent x) p‖ < 1)
    (ht : |scale D| * ‖inputClip D e x p‖ ≤ 1) :
    ((D.commonRead e p).1 x : Amb n) =
      modelParent D e (D.chart.parent x) p + scale D • modelTangent D e x p +
        ((scale D) ^ 2 * modelHeight D e x p) • modelParent D e (D.chart.parent x) p := by
  let V := D.chart.outputAt e p.1
  let z := D.chart.commonFrame e V *ᵥ p.2
  have hclip : D.chart.clip V z x = radius D • modelTangent D e x p :=
    modelTangent_eq D hrs hs
  have hR : 0 < radius D := pow_pos hrs _
  have h : |spinNoise D.strength| * ‖D.chart.clip V z x‖ ≤ 1 := by
    rw [hclip, norm_smul, Real.norm_eq_abs, ← mul_assoc, ← abs_mul, ← scale,
      modelTangent_norm D hrs hs]
    exact ht
  change (D.chart.read V z x : Amb n) = _
  rw [read_eq_graphPoint _ _ _ _ h, hclip]
  have hh : (scale D) ^ 2 * ‖inputClip D e x p‖ ^ 2 ≤ 1 := by
    simpa [mul_pow, sq_abs] using
      pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (norm_nonneg _)) ht 2
  have hv : (V (D.chart.parent x) : Amb n) = modelParent D e (D.chart.parent x) p :=
    modelParent_eq D hrs hs.le
  have hheight : height (spinNoise D.strength) (radius D • modelTangent D e x p) =
      height (scale D) (inputClip D e x p) := by
    simp [height, scale, norm_smul, Real.norm_eq_abs, modelTangent_norm D hrs hs, mul_pow, sq_abs]
    congr 1
    ring
  rw [graphPoint, show D.chart.strength = D.strength from rfl, hheight, hv,
    height_eq _ _ (sub_nonneg.mpr hh), modelHeight]
  unfold scale
  module

end

end SigmaModel.LiftFlatScore
