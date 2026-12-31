module

public import SigmaModel.Proofs.Spin.Contraction.ChartRotation
public import SigmaModel.Proofs.Spin.Contraction.TransitionRotation
public import SigmaModel.Proofs.Spin.Contraction.ChartAction
public import SigmaModel.Proofs.Bg.Sphere.Harmonics.Algebra
import Mathlib.Analysis.Convex.Integral

/-!
# Prediction equivariance for SpinCentredContraction

L3450 and L3422. Rotation commutes with the auxiliary conditional law and
the integral of a symmetric traceless tensor.
-/

public section

namespace SigmaModel.SpinContraction

open MeasureTheory Bg

private theorem coords_rotate {L r n : ℕ} [NeZero L] (D : SpinAuxiliary L r n)
    (R : Amb n ≃ₗᵢ[ℝ] Amb n) (V : Config ((spinAux L r).Grp 1) n) (y : (spinAux L r).Grp 1) :
    D.coords (rotConfig R V) y = R (D.coords V y) := by
  simp only [SpinAuxiliary.coords, SpinAuxiliary.pole, rotConfig, rotSpin, Subtype.coe_mk,
    Bg.spinProj, R.inner_map_map, map_smul, map_sub]

private theorem rotate_row {X Y : Type} [Fintype Y] {n : ℕ}
    (R : Amb n ≃ₗᵢ[ℝ] Amb n) (k : X → Y → ℝ) (v : Y → Amb n) :
    rotateSample R (fun p : X × Fin n => ∑ y, k p.1 y * v y p.2) =
      fun p => ∑ y, k p.1 y * R (v y) p.2 := by
  funext p
  unfold rotateSample asVector
  have h : (WithLp.toLp 2 (fun j => ∑ y, k p.1 y * v y j) : Amb n) =
      ∑ y, k p.1 y • v y := by
    ext j
    simp
  rw [h, map_sum]
  simp [map_smul]

/-- The auxiliary mean rotates in the Gaussian coordinate representation. -/
theorem mean_rotate {L r n : ℕ} [NeZero L] (D : SpinAuxiliary L r n)
    (R : Amb n ≃ₗᵢ[ℝ] Amb n) (V : Config ((spinAux L r).Grp 1) n) :
    D.mean (rotConfig R V) = rotateSample R (D.mean V) := by
  unfold SpinAuxiliary.mean
  rw [rotate_row]
  funext p
  exact Finset.sum_congr rfl fun y _ => congrArg (fun a : Amb n => D.ops.pred p.1 y * a p.2)
    (coords_rotate D R V y)

/-- Rotation leaves the actual auxiliary tilt unchanged. -/
theorem potential_rotate {L r n : ℕ} [NeZero L] (D : SpinAuxiliary L r n) (g : StepGrid)
    (R : Amb n ≃ₗᵢ[ℝ] Amb n) (V : Config ((spinAux L r).Grp 1) n)
    (z : (spinAux L r).Grp 0 × Fin n → ℝ)
    (ha : ∀ q, D.action (rotConfig R q) = D.action q)
    (hσ : 0 < D.σ) (hg : |spinNoise D.b| * (2 * D.σ ^ 20) < 1) :
    D.potential g (rotConfig R V) (rotateSample R z) = D.potential g V z := by
  let e := V 0
  let X := spinAux L r
  let clip (z : X.Grp 0 × Fin n → ℝ) := ambientClipped D.σ ((e : Amb n), z)
  let ζ := fun p : X.Grp 0 × Fin n => clip z p.1 p.2
  let Qw := fun p : X.Grp 0 × Fin n => ∑ y, D.ops.avg y p.1 * D.coords V y p.2
  have hclip (x : X.Grp 0) :
      ambientClipped D.σ (R e, rotateSample R z) x = R (clip z x) :=
    clipped_rotate R e D.σ z x
  have hcoord : (fun p : X.Grp 0 × Fin n =>
      ambientClipped D.σ (R e, rotateSample R z) p.1 p.2) = rotateSample R ζ := by
    funext p
    rw [hclip]
    rfl
  have hread := chart_readout_rotate R e hσ hg z
  unfold SpinAuxiliary.potential SpinAuxiliary.pole spinChartPotentialAmbient
  dsimp only
  have he₀ : rotConfig R V 0 = rotSpin R e := rfl
  rw [he₀, hread, ha, transition_rotate]
  have hnorm (x : X.Grp 0) :
      ‖spinChartClip D.σ (spinChartProject (rotSpin R e) (rotateSample R z) x)‖ =
      ‖spinChartClip D.σ (spinChartProject e z x)‖ := by
    change ‖ambientClipped D.σ (R e, rotateSample R z) x‖ = ‖clip z x‖
    rw [hclip, R.norm_map]
  simp only [hnorm]
  congr 1
  have he : (fun p : X.Grp 0 × Fin n =>
      ((spinChartClip D.σ (spinChartProject (rotSpin R e) (rotateSample R z) p.1) :
        SpinTangent (rotSpin R e)) : Amb n) p.2) = rotateSample R ζ := hcoord
  rw [he]
  have hq : (fun p : X.Grp 0 × Fin n => ∑ y,
      D.ops.avg y p.1 * D.coords (rotConfig R V) y p.2) = rotateSample R Qw := by
    dsimp only [Qw]
    rw [rotate_row R (fun x y => D.ops.avg y x) (D.coords V)]
    funext p
    exact Finset.sum_congr rfl fun y _ => congrArg (fun a : Amb n => D.ops.avg y p.1 * a p.2)
      (coords_rotate D R V y)
  rw [hq]
  change spinChartQuadratic (spinCovCoords n (D.ops.gram (X.per 0).step D.c₀))
    (rotateSample R Qw) (rotateSample R ζ) = _
  exact spinChartQuadratic_rotate (D.ops.gram (X.per 0).step D.c₀) R Qw ζ

/-- Tensor rotation as a linear isometry, so it commutes with Bochner integration. -/
@[expose] noncomputable def tensorRotationIsometry {n l : ℕ} (R : Amb n ≃ₗᵢ[ℝ] Amb n) :
    Tensor n l →ₗᵢ[ℝ] Tensor n l where
  toFun := tensorRot R
  map_add' x y := by
    ext i
    change (∑ j, (x j + y j) * ∏ a, R (EuclideanSpace.single (j a) 1) (i a)) = _
    simp only [tensorRot, add_mul, PiLp.add_apply, Finset.sum_add_distrib]
  map_smul' c x := by
    ext i
    change (∑ j, (c * x j) * ∏ a, R (EuclideanSpace.single (j a) 1) (i a)) = _
    simp only [tensorRot, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc,
      RingHom.id_apply]
  norm_map' := Harmonics.tensorRot_norm R

/-- The integral of the rotated weighted source equals the rotated original integral. -/
theorem tilted_rotation_integral {X : Type} [MeasurableSpace X] {n l : ℕ}
    (μ ν : Measure X) (R : Amb n ≃ₗᵢ[ℝ] Amb n)
    (T : X → X) (hT : Measurable T) (hμ : μ.map T = ν)
    (W W' : X → ℝ) (f f' : X → Tensor n l)
    (hf' : StronglyMeasurable f') (hW' : Measurable W')
    (hW : ∀ z, W' (T z) = W z) (hf : ∀ z, f' (T z) = tensorRot R (f z)) :
    (∫ z, f' z ∂ν.tilted (fun z => -W' z)) =
      tensorRot R (∫ z, f z ∂μ.tilted (fun z => -W z)) := by
  let ρ := fun z => Real.exp (-W z)
  let ρ' := fun z => Real.exp (-W' z)
  have hρ' : Measurable ρ' := hW'.neg.exp
  have hZ : (∫ z, ρ' z ∂ν) = ∫ z, ρ z ∂μ := by
    rw [← hμ, integral_map hT.aemeasurable hρ'.aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all μ fun z => by simp only [ρ, ρ', hW])
  rw [integral_tilted, integral_tilted]
  change (∫ z, (ρ' z / ∫ v, ρ' v ∂ν) • f' z ∂ν) = _
  rw [hZ, ← hμ]
  have htest : AEStronglyMeasurable (fun z => (ρ' z / ∫ v, ρ v ∂μ) • f' z) (μ.map T) :=
    (hρ'.div_const _).aestronglyMeasurable.smul hf'.aestronglyMeasurable
  rw [integral_map hT.aemeasurable htest]
  let L := tensorRotationIsometry (l := l) R
  have he (z : X) : (ρ' (T z) / ∫ v, ρ v ∂μ) • f' (T z) =
      L ((ρ z / ∫ v, ρ v ∂μ) • f z) := by
    rw [hf, map_smul]
    simp only [ρ', ρ, hW]
    rfl
  rw [show (fun z => (ρ' (T z) / ∫ v, ρ v ∂μ) • f' (T z)) =
    fun z => L ((ρ z / ∫ v, ρ v ∂μ) • f z) from funext he, L.integral_comp_comm]
  rfl

/-- The auxiliary output law commutes with common orthogonal rotations. -/
theorem predict_rotate {L r n l : ℕ} [NeZero L] (D : SpinAuxiliary L r n) (g : StepGrid)
    (R : Amb n ≃ₗᵢ[ℝ] Amb n) (V : Config ((spinAux L r).Grp 1) n)
    (f : Config ((spinAux L r).Grp 0) n → Tensor n l)
    (hf : ∀ q, f (rotConfig R q) = tensorRot R (f q))
    (ha : ∀ q, D.action (rotConfig R q) = D.action q)
    (hσ : 0 < D.σ) (hg : |spinNoise D.b| * (2 * D.σ ^ 20) < 1)
    (hW : Measurable (D.potential g (rotConfig R V)))
    (hF : StronglyMeasurable (fun z => f
      (spinChartReadAmbient (rotConfig R V 0) (spinNoise D.b) D.σ z))) :
    D.predict g f (rotConfig R V) = tensorRot R (D.predict g f V) := by
  unfold SpinAuxiliary.predict SpinAuxiliary.pole spinChartPredict spinChartLaw
  refine tilted_rotation_integral _ _ R (rotateSample R) (rotateSample_continuous R).measurable
    ?_ _ _ _ _ hF hW (fun z => potential_rotate D g R V z ha hσ hg) (fun z => ?_)
  · rw [mean_rotate]
    exact gaussian_rotateSample_mean (D.ops.cov : Matrix ((spinAux L r).Grp 0)
      ((spinAux L r).Grp 0) ℝ) R (D.mean V)
  · have he : rotConfig R V 0 = rotSpin R (V 0) := rfl
    rw [he, chart_readout_rotate R (V 0) hσ hg, hf]

end SigmaModel.SpinContraction
