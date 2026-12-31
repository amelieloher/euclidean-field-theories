module

public import SigmaModel.Proofs.Point.DifferenceGraph.Zonal
public import SigmaModel.Statements.Point.Wave
public import SigmaModel.Proofs.Bg.Sphere.Harmonics.Frame
public import SigmaModel.Proofs.Bg.Sphere.Rotations.Flow
public import SigmaModel.Proofs.Point.DifferenceGraph.WeakCompact

/-! Rotation difference quotients and the zonal kernel (L7429–L7431). -/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace SigmaModel.DifferenceGraph

open Bg

noncomputable section

variable {ι : Type} {n : ℕ}

/-- Rotate precisely the given site. -/
def oneSiteIso [DecidableEq ι] (x : ι) (τ : RotPlane n) (θ : ℝ) (i : ι) :
    Amb n ≃ₗᵢ[ℝ] Amb n :=
  if i = x then rotationExpIso (planeGenerator τ) (Harmonics.plane_skew τ) θ
  else LinearIsometryEquiv.refl ℝ (Amb n)

/-- Controlled single-site rotation on a finite or infinite spin product. -/
def move [DecidableEq ι] (x : ι) (τ : RotPlane n) (θ : ℝ) :
    Config ι n → Config ι n :=
  siteRot (oneSiteIso x τ θ)

theorem move_val [DecidableEq ι] (x : ι) (τ : RotPlane n) (θ : ℝ)
    (q : Config ι n) (i : ι) :
    (move x τ θ q i : Amb n) =
      if i = x then NormedSpace.exp (θ • planeGenerator τ) (q i : Amb n) else q i := by
  by_cases hi : i = x <;> simp [move, siteRot, oneSiteIso, rotSpin, hi, rotationExpIso_apply]

theorem rangeMove_eq {t w : ℕ} (x : Site t w) (τ : RotPlane n) (θ : ℝ)
    (q : Config (Site t w) n) : rangeMove x τ θ q = move x τ θ q := by
  classical
  funext i
  have hz : rotFlow [(x, planeGenerator τ)] (fun _ => θ) (ambientConfig q) i =
      (move x τ θ q i : Amb n) := by
    rw [move_val]
    by_cases hi : i = x <;> simp [rotFlow, Function.update_apply, hi, ambientConfig]
  have hz' : rotFlow [(x, planeGenerator τ)] (fun _ => θ) (ambientConfig q) i ∈
      Metric.sphere (0 : Amb n) 1 := by rw [hz]; exact (move x τ θ q i).property
  unfold rangeMove locSpinFlow
  dsimp only
  have heq : Classical.decEq (Site t w) = (inferInstance : DecidableEq (Site t w)) :=
    Subsingleton.elim _ _
  split
  · apply Subtype.ext
    change @rotFlow (Site t w) (Classical.decEq _) n [(x, planeGenerator τ)]
      (fun _ => θ) (ambientConfig q) i = _
    rw [heq]
    exact hz
  · rename_i h
    apply (h ?_).elim
    change @rotFlow (Site t w) (Classical.decEq _) n [(x, planeGenerator τ)]
      (fun _ => θ) (ambientConfig q) i ∈ Metric.sphere (0 : Amb n) 1
    rw [heq]
    exact hz'

theorem move_zero [DecidableEq ι] (x : ι) (τ : RotPlane n) (q : Config ι n) :
    move x τ 0 q = q := by
  funext i
  apply Subtype.ext
  rw [move_val]
  by_cases hi : i = x <;> simp [hi, rotationExp_zero]

theorem move_measurable [DecidableEq ι] (x : ι) (τ : RotPlane n) (θ : ℝ) :
    Measurable (move x τ θ) := by
  apply Measurable.of_eval
  intro i
  have hc : Continuous (rotSpin (oneSiteIso x τ θ i)) :=
    ((oneSiteIso x τ θ i).continuous.comp continuous_subtype_val).subtype_mk _
  exact hc.measurable.comp (measurable_pi_apply i)

theorem move_preserving [Fintype ι] [DecidableEq ι]
    (x : ι) (τ : RotPlane n) (θ : ℝ) :
    MeasurePreserving (move x τ θ) (productUnif ι n) (productUnif ι n) :=
  ProductRotation.proof n _

theorem move_ambient_deriv [Fintype ι] [DecidableEq ι] (x : ι) (τ : RotPlane n)
    (q : Config ι n) :
    HasDerivAt (fun θ : ℝ => ambientConfig (move x τ θ q))
      (Pi.single x (planeGenerator τ (q x : Amb n))) 0 := by
  apply hasDerivAt_pi.mpr
  intro i
  by_cases hi : i = x
  · subst i
    simpa [ambientConfig, move_val, rotationExp_zero] using
      hasDerivAt_rotationExp_apply (planeGenerator τ) 0 (q x : Amb n)
  · simpa [ambientConfig, move_val, hi, Pi.single_eq_of_ne hi] using
      hasDerivAt_const (0 : ℝ) (q i : Amb n)

section Average

variable [Fintype ι] [DecidableEq ι]
local notation "area" => productUnif ι n

theorem smoothAverage_covariant (o : Sph n) (hn : 0 < n) {ε : ℝ}
    (hε : 0 < ε) (hε' : ε ≤ 1 / 2) (x : ι) (τ : RotPlane n) (θ : ℝ)
    (F : Config ι n → ℂ) (hF : StronglyMeasurable F) (q : Config ι n) :
    smoothAverage o ε F (ambientConfig (move x τ θ q)) =
      smoothAverage o ε (fun v => F (move x τ θ v)) (ambientConfig q) := by
  let g := oneSiteIso x τ θ
  have hm := move_preserving x τ θ
  rw [smoothAverage_eq o hε, smoothAverage_eq o hε]
  let f := fun v : Config ι n => kernel ε (move x τ θ q) v • F v
  have hkc := kernel_continuous (ι := ι) o hε
  have hk : Continuous (kernel ε (move x τ θ q)) := by
    have h := hkc.comp (continuous_const.prodMk continuous_id :
      Continuous fun v : Config ι n => (move x τ θ q, v))
    simpa only [Function.comp_def] using h
  have hf : AEStronglyMeasurable f area := hk.aestronglyMeasurable.smul hF.aestronglyMeasurable
  have he := integral_map hm.measurable.aemeasurable (f := f) (hm.map_eq.symm ▸ hf)
  rw [hm.map_eq] at he
  change (∫ v, f v ∂area) = _
  rw [he]
  apply integral_congr_ae
  refine .of_forall fun v => ?_
  change kernel ε (siteRot g q) (siteRot g v) • F (move x τ θ v) =
    kernel ε q v • F (move x τ θ v)
  rw [kernel_rotation hn hε hε' g q v]

/-- The difference quotient of the class under a one-site rotation, on product area. -/
def quotient (x : ι) (τ : RotPlane n) (θ : ℝ) (F : Lp ℂ 2 area) :
    Lp ℂ 2 area :=
  θ⁻¹ • (Lp.compMeasurePreserving (move x τ θ) (move_preserving x τ θ) F - F)

theorem quotient_ae (x : ι) (τ : RotPlane n) (θ : ℝ) (F : Lp ℂ 2 area) :
    quotient x τ θ F =ᵐ[area] fun q => θ⁻¹ • (F (move x τ θ q) - F q) := by
  unfold quotient
  filter_upwards [Lp.coeFn_smul θ⁻¹
      (Lp.compMeasurePreserving (move x τ θ) (move_preserving x τ θ) F - F),
    Lp.coeFn_sub (Lp.compMeasurePreserving (move x τ θ) (move_preserving x τ θ) F) F,
    Lp.coeFn_compMeasurePreserving F (move_preserving x τ θ)] with q h₁ h₂ h₃
  rw [h₁, Pi.smul_apply, h₂, Pi.sub_apply, h₃, Function.comp_apply]

theorem average_quotient [IsFiniteMeasure area] (o : Sph n) (hn : 0 < n) {ε : ℝ}
    (hε : 0 < ε) (hε' : ε ≤ 1 / 2) (x : ι) (τ : RotPlane n) (θ : ℝ)
    (F : Lp ℂ 2 area) (q : Config ι n) :
    kernelEvaluation o hε q (quotient x τ θ F) =
      θ⁻¹ • (smoothAverage o ε F (ambientConfig (move x τ θ q)) -
        smoothAverage o ε F (ambientConfig q)) := by
  unfold quotient
  rw [map_smul, map_sub, kernelEvaluation_eq o hε, kernelEvaluation_eq o hε,
    smoothAverage_covariant o hn hε hε' x τ θ F (Lp.stronglyMeasurable F)]
  congr 2
  rw [smoothAverage_eq o hε, smoothAverage_eq o hε]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_compMeasurePreserving F (move_preserving x τ θ)] with v hv
  rw [hv, Function.comp_apply]

/-- The limit of each smoothed difference quotient is its ordinary directional derivative. -/
theorem average_quotient_tendsto [IsFiniteMeasure area] (o : Sph n) (hn : 0 < n) {ε : ℝ}
    (hε : 0 < ε) (hε' : ε ≤ 1 / 2) (x : ι) (τ : RotPlane n)
    (F : Lp ℂ 2 area) (q : Config ι n) :
    Tendsto (fun θ => kernelEvaluation o hε q (quotient x τ θ F)) (𝓝[≠] 0)
      (𝓝 (fderiv ℝ (smoothAverage o ε F) (ambientConfig q)
        (Pi.single x (planeGenerator τ (q x : Amb n))))) := by
  have hs := smoothAverage_smooth o ε ((Lp.memLp F).integrable (by norm_num))
  have hd := (hs.differentiable (by simp) (ambientConfig q)).hasFDerivAt
  have hm := move_ambient_deriv x τ q
  have hd' : HasFDerivAt (smoothAverage o ε F)
      (fderiv ℝ (smoothAverage o ε F) (ambientConfig q))
      (ambientConfig (move x τ 0 q)) := by simpa only [move_zero] using hd
  have hh := hd'.comp_hasDerivAt 0 hm
  apply (hasDerivAt_iff_tendsto_slope.mp hh).congr'
  refine .of_forall fun θ => ?_
  change slope (smoothAverage o ε F ∘ fun θ => ambientConfig (move x τ θ q)) 0 θ =
    kernelEvaluation o hε q (quotient x τ θ F)
  rw [average_quotient o hn hε hε']
  simp [slope_def_module, move_zero]

end Average

end

end SigmaModel.DifferenceGraph
