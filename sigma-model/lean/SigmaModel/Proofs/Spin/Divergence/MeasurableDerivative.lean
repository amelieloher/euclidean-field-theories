module

public import SigmaModel.Proofs.Spin.Divergence.SphereWeak
public import SigmaModel.Proofs.Loc.FreeMoment.Bayes
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Joint measurability of derivatives along rotation curves

L3364. The returned field is smooth at fixed output. Difference quotients
along input rotations give joint measurability of its divergence.
-/

public section

open MeasureTheory Filter
open scoped Topology RealInnerProductSpace

namespace SigmaModel.SpinDivergence

open Bg

/-- Measurable sections and an everywhere existing scalar derivative give a
measurable parameter-dependent derivative. -/
theorem measurable_param_derivative {Ω : Type} [MeasurableSpace Ω]
    (F : ℝ → Ω → ℝ) (D : Ω → ℝ) (hF : ∀ t, Measurable (F t))
    (hD : ∀ p, HasDerivAt (fun t => F t p) (D p) 0) : Measurable D := by
  let t := fun k : ℕ => (1 : ℝ)/(k+1)
  have ht : Tendsto t atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Filter.Eventually.of_forall (fun k => by change 0 < t k; positivity)⟩
  let Q := fun k p => (t k)⁻¹ * (F (t k) p - F 0 p)
  apply measurable_of_tendsto_metrizable (f := Q)
  · intro k
    exact measurable_const.mul ((hF (t k)).sub (hF 0))
  · apply tendsto_pi_nhds.mpr
    intro p
    simpa only [zero_add, smul_eq_mul, Q, Function.comp_def] using
      (hD p).tendsto_slope_zero_right.comp ht

/-- Ambient rotation derivatives along the sphere agree with ordinary curve
derivatives, also for an extension that depends on the other configuration. -/
theorem rotation_curve_hasDerivAt {G : Type} [Fintype G] [DecidableEq G]
    {n : ℕ} (x : G) (R : Amb n →L[ℝ] Amb n) (hR : SpinSkew R)
    (F : (G → Amb n) → ℝ) (q : Config G n)
    (hF : DifferentiableAt ℝ F (ambientConfig q)) :
    HasDerivAt (fun t => F (ambientConfig (LocFreeMoment.rotateSite x R hR t q)))
      (rotDeriv x R F (ambientConfig q)) 0 := by
  have hd := LocFreeMoment.hasDerivAt_ambientRotate x R hR q
  have hzero : ambientConfig (LocFreeMoment.rotateSite x R hR 0 q) = ambientConfig q :=
    congrArg ambientConfig (LocFreeMoment.rotateSite_zero x R hR q)
  have hf : HasFDerivAt F (fderiv ℝ F (ambientConfig q))
      (ambientConfig (LocFreeMoment.rotateSite x R hR 0 q)) := by
    rw [hzero]
    exact hF.hasFDerivAt
  have he := hf.comp_hasDerivAt 0 hd
  change HasDerivAt (fun t => F (ambientConfig (LocFreeMoment.rotateSite x R hR t q))) _ 0 at he
  convert he using 1
  unfold rotDeriv
  congr 1
  funext y
  by_cases hy : y = x <;> simp [siteGenerator, ambientConfig, hy]

theorem rotateSite_continuous {G : Type} {n : ℕ} (x : G) (R : Amb n →L[ℝ] Amb n)
    (hR : SpinSkew R) (t : ℝ) : Continuous (LocFreeMoment.rotateSite x R hR t) := by
  classical
  apply continuous_pi
  intro y
  by_cases hy : y = x
  · subst y
    apply Continuous.subtype_mk
    have he : (fun q : Config G n => (LocFreeMoment.rotateSite x R hR t q x : Amb n)) =
        fun q => NormedSpace.exp (t • R) (q x : Amb n) :=
      funext (LocFreeMoment.rotateSite_apply x R hR t)
    rw [he]
    exact (NormedSpace.exp (t • R)).continuous.comp
      (continuous_subtype_val.comp (continuous_apply x))
  · simpa only [LocFreeMoment.rotateSite_of_ne R hR t _ hy] using
      (continuous_apply y : Continuous (fun q : Config G n => q y))

/-- A family of smooth extensions of a measurable function on a product of
spheres has jointly measurable rotation derivatives on that product. -/
theorem measurable_rotation_score {G Ω : Type} [Fintype G] [DecidableEq G]
    [MeasurableSpace Ω] {n : ℕ} (x : G) (R : Amb n →L[ℝ] Amb n) (hR : SpinSkew R)
    (F : Ω → (G → Amb n) → ℝ)
    (hF : ∀ ω, Differentiable ℝ (F ω))
    (hm : Measurable (fun p : Config G n × Ω => F p.2 (ambientConfig p.1))) :
    Measurable (fun p : Config G n × Ω => rotDeriv x R (F p.2) (ambientConfig p.1)) := by
  let K := fun t (p : Config G n × Ω) =>
    F p.2 (ambientConfig (LocFreeMoment.rotateSite x R hR t p.1))
  apply measurable_param_derivative K
  · intro t
    exact hm.comp (((rotateSite_continuous x R hR t).measurable.comp measurable_fst).prodMk
      measurable_snd)
  · intro p
    exact rotation_curve_hasDerivAt x R hR (F p.2) p.1 (hF p.2 _)

open Classical in
/-- The rotation trace has joint measurability even if the chosen ambient
extensions themselves are only known to be measurable on the spheres. -/
theorem measurable_sphere_divergence {G Ω : Type} [Fintype G] [DecidableEq G]
    [MeasurableSpace Ω] {n : ℕ} (A : Ω → (G → Amb n) → ℝ)
    (U : Ω → (G → Amb n) → G → Amb n)
    (hA : ∀ ω, ContDiff ℝ 1 (A ω)) (hU : ∀ ω, ContDiff ℝ 1 (U ω))
    (hAm : Measurable (fun p : Config G n × Ω => A p.2 (ambientConfig p.1)))
    (hUm : Measurable (fun p : Config G n × Ω => U p.2 (ambientConfig p.1)))
    (htan : ∀ ω (q : Config G n) x, inner ℝ (q x : Amb n) (U ω (ambientConfig q) x) = 0) :
    Measurable (fun p : Config G n × Ω =>
      fderiv ℝ (A p.2) (ambientConfig p.1) (U p.2 (ambientConfig p.1)) -
        ∑ x : G, ∑ a : RotPlane n, rotDeriv x (planeGenerator a)
          (fun w => inner ℝ (planeGenerator a (w x)) (U p.2 w x)) (ambientConfig p.1)) := by
  have he (p : Config G n × Ω) :
      fderiv ℝ (A p.2) (ambientConfig p.1) (U p.2 (ambientConfig p.1)) =
        ∑ x : G, ∑ a : RotPlane n, inner ℝ (planeGenerator a (ambientConfig p.1 x))
          (U p.2 (ambientConfig p.1) x) *
          rotDeriv x (planeGenerator a) (A p.2) (ambientConfig p.1) := by
    conv_lhs => rw [← direction_as_rotation_sum p.1 _ (htan p.2 p.1)]
    simp only [map_sum, map_smul, smul_eq_mul, rotDeriv, ambientConfig]
  simp_rw [he]
  have hc (x : G) (a : RotPlane n) : Measurable (fun p : Config G n × Ω =>
      inner ℝ (planeGenerator a (ambientConfig p.1 x)) (U p.2 (ambientConfig p.1) x)) := by
    have h₁ : Measurable (fun p : Config G n × Ω => planeGenerator a (ambientConfig p.1 x)) :=
      (planeGenerator a).continuous.measurable.comp
        (continuous_subtype_val.measurable.comp ((measurable_pi_apply x).comp measurable_fst))
    exact (continuous_inner : Continuous (fun p : Amb n × Amb n => inner ℝ p.1 p.2)).measurable.comp
      (h₁.prodMk ((measurable_pi_apply x).comp hUm))
  apply Measurable.sub
  · exact Finset.measurable_sum _ fun x _ => Finset.measurable_sum _ fun a _ =>
      (hc x a).mul (measurable_rotation_score x (planeGenerator a) (Harmonics.plane_skew a)
        A (fun ω => (hA ω).differentiable one_ne_zero) hAm)
  · apply Finset.measurable_sum
    intro x _
    apply Finset.measurable_sum
    intro a _
    apply measurable_rotation_score x (planeGenerator a) (Harmonics.plane_skew a) _
      (fun ω => (((planeGenerator a).contDiff.comp (contDiff_apply ℝ _ x)).inner ℝ
        ((contDiff_apply ℝ _ x).comp (hU ω))).differentiable one_ne_zero) (hc x a)

end SigmaModel.SpinDivergence
