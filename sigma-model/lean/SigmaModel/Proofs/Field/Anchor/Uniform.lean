module

public import SigmaModel.Proofs.Field.Anchor.Nonzero
public import SigmaModel.Proofs.Bg.Laws.Tower.Rotation
public import SigmaModel.Proofs.Bg.Sphere.Group.Uniform
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-!
# The anchor direction is uniform (L487–L495, L8181)

The uniqueness argument and rotation proof are adapted from this repository's
earlier development.
-/

public section

open MeasureTheory
open scoped NNReal InnerProductSpace

namespace SigmaModel

/-- A law on the unit sphere which every orthogonal map preserves is determined. -/
private theorem sphere_law_eq_of_invariant {n : ℕ} (μ ν : Measure (Amb n)) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν]
    (hμ : ∀ g : Amb n ≃ₗᵢ[ℝ] Amb n, μ.map g = μ) (hν : ∀ g : Amb n ≃ₗᵢ[ℝ] Amb n, ν.map g = ν)
    (hμ1 : ∀ᵐ x ∂μ, ‖x‖ = 1) (hν1 : ∀ᵐ x ∂ν, ‖x‖ = 1) : μ = ν := by
  have rot : ∀ (κ : Measure (Amb n)), (∀ g : Amb n ≃ₗᵢ[ℝ] Amb n, κ.map g = κ) →
      ∀ x y : Amb n, ‖x‖ = ‖y‖ → charFun κ x = charFun κ y := by
    intro κ hκ x y hxy
    let g : Amb n ≃ₗᵢ[ℝ] Amb n := (Submodule.span ℝ {x - y})ᗮ.reflection
    have hg : g x = y := Submodule.reflection_sub hxy
    have hgg : ∀ z, inner ℝ (g z) y = inner ℝ z x := fun z => by
      rw [← hg]
      exact g.inner_map_map z x
    rw [charFun_apply, charFun_apply]
    conv_rhs => rw [← hκ g, integral_map g.continuous.measurable.aemeasurable
      (Continuous.aestronglyMeasurable (by fun_prop))]
    simp only [hgg]
  refine Measure.ext_of_charFun (funext fun ξ => ?_)
  let H : Amb n × Amb n → ℂ :=
    fun z => Complex.exp ((‖ξ‖ * inner ℝ z.1 z.2 : ℝ) * Complex.I)
  have hHc : Continuous H := by fun_prop
  have hint : Integrable H (μ.prod ν) :=
    Integrable.of_bound hHc.aestronglyMeasurable 1
      (ae_of_all _ fun z => (Complex.norm_exp_ofReal_mul_I _).le)
  have h1 : ∫ y, charFun μ (‖ξ‖ • y) ∂ν = charFun μ ξ := by
    have : (fun y => charFun μ (‖ξ‖ • y)) =ᵐ[ν] fun _ => charFun μ ξ := by
      filter_upwards [hν1] with y hy
      exact rot μ hμ _ _ (by rw [norm_smul, hy, norm_norm, mul_one])
    rw [integral_congr_ae this]; simp
  have h2 : ∫ x, charFun ν (‖ξ‖ • x) ∂μ = charFun ν ξ := by
    have : (fun x => charFun ν (‖ξ‖ • x)) =ᵐ[μ] fun _ => charFun ν ξ := by
      filter_upwards [hμ1] with y hy
      exact rot ν hν _ _ (by rw [norm_smul, hy, norm_norm, mul_one])
    rw [integral_congr_ae this]; simp
  rw [← h1, ← h2]
  have e1 : ∫ y, charFun μ (‖ξ‖ • y) ∂ν = ∫ y, ∫ x, H (x, y) ∂μ ∂ν := by
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [charFun_apply, H, inner_smul_right]
  have e2 : ∫ x, charFun ν (‖ξ‖ • x) ∂μ = ∫ x, ∫ y, H (x, y) ∂ν ∂μ := by
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [charFun_apply, H, inner_smul_right, real_inner_comm x]
  rw [e1, e2]
  exact (integral_integral_swap (f := fun x y => H (x, y)) hint).symm

theorem FieldAnchorUniform.proof : FieldAnchorUniform.Stmt := by
  intro n hn h hh β R _ r B hR hB Ω _ P _ q hq
  obtain ⟨-, hDm, hne⟩ := FieldAnchorNonzero.proof n hn h hh β R r B hR hB Ω P q hq
  have hn0 : 0 < n := by omega
  have := isProbabilityMeasure_sphUnif hn0
  let D : Config (Site R R) n → Amb n := fun x => anchorDir β r B h (fun _ => x)
  have hD0 (o : Ω) : anchorDir β r B h (fun t => q t o) = D (q 0 o) := by
    simp [D, anchorDir, anchor, rescaledField]
  have hrot (g : Amb n ≃ₗᵢ[ℝ] Amb n) (x : Config (Site R R) n) :
      D (rotConfig g x) = g (D x) := by
    simp only [D, anchorDir, FieldAnchor.config_anchor_rot hh, g.norm_map, map_smul]
  have hDmeas : Measurable D := by
    have hA := (FieldAnchor.continuous_config_anchor (n := n) (R := R)
      (β := β) (r := r) (B := B) hh).measurable
    exact (hA.norm.inv).smul hA
  have hmapD : P.map (fun o => anchorDir β r B h (fun t => q t o)) =
      (torusLaw β R R n).map D := by
    rw [← FieldAnchor.map_time_zero hq hn0, Measure.map_map hDmeas (hq.measurable 0)]
    congr 1
    exact funext hD0
  refine sphere_law_eq_of_invariant _ _ ?_ ?_ ?_ ?_
  · intro g
    have hg : Measurable (rotConfig (ι := Site R R) g) :=
      measurable_pi_iff.mpr fun x =>
        (g.continuous.measurable.comp
          (measurable_subtype_coe.comp (measurable_pi_apply x))).subtype_mk
    rw [hmapD, Measure.map_map g.continuous.measurable hDmeas]
    let η : Config (Site R R) n := fun _ => (nonempty_of_isProbabilityMeasure (sphUnif n)).some
    conv_rhs => rw [← (Bg.CondLawRotation.proof n R R β ∅ η g).2.2,
      Measure.map_map hDmeas hg]
    congr 1
    exact funext fun x => (hrot g x).symm
  · intro g
    have hg := Bg.SphereUniform.proof n g
    rw [Measure.map_map g.continuous.measurable measurable_subtype_coe]
    conv_rhs => rw [← hg.map_eq, Measure.map_map measurable_subtype_coe hg.measurable]
    rfl
  · refine (ae_map_iff hDm.aemeasurable
      (measurableSet_eq_fun measurable_norm measurable_const)).mpr ?_
    filter_upwards [hne] with o ho
    rw [anchorDir, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr ho)]
  · refine (ae_map_iff measurable_subtype_coe.aemeasurable
      (measurableSet_eq_fun measurable_norm measurable_const)).mpr ?_
    exact ae_of_all _ fun x => by simp

end SigmaModel
