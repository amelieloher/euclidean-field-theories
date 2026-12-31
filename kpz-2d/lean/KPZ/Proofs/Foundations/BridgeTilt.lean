module

public import KPZ.Statements.Foundations.GeneralGaussian
import KPZ.Proofs.Foundations.BridgeTilt.Std
import KPZ.Proofs.Foundations.Bridge.Law
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-!
# Gaussian change of measure for the bridge

`GeneralGaussian.lean`: `BridgeTilt.Stmt`. The bridge is the image of the standard bridge under the
affine map `bridgePath s t x y`, so an affine functional of it is, up to a constant, a linear
combination `X` of evaluations of the standard bridge. The tilt of the standard bridge by `X` is
the shift by `κ'(u) = E[b(u) X]` (`BridgeTilt.withDensity_lin_eq_map_add`, via
`Maps.map_restrict_add_covariance`); it is transported through `bridgePath`.
-/

namespace KPZ.Foundations

open MeasureTheory ProbabilityTheory
open scoped unitInterval InnerProductSpace

private theorem withDensity_map_apply {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {P : Measure α} {F : α → β} (hF : Measurable F) {h : β → ENNReal} (hh : Measurable h) :
    (P.map F).withDensity h = (P.withDensity (h ∘ F)).map F := by
  ext S hS
  rw [withDensity_apply _ hS, Measure.map_apply hF hS, withDensity_apply _ (hF hS),
    ← lintegral_indicator hS, lintegral_map (hh.indicator hS) hF,
    ← lintegral_indicator (hF hS)]
  refine lintegral_congr fun b => ?_
  by_cases hb : F b ∈ S <;> simp [Set.indicator, hb]

public theorem bridgeTilt : BridgeTilt.Stmt := by
  intro s t hst x y m r a c₀ μ f m₀ V
  have h : IsStdBridge KPZ.stdBridge := stdBridge
  have hp : IsProbabilityMeasure KPZ.stdBridge := h.isProbabilityMeasure
  set P := KPZ.stdBridge with hP
  set sg : ℝ := Real.sqrt (t - s) with hsg
  set θ : ℝ → unitInterval := fun u => Set.projIcc 0 1 zero_le_one ((u - s) / (t - s)) with hθ
  set F : C(unitInterval, Plane) → Path := bridgePath s t x y with hFdef
  have hF : ∀ b u, F b u = x + (θ u : ℝ) • (y - x) + sg • b (θ u) := fun _ _ => rfl
  have hμ : μ = P.map F := rfl
  let θA : Fin m × Fin 2 → unitInterval := fun k => θ (r k.1)
  let ιA : Fin m × Fin 2 → Fin 2 := Prod.snd
  let wA : Fin m × Fin 2 → ℝ := fun k => sg * a k.1 k.2
  set X := BridgeTilt.lin θA ιA wA with hX
  set c₁ : ℝ := c₀ + ∑ k, ⟪a k, x + (θ (r k) : ℝ) • (y - x)⟫_ℝ with hc₁
  have hFm : Measurable F := by
    refine ContinuousMap.measurable_iff_eval.2 fun u => ?_
    simp only [hF]
    exact measurable_const.add ((ContinuousMap.measurable_eval (θ u)).const_smul sg)
  have hfm : Measurable f :=
    measurable_const.add (Finset.measurable_sum _ fun k _ =>
      Measurable.inner measurable_const (ContinuousMap.measurable_eval (r k)))
  have hfF : ∀ b, f (F b) = c₁ + X b := by
    intro b
    show c₀ + ∑ k, ⟪a k, F b (r k)⟫_ℝ = c₁ + X b
    simp only [hF, inner_add_right, inner_smul_right, Finset.sum_add_distrib, hc₁, add_assoc]
    congr 2
    simp only [hX, BridgeTilt.lin, Fintype.sum_prod_type, Fin.sum_univ_two,
      wA, θA, ιA, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by ring
  have hFmap : ∀ g : Path → ℝ, Measurable g → ∫ X', g X' ∂μ = ∫ b, g (F b) ∂P := fun g hg => by
    rw [hμ, integral_map hFm.aemeasurable hg.aestronglyMeasurable]
  have hXint : Integrable X P := (BridgeTilt.memLp_lin h θA ιA wA).integrable one_le_two
  have hm₀ : m₀ = c₁ := by
    show ∫ X', f X' ∂μ = c₁
    rw [hFmap f hfm]
    simp only [hfF]
    rw [integral_add (integrable_const _) hXint, BridgeTilt.integral_lin h θA ιA wA]
    simp
  have hf0 : ∀ b, f (F b) - m₀ = X b := fun b => by rw [hfF, hm₀]; ring
  have hV : V = ∫ b, X b ^ 2 ∂P := by
    show ∫ X', (f X' - m₀) ^ 2 ∂μ = _
    rw [hFmap _ ((hfm.sub_const _).pow_const 2)]
    simp only [hf0]
  let κ' := BridgeTilt.linShift θA ιA wA
  have hθc : Continuous θ := continuous_projIcc.comp (by fun_prop)
  let κ : Path := ⟨fun u => sg • κ' (θ u), (κ'.continuous.comp hθc).const_smul sg⟩
  have hshift : ∀ b, F (b + κ') = F b + κ := by
    intro b
    refine ContinuousMap.ext fun u => ?_
    rw [ContinuousMap.add_apply, hF, hF]
    show x + (θ u : ℝ) • (y - x) + sg • (b (θ u) + κ' (θ u)) =
      x + (θ u : ℝ) • (y - x) + sg • b (θ u) + sg • κ' (θ u)
    rw [smul_add]
    abel
  have hadd : ∀ c : Path, Measurable fun X' : Path => X' + c := fun c =>
    (continuous_id.add continuous_const).measurable
  have hadd' : Measurable fun b : C(unitInterval, Plane) => b + κ' :=
    (continuous_id.add continuous_const).measurable
  refine ⟨κ, ?_, ?_⟩
  · intro u
    have hev : Measurable fun X' : Path => X' u := ContinuousMap.measurable_eval u
    have hi : Integrable (fun b : C(unitInterval, Plane) => b (θ u)) P :=
      BridgeTilt.integrable_eval h (θ u)
    have hi2 : Integrable (fun b : C(unitInterval, Plane) => sg • b (θ u)) P := hi.smul sg
    have hin : ∫ X', X' u ∂μ = x + (θ u : ℝ) • (y - x) := by
      rw [hμ, integral_map hFm.aemeasurable hev.aestronglyMeasurable]
      simp only [hF]
      rw [integral_add (integrable_const _) hi2, integral_const, integral_smul,
        h.integral_eval]
      simp
    have hmg : Measurable fun X' : Path =>
        (f X' - m₀) • (X' u - (x + (θ u : ℝ) • (y - x))) :=
      (hfm.sub_const _).smul (hev.sub_const _)
    rw [hin, hμ, integral_map hFm.aemeasurable hmg.aestronglyMeasurable]
    have hcong : ∀ b : C(unitInterval, Plane),
        (f (F b) - m₀) • (F b u - (x + (θ u : ℝ) • (y - x))) = (X b * sg) • b (θ u) := by
      intro b
      rw [hf0, hF, add_sub_cancel_left, smul_smul]
    simp only [hcong]
    ext i
    have hint : ∀ j, Integrable (fun b : C(unitInterval, Plane) => ((X b * sg) • b (θ u)) j) P :=
      fun j => (((BridgeTilt.memLp_lin h θA ιA wA).integrable_mul
        (BridgeTilt.memLp_coord h (θ u) j)).mul_const sg).congr
          (.of_forall fun b => by simp only [Pi.mul_apply, PiLp.smul_apply, smul_eq_mul]; ring)
    rw [eval_integral_piLp hint]
    simp only [PiLp.smul_apply, smul_eq_mul]
    have := BridgeTilt.integral_coord_mul_lin h θA ιA wA (θ u) i
    calc (κ u) i = sg * BridgeTilt.linCov θA ιA wA (θ u) i := rfl
      _ = ∫ b, b (θ u) i * X b * sg ∂P := by
        rw [integral_mul_const, hX, this, mul_comm]
      _ = _ := integral_congr_ae (.of_forall fun b => by ring)
  · have hh : Measurable fun X' : Path =>
        ENNReal.ofReal (Real.exp (f X' - m₀ - V / 2)) :=
      (Real.measurable_exp.comp ((hfm.sub_const _).sub_const _)).ennreal_ofReal
    rw [hμ, withDensity_map_apply hFm hh]
    have hcomp : (fun X' : Path => ENNReal.ofReal (Real.exp (f X' - m₀ - V / 2))) ∘ F =
        fun b => ENNReal.ofReal (Real.exp (X b - (∫ b', X b' ^ 2 ∂P) / 2)) := by
      funext b
      simp only [Function.comp_apply, ← hV, ← hf0 b]
    rw [hcomp, BridgeTilt.withDensity_lin_eq_map_add h θA ιA wA,
      Measure.map_map hFm hadd', Measure.map_map (hadd κ) hFm]
    congr 1
    funext b
    exact hshift b

end KPZ.Foundations
