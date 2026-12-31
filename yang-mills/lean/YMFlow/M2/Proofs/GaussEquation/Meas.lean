module

public import YMFlow.M2.Proofs.GaussEquation.Conc
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.Analysis.SpecificLimits.Basic
import YMFlow.Lib.Graphs.Graphs01
import YMFlow.Lib.Graphs.Graphs03
import YMFlow.Lib.Taylor.Taylor02
import YMFlow.Lib.Taylor.Taylor10
import YMFlow.Lib.Taylor.Taylor12

/-!
# x.gaussequation, helper: the domain of `𝖷^f` (PartInterp, first clause)

For every free `e`: `(A, B) ↦ f_{[e]}(zeroTree A, B)` is measurable (the gradient of `f(zeroTree ·, B)` is a
limit of difference quotients, measurable in `(A, B)`; the two integrals are parametric integrals of
measurable functions), and `A ↦ f_{[e]}(zeroTree A, B)` is `C¹` with polynomial bounds (09:133, "It grows at
most polynomially").
-/

public section

noncomputable section

open YMFlow MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Interval

namespace YMFlow.M2.Proofs.GaussEquation

/-- A derivative in the second variable, of a jointly measurable function which is differentiable in it,
is measurable in both variables (a limit of difference quotients). -/
theorem measurable_fderiv_apply {X W : Type} [MeasurableSpace X] [NormedAddCommGroup W]
    [NormedSpace ℝ W] [MeasurableSpace W] [BorelSpace W] [SecondCountableTopology W]
    (g : X → W → ℝ) (hg : Measurable (fun p : W × X => g p.2 p.1))
    (hd : ∀ x w, DifferentiableAt ℝ (g x) w) (v : W) :
    Measurable (fun p : W × X => fderiv ℝ (g p.2) p.1 v) := by
  set F : ℕ → W × X → ℝ := fun n p =>
    (1 / ((n : ℝ) + 1))⁻¹ * (g p.2 (p.1 + (1 / ((n : ℝ) + 1)) • v) - g p.2 p.1) with hF
  have hmeas : ∀ n, Measurable (F n) := fun n => by
    have h1 : Measurable (fun p : W × X => g p.2 (p.1 + (1 / ((n : ℝ) + 1)) • v)) :=
      hg.comp (((continuous_add_const ((1 / ((n : ℝ) + 1)) • v)).measurable.comp
        measurable_fst).prodMk measurable_snd)
    exact (h1.sub hg).const_mul _
  refine measurable_of_tendsto_metrizable hmeas (tendsto_pi_nhds.2 fun p => ?_)
  have hD : HasDerivAt (fun t : ℝ => g p.2 (p.1 + t • v)) (fderiv ℝ (g p.2) p.1 v) 0 := by
    have hl : HasDerivAt (fun t : ℝ => p.1 + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p.1
    have hg' : HasFDerivAt (g p.2) (fderiv ℝ (g p.2) p.1) (p.1 + (0 : ℝ) • v) := by
      rw [zero_smul, add_zero]; exact (hd p.2 p.1).hasFDerivAt
    exact hg'.comp_hasDerivAt (0 : ℝ) hl
  have ht : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n => by simp only [mem_compl_iff, mem_singleton_iff]; positivity⟩
  have := hD.tendsto_slope_zero.comp ht
  refine this.congr fun n => ?_
  simp [hF, smul_eq_mul]

variable {N : ℕ} {L Lc : ℕ+} {b : ℕ}

/-- The gradient `∂_e h_B(P)` is measurable in `(P, B)`. -/
theorem measurable_coordGrad (f : Field (Torus L) (Lie N) → Field (Torus Lc) (Lie N) → ℝ)
    (hfm : Measurable (fun x : Field (Torus L) (Lie N) × Field (Torus Lc) (Lie N) => f x.1 x.2))
    (hd : ∀ B, Differentiable ℝ (fun A => f (zeroTree b A) B)) (e : Link (Torus L)) :
    Measurable (fun p : Field (Torus L) (Lie N) × Field (Torus Lc) (Lie N) =>
      coordGrad (fun A => f (zeroTree b A) p.2) p.1 e) := by
  have hg : Measurable (fun p : Field (Torus L) (Lie N) × Field (Torus Lc) (Lie N) =>
      f (zeroTree b p.1) p.2) := by
    have hz : Measurable (fun p : Field (Torus L) (Lie N) × Field (Torus Lc) (Lie N) =>
        (zeroTree b p.1, p.2)) := by
      refine Measurable.prodMk ?_ measurable_snd
      have : (fun p : Field (Torus L) (Lie N) × Field (Torus Lc) (Lie N) => zeroTree b p.1) =
          fun p => Lib.Taylor.ztCLM N b L p.1 := funext fun p => (Lib.Taylor.ztCLM_apply p.1).symm
      rw [this]
      exact (Lib.Taylor.ztCLM N b L).continuous.measurable.comp measurable_fst
    exact hfm.comp hz
  have hfun : (fun p : Field (Torus L) (Lie N) × Field (Torus Lc) (Lie N) =>
      coordGrad (fun A => f (zeroTree b A) p.2) p.1 e) = fun p =>
      ∑ a, fderiv ℝ (fun A => f (zeroTree b A) p.2) p.1 (atLink e (lieBasis N a)) • lieBasis N a := by
    funext p
    rw [Lib.Taylor.coordGrad_eq_Lam (hd p.2 p.1) e, Lib.Taylor.Lam_apply]
  rw [hfun]
  refine Finset.measurable_sum _ fun a _ => ?_
  exact (measurable_fderiv_apply (fun B A => f (zeroTree b A) B) hg (fun B A => hd B A) _).smul_const _

theorem continuous_applyJT (J : Link (Torus L) → Link (Torus Lc) → ℝ) :
    Continuous (fun B : Field (Torus Lc) (Lie N) => applyJT J B) := by
  unfold applyJT
  exact continuous_pi fun e => continuous_finsetSum _ fun f' _ =>
    (continuous_apply f').const_smul (J e f')

/-- **`f_{[e]}(zeroTree A, B)` is measurable in `(A, B)`** (09:110, 09:133). -/
theorem measurable_fBracket {Γ : Link (Torus L) → Link (Torus L) → ℝ}
    (hS : (covMatT (N := N) Γ).PosSemidef) (hΓt : ∀ e, inTreeT b e → ∀ e', Γ e e' = 0)
    (J : Link (Torus L) → Link (Torus Lc) → ℝ)
    (f : Field (Torus L) (Lie N) → Field (Torus Lc) (Lie N) → ℝ)
    (hJ : ∀ (B : Field (Torus Lc) (Lie N)) e, inTreeT b e → applyJT J B e = 0)
    (hfm : Measurable (fun x : Field (Torus L) (Lie N) × Field (Torus Lc) (Lie N) => f x.1 x.2))
    (hd : ∀ B, Differentiable ℝ (fun A => f (zeroTree b A) B)) {e : Link (Torus L)}
    (he : ¬ inTreeT b e) :
    Measurable (fun x : Field (Torus L) (Lie N) × Field (Torus Lc) (Lie N) =>
      fBracket Γ J f e (zeroTree b x.1) x.2) := by
  set μ := multivariateGaussian 0 (covMatT (N := N) Γ)
  set Φ : ((Field (Torus L) (Lie N) × Field (Torus Lc) (Lie N)) × ℝ) →
      EuclideanSpace ℝ (Link (Torus L) × LieIdx N) → Lie N := fun p x =>
    coordGrad (fun A => f (zeroTree b A) p.1.2)
      (Lib.Taylor.XX (zeroTree b p.1.1) (applyJT J p.1.2) (Lib.Graphs.Tcl N L) p.2 x) e with hΦ
  have hc : Continuous (fun q : ((Field (Torus L) (Lie N) × Field (Torus Lc) (Lie N)) × ℝ) ×
      EuclideanSpace ℝ (Link (Torus L) × LieIdx N) =>
      (Lib.Taylor.XX (zeroTree b q.1.1.1) (applyJT J q.1.1.2) (Lib.Graphs.Tcl N L) q.1.2 q.2, q.1.1.2)) := by
    have hz : Continuous (fun q : ((Field (Torus L) (Lie N) × Field (Torus Lc) (Lie N)) × ℝ) ×
        EuclideanSpace ℝ (Link (Torus L) × LieIdx N) => zeroTree b q.1.1.1) := by
      have : (fun q : ((Field (Torus L) (Lie N) × Field (Torus Lc) (Lie N)) × ℝ) ×
          EuclideanSpace ℝ (Link (Torus L) × LieIdx N) => zeroTree b q.1.1.1) =
          fun q => Lib.Taylor.ztCLM N b L q.1.1.1 := funext fun q => (Lib.Taylor.ztCLM_apply _).symm
      rw [this]; fun_prop
    have hJc := (continuous_applyJT (N := N) J).comp (show Continuous
      (fun q : ((Field (Torus L) (Lie N) × Field (Torus Lc) (Lie N)) × ℝ) ×
        EuclideanSpace ℝ (Link (Torus L) × LieIdx N) => q.1.1.2) by fun_prop)
    refine Continuous.prodMk ?_ (continuous_snd.comp (continuous_fst.comp continuous_fst))
    unfold Lib.Taylor.XX
    have hT := (Lib.Graphs.Tcl N L).continuous.comp (show Continuous
      (fun q : ((Field (Torus L) (Lie N) × Field (Torus Lc) (Lie N)) × ℝ) ×
        EuclideanSpace ℝ (Link (Torus L) × LieIdx N) => q.2) by fun_prop)
    have hθ : Continuous (fun q : ((Field (Torus L) (Lie N) × Field (Torus Lc) (Lie N)) × ℝ) ×
        EuclideanSpace ℝ (Link (Torus L) × LieIdx N) => q.1.2) := by fun_prop
    exact ((hθ.smul hz).add ((continuous_const.sub hθ).smul hJc)).add
      ((Real.continuous_sqrt.comp (continuous_const.sub (hθ.pow 2))).smul hT)
  have hΦm : StronglyMeasurable (Function.uncurry Φ) :=
    ((measurable_coordGrad f hfm hd e).comp hc.measurable).stronglyMeasurable
  have h1 := hΦm.integral_prod_right (ν := μ)
  have h2 := h1.integral_prod_right' (ν := volume.restrict (Ioc (0 : ℝ) 1))
  have hfun : (fun x : Field (Torus L) (Lie N) × Field (Torus Lc) (Lie N) =>
      fBracket Γ J f e (zeroTree b x.1) x.2) = fun x =>
      ∫ θ, ∫ y, Function.uncurry Φ ((x, θ), y) ∂μ ∂(volume.restrict (Ioc (0 : ℝ) 1)) := by
    funext x
    rw [fBracket_eq hS hΓt J f x.2 (hJ x.2) ((@Lib.Graphs.zeroTree_apply_of_tree _ _ _ x.1)) he, Lib.Taylor.Gh,
      intervalIntegral.integral_of_le zero_le_one]
    rfl
  rw [hfun]
  exact h2.measurable

end YMFlow.M2.Proofs.GaussEquation
