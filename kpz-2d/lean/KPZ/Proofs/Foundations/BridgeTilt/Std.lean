module

public import KPZ.Defs.Bridge
import KPZ.Proofs.Foundations.BridgeTilt.Ext
import KPZ.Proofs.Foundations.Maps.CameronMartinFinite
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# Gaussian tilt of the standard bridge by a linear functional of its evaluations

For a law `P` on `C([0,1], ℝ²)` with `IsStdBridge P` and `X(b) = ∑_a w_a b(θ_a)_{ι_a}`, the measure
`P` weighted by `exp(X - E X²/2)` is the image of `P` under `b ↦ b + κ`, where
`κ(u)_i = E[b(u)_i X]`.

The proof is the finite-dimensional Cameron–Martin shift `Maps.map_restrict_add_covariance`,
together with the determination of a finite measure on paths by its finite-dimensional laws
(`BridgeTilt.ext_of_map_restrict_coords`).
-/

namespace KPZ.Foundations.BridgeTilt

open MeasureTheory ProbabilityTheory KPZ
open scoped unitInterval

/-- The linear functional `b ↦ ∑_a w_a b(θ_a)_{ι_a}` of the evaluations of a path. -/
@[expose] public def lin {A : Type*} [Fintype A] (θ : A → unitInterval) (ι : A → Fin 2) (w : A → ℝ)
    (b : C(unitInterval, Plane)) : ℝ :=
  ∑ a, w a * b (θ a) (ι a)

/-- The covariance kernel of the standard bridge against `lin`: `u, i ↦ E[b(u)_i lin(b)]`. -/
@[expose] public def linCov {A : Type*} [Fintype A] (θ : A → unitInterval) (ι : A → Fin 2) (w : A → ℝ)
    (u : unitInterval) (i : Fin 2) : ℝ :=
  ∑ a, w a * (if i = ι a then min (u : ℝ) (θ a) - u * θ a else 0)

/-- The shift path `u ↦ E[b(u) lin(b)]` as a continuous path. -/
@[expose] public def linShift {A : Type*} [Fintype A] (θ : A → unitInterval) (ι : A → Fin 2) (w : A → ℝ) :
    C(unitInterval, Plane) :=
  ⟨fun u => WithLp.toLp 2 fun i => linCov θ ι w u i, by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    refine continuous_finsetSum _ fun a _ => continuous_const.mul ?_
    by_cases hi : i = ι a
    · simp only [hi, ite_true]
      fun_prop
    · simp only [hi, ite_false]
      exact continuous_const⟩

variable {P : Measure C(unitInterval, Plane)}

private theorem isGaussianProcess_coords (h : IsStdBridge P) :
    IsGaussianProcess (fun (a : unitInterval × Fin 2) (b : C(unitInterval, Plane)) => b a.1 a.2)
      P := by
  exact h.isGaussianProcess.of_isGaussianProcess fun a => ⟨{a.1},
    (EuclideanSpace.proj (𝕜 := ℝ) a.2).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ({a.1} : Finset unitInterval) => Plane)
        ⟨a.1, Finset.mem_singleton_self _⟩), fun b => rfl⟩

public theorem integral_coord (h : IsStdBridge P) (u : unitInterval) (i : Fin 2) :
    ∫ b, b u i ∂P = 0 := by
  have hg := (h.isGaussianProcess.hasGaussianLaw_eval u).integrable
  have hc := (PiLp.proj 2 (fun _ : Fin 2 => ℝ) i (𝕜 := ℝ)).integral_comp_comm hg
  change (∫ b : C(unitInterval, Plane), b u i ∂P) = (∫ b : C(unitInterval, Plane), b u ∂P) i
    at hc
  rw [hc, h.integral_eval]
  rfl

public theorem integrable_eval (h : IsStdBridge P) (u : unitInterval) :
    Integrable (fun b : C(unitInterval, Plane) => b u) P :=
  (h.isGaussianProcess.hasGaussianLaw_eval u).integrable

public theorem memLp_coord (h : IsStdBridge P) (u : unitInterval) (i : Fin 2) :
    MemLp (fun b : C(unitInterval, Plane) => b u i) 2 P :=
  (isGaussianProcess_coords h |>.hasGaussianLaw_eval (u, i)).memLp_two

public theorem memLp_lin (h : IsStdBridge P) {A : Type*} [Fintype A] (θ : A → unitInterval)
    (ι : A → Fin 2) (w : A → ℝ) : MemLp (lin θ ι w) 2 P :=
  memLp_finsetSum _ fun a _ => (memLp_coord h (θ a) (ι a)).const_mul (w a)

public theorem integral_lin (h : IsStdBridge P) {A : Type*} [Fintype A] (θ : A → unitInterval)
    (ι : A → Fin 2) (w : A → ℝ) : ∫ b, lin θ ι w b ∂P = 0 := by
  have := h.isProbabilityMeasure
  unfold lin
  rw [integral_finsetSum _ fun a _ => ((memLp_coord h (θ a) (ι a)).integrable one_le_two).const_mul _]
  exact Finset.sum_eq_zero fun a _ => by rw [integral_const_mul, integral_coord h, mul_zero]

public theorem integral_coord_mul_lin (h : IsStdBridge P) {A : Type*} [Fintype A]
    (θ : A → unitInterval) (ι : A → Fin 2) (w : A → ℝ) (u : unitInterval) (i : Fin 2) :
    ∫ b, b u i * lin θ ι w b ∂P = linCov θ ι w u i := by
  unfold lin linCov
  simp only [Finset.mul_sum]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun c _ => ?_
    calc ∫ b, b u i * (w c * b (θ c) (ι c)) ∂P
        = w c * ∫ b, b u i * b (θ c) (ι c) ∂P := by
          rw [← integral_const_mul]
          exact integral_congr_ae (.of_forall fun b => by ring)
      _ = _ := by rw [h.integral_coord_mul u (θ c) i (ι c)]
  · exact fun c _ => (((memLp_coord h u i).integrable_mul (memLp_coord h (θ c) (ι c))).const_mul
      (w c)).congr (.of_forall fun b => by simp only [Pi.mul_apply]; ring)

/-- **Gaussian tilt of the standard bridge.** -/
public theorem withDensity_lin_eq_map_add (h : IsStdBridge P) {A : Type*} [Fintype A]
    (θ : A → unitInterval) (ι : A → Fin 2) (w : A → ℝ) :
    P.withDensity (fun b => ENNReal.ofReal
        (Real.exp (lin θ ι w b - (∫ b', lin θ ι w b' ^ 2 ∂P) / 2))) =
      P.map (fun b => b + linShift θ ι w) := by
  classical
  have hp := h.isProbabilityMeasure
  let g : unitInterval × Fin 2 → C(unitInterval, Plane) → ℝ := fun a b => b a.1 a.2
  have hg : IsGaussianProcess g P := isGaussianProcess_coords h
  have hg0 : ∀ a, ∫ b, g a b ∂P = 0 := fun a => integral_coord h a.1 a.2
  have hgm : ∀ a, Measurable (g a) := fun a =>
    (EuclideanSpace.proj (𝕜 := ℝ) a.2).continuous.measurable.comp
      (ContinuousMap.measurable_eval a.1)
  have hmem : ∀ a, MemLp (g a) 2 P := fun a => (hg.hasGaussianLaw_eval a).memLp_two
  have hlin : lin θ ι w = fun b => ∑ a, w a * g (θ a, ι a) b := rfl
  have hX : MemLp (lin θ ι w) 2 P := by
    rw [hlin]
    exact memLp_finsetSum _ fun a _ => (hmem (θ a, ι a)).const_mul (w a)
  have hXg : hX.toLp (lin θ ι w) ∈ Maps.valueSpan g P := by
    have : hX.toLp (lin θ ι w) = ∑ a, w a • (hmem (θ a, ι a)).toLp (g (θ a, ι a)) := by
      refine Lp.ext ?_
      have h1 : ∀ᵐ b ∂P, ∀ a, (w a • (hmem (θ a, ι a)).toLp (g (θ a, ι a)) : Lp ℝ 2 P) b =
          w a * g (θ a, ι a) b := by
        refine ae_all_iff.2 fun a => ?_
        filter_upwards [Lp.coeFn_smul (w a) ((hmem (θ a, ι a)).toLp (g (θ a, ι a))),
          (hmem (θ a, ι a)).coeFn_toLp] with b e1 e2
        rw [e1, Pi.smul_apply, e2, smul_eq_mul]
      filter_upwards [hX.coeFn_toLp,
        Lp.coeFn_finsetSum Finset.univ fun a => w a • (hmem (θ a, ι a)).toLp (g (θ a, ι a)),
        h1] with b e1 e2 e3
      rw [e1, e2, Finset.sum_apply]
      exact Finset.sum_congr rfl fun a _ => (e3 a).symm
    rw [this]
    exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Maps.toLp_mem_valueSpan _)
  have hc : ∀ a : unitInterval × Fin 2, ∫ b, g a b * lin θ ι w b ∂P = linCov θ ι w a.1 a.2 :=
    fun a => integral_coord_mul_lin h θ ι w a.1 a.2
  have key := fun J : Finset (unitInterval × Fin 2) =>
    Maps.map_restrict_add_covariance hg hg0 hgm hX hXg J
  simp only [hc] at key
  have hmeas : Measurable fun b : C(unitInterval, Plane) => b + linShift θ ι w :=
    (continuous_id.add continuous_const).measurable
  have hmc : Measurable (coords : C(unitInterval, Plane) → _) := measurable_coords
  have key' : ∀ J : Finset (unitInterval × Fin 2),
      (P.withDensity fun b => ENNReal.ofReal
        (Real.exp (lin θ ι w b - (∫ b', lin θ ι w b' ^ 2 ∂P) / 2))).map
          (fun b => J.restrict (coords b)) =
      (P.map (fun b => b + linShift θ ι w)).map (fun b => J.restrict (coords b)) := by
    intro J
    have hG : Measurable fun b : C(unitInterval, Plane) => J.restrict (coords b) :=
      (Finset.measurable_restrict J).comp hmc
    rw [Measure.map_map hG hmeas]
    refine (key J).symm.trans ?_
    congr 1
  have hfin : IsFiniteMeasure (P.withDensity fun b => ENNReal.ofReal
      (Real.exp (lin θ ι w b - (∫ b', lin θ ι w b' ^ 2 ∂P) / 2))) := by
    refine ⟨?_⟩
    have h0 := congrArg (fun ν : Measure _ => ν Set.univ) (key' ∅)
    have hG : Measurable fun b : C(unitInterval, Plane) => (∅ : Finset _).restrict (coords b) :=
      (Finset.measurable_restrict _).comp hmc
    simp only [Measure.map_apply hG MeasurableSet.univ, Set.preimage_univ] at h0
    rw [h0, Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ]
    exact measure_lt_top _ _
  have := hfin
  have : IsFiniteMeasure (P.map fun b => b + linShift θ ι w) := inferInstance
  exact ext_of_map_restrict_coords key'

end KPZ.Foundations.BridgeTilt
