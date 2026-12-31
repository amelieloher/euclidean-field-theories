module

public import KPZ.Statements.Sec11.LimitInstances
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.CompactOpen

/-!
# Tools for Lemma 7.4 of the SHF paper: the modulus functional and Fatou in law

Source: the proof of Lemma 7.4, `paper-shf/sections/07-polymer.tex:155`: "The supremum is a
continuous function of the pair of functions, and the norm in `L^p` of a continuous function is
lower semicontinuous for the convergence in law."

* `modulusRegion q τ`: the compact set of `(x, y, x', y')` with `|x|, |y|, |x'|, |y'| ≤ q` and
  `|x - x'| + |y - y'| ≤ τ`.
* `modR q τ (f, g)`: the supremum of `|f(x,y) - g(x',y')|` over that set, as the sup norm of a
  continuous function on the compact set; `continuous_modR` (through `ContinuousMap.curry`),
  `abs_sub_le_modR`, `modR_le`.
* `eventually_lt_eLpNorm`: if real random variables `X k → Y` in law (on varying spaces) and
  `b < ‖Y‖_p`, then `b < ‖X k‖_p` for all large `k` (`1 ≤ p < ∞`; truncation at levels `K`,
  monotone convergence, and the convergence of the integrals of bounded continuous functions).
-/

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal BoundedContinuousFunction

namespace KPZ.SHF.StrongLimitsProof

/-- The region of the modulus of Lemma 7.4. -/
@[expose] public def modulusRegion (q τ : ℝ) : Set ((Plane × Plane) × (Plane × Plane)) :=
  {w | ‖w.1.1‖ ≤ q ∧ ‖w.1.2‖ ≤ q ∧ ‖w.2.1‖ ≤ q ∧ ‖w.2.2‖ ≤ q ∧
    ‖w.1.1 - w.2.1‖ + ‖w.1.2 - w.2.2‖ ≤ τ}

public theorem isCompact_modulusRegion (q τ : ℝ) : IsCompact (modulusRegion q τ) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · simp only [modulusRegion, Set.ofPred_and]
    refine IsClosed.inter (isClosed_le (by fun_prop) continuous_const) ?_
    refine IsClosed.inter (isClosed_le (by fun_prop) continuous_const) ?_
    refine IsClosed.inter (isClosed_le (by fun_prop) continuous_const) ?_
    exact IsClosed.inter (isClosed_le (by fun_prop) continuous_const)
      (isClosed_le (by fun_prop) continuous_const)
  · refine (Metric.isBounded_closedBall (x := (0 : (Plane × Plane) × (Plane × Plane))) (r := q)).subset
      fun w hw => ?_
    obtain ⟨h1, h2, h3, h4, -⟩ := hw
    rw [mem_closedBall_zero_iff, Prod.norm_def, Prod.norm_def, Prod.norm_def]
    exact max_le (max_le h1 h2) (max_le h3 h4)

public instance (q τ : ℝ) : CompactSpace (modulusRegion q τ) :=
  isCompact_iff_compactSpace.1 (isCompact_modulusRegion q τ)

/-- The joint function `((f, g), w) ↦ |f(x,y) - g(x',y')|`. -/
public theorem continuous_diff (q τ : ℝ) :
    Continuous fun p : (KernelSlice × KernelSlice) × modulusRegion q τ =>
      |p.1.1 p.2.1.1 - p.1.2 p.2.1.2| := by
  have h1 : Continuous fun p : (KernelSlice × KernelSlice) × modulusRegion q τ =>
      p.1.1 p.2.1.1 :=
    ContinuousEval.continuous_eval.comp (f := fun p : (KernelSlice × KernelSlice) ×
      modulusRegion q τ => (p.1.1, p.2.1.1)) (by fun_prop)
  have h2 : Continuous fun p : (KernelSlice × KernelSlice) × modulusRegion q τ =>
      p.1.2 p.2.1.2 :=
    ContinuousEval.continuous_eval.comp (f := fun p : (KernelSlice × KernelSlice) ×
      modulusRegion q τ => (p.1.2, p.2.1.2)) (by fun_prop)
  exact (h1.sub h2).abs

/-- The differences on the region, as a continuous function of the pair `(f, g)`. -/
@[expose] public noncomputable def diffMap (q τ : ℝ) :
    C(KernelSlice × KernelSlice, C(modulusRegion q τ, ℝ)) :=
  ContinuousMap.curry ⟨_, continuous_diff q τ⟩

/-- The modulus `sup |f(x,y) - g(x',y')|` over the region. -/
@[expose] public noncomputable def modR (q τ : ℝ) (p : KernelSlice × KernelSlice) : ℝ :=
  ‖diffMap q τ p‖

public theorem continuous_modR (q τ : ℝ) : Continuous (modR q τ) :=
  continuous_norm.comp (diffMap q τ).continuous

public theorem modR_nonneg (q τ : ℝ) (p : KernelSlice × KernelSlice) : 0 ≤ modR q τ p :=
  norm_nonneg _

public theorem abs_sub_le_modR {q τ : ℝ} (f g : KernelSlice) {x y x' y' : Plane}
    (hx : ‖x‖ ≤ q) (hy : ‖y‖ ≤ q) (hx' : ‖x'‖ ≤ q) (hy' : ‖y'‖ ≤ q)
    (hτ : ‖x - x'‖ + ‖y - y'‖ ≤ τ) : |f (x, y) - g (x', y')| ≤ modR q τ (f, g) := by
  have h := ContinuousMap.norm_coe_le_norm (diffMap q τ (f, g))
    ⟨((x, y), (x', y')), hx, hy, hx', hy', hτ⟩
  rw [Real.norm_eq_abs] at h
  refine le_trans (le_of_eq ?_) h
  rw [diffMap, ContinuousMap.curry_apply]
  change |f (x, y) - g (x', y')| = |(|f (x, y) - g (x', y')|)|
  rw [abs_abs]

public theorem modR_le {q τ C : ℝ} (hC : 0 ≤ C) (f g : KernelSlice)
    (h : ∀ x y x' y' : Plane, ‖x‖ ≤ q → ‖y‖ ≤ q → ‖x'‖ ≤ q → ‖y'‖ ≤ q →
      ‖x - x'‖ + ‖y - y'‖ ≤ τ → |f (x, y) - g (x', y')| ≤ C) : modR q τ (f, g) ≤ C := by
  refine (ContinuousMap.norm_le _ hC).2 fun w => ?_
  obtain ⟨⟨⟨x, y⟩, ⟨x', y'⟩⟩, hx, hy, hx', hy', hτ⟩ := w
  rw [Real.norm_eq_abs, diffMap, ContinuousMap.curry_apply]
  change |(|f (x, y) - g (x', y')|)| ≤ C
  rw [abs_abs]
  exact h x y x' y' hx hy hx' hy' hτ

section Fatou

variable {Ω' : Type*} {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
  {μ : ∀ k, Measure (Ω k)} [∀ k, IsProbabilityMeasure (μ k)]
  [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']

/-- The truncation `x ↦ min(|x|^p, K)` as a bounded continuous function. -/
private noncomputable def truncPow (p : ℝ) (hp : 0 < p) (K : ℝ≥0) : ℝ →ᵇ ℝ≥0 :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x => min (‖x‖₊ ^ p) K, by
      refine Continuous.min ?_ continuous_const
      exact (NNReal.continuous_rpow_const hp.le).comp continuous_nnnorm⟩ K
    fun x y => by
      simp only [ContinuousMap.coe_mk]
      rw [NNReal.dist_eq]
      have hx := NNReal.coe_le_coe.2 (min_le_right (‖x‖₊ ^ p) K)
      have hy := NNReal.coe_le_coe.2 (min_le_right (‖y‖₊ ^ p) K)
      have hx0 : (0 : ℝ) ≤ (min (‖x‖₊ ^ p) K : ℝ≥0) := NNReal.coe_nonneg _
      have hy0 : (0 : ℝ) ≤ (min (‖y‖₊ ^ p) K : ℝ≥0) := NNReal.coe_nonneg _
      rw [abs_le]
      constructor <;> linarith

private theorem coe_eq_iSup_min (c : ℝ≥0) :
    (c : ℝ≥0∞) = ⨆ K : ℕ, ((min c (K : ℝ≥0) : ℝ≥0) : ℝ≥0∞) := by
  refine le_antisymm ?_ (iSup_le fun K => ENNReal.coe_le_coe.2 (min_le_left _ _))
  obtain ⟨K, hK⟩ := exists_nat_ge c
  exact le_iSup_of_le K (le_of_eq (by rw [min_eq_left hK]))

private theorem trunc_apply (p : ℝ) (hp : 0 < p) (K : ℝ≥0) (x : ℝ) :
    (truncPow p hp K x : ℝ≥0∞) = ((min (‖x‖₊ ^ p) K : ℝ≥0) : ℝ≥0∞) := rfl

private theorem measurable_trunc (p : ℝ) (hp : 0 < p) (K : ℝ≥0) :
    Measurable fun x : ℝ => (truncPow p hp K x : ℝ≥0∞) :=
  measurable_coe_nnreal_ennreal.comp (truncPow p hp K).continuous.measurable

private theorem lintegral_eq_iSup_trunc {Ω₀ : Type*} [MeasurableSpace Ω₀] (ν : Measure Ω₀)
    {p : ℝ} (hp : 0 < p) {Z : Ω₀ → ℝ} (hZ : AEMeasurable Z ν) :
    ∫⁻ ω, ‖Z ω‖ₑ ^ p ∂ν = ⨆ K : ℕ, ∫⁻ ω, (truncPow p hp K (Z ω) : ℝ≥0∞) ∂ν := by
  refine (lintegral_congr fun ω => ?_).trans
    (lintegral_iSup' (fun K => (measurable_trunc p hp K).comp_aemeasurable hZ)
    (Filter.Eventually.of_forall fun ω K L hKL => by
      simp only [trunc_apply]
      exact ENNReal.coe_le_coe.2 (min_le_min_left _ (by exact_mod_cast hKL))))
  simp only [trunc_apply]
  rw [enorm_eq_nnnorm, ← ENNReal.coe_rpow_of_nonneg _ hp.le]
  exact coe_eq_iSup_min _

private theorem trunc_le (p : ℝ) (hp : 0 < p) (K : ℝ≥0) (x : ℝ) :
    (truncPow p hp K x : ℝ≥0∞) ≤ ‖x‖ₑ ^ p := by
  rw [trunc_apply, enorm_eq_nnnorm, ← ENNReal.coe_rpow_of_nonneg _ hp.le]
  exact ENNReal.coe_le_coe.2 (min_le_left _ _)

/-- **Fatou's lemma for the convergence in law**, in the form used for Lemma 7.4. -/
public theorem eventually_lt_eLpNorm {X : ∀ k, Ω k → ℝ} {Y : Ω' → ℝ}
    (h : TendstoInDistribution X atTop Y μ μ') {p : ℝ} (hp : 1 ≤ p) {b : ℝ≥0∞}
    (hb : b < eLpNorm Y (ENNReal.ofReal p) μ') :
    ∀ᶠ k in atTop, b < eLpNorm (X k) (ENNReal.ofReal p) (μ k) := by
  have hp0 : 0 < p := by linarith
  have hpne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp0).ne'
  have hptop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hpr : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0.le
  have hY := h.aemeasurable_limit
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hpne hptop hY.aestronglyMeasurable, hpr,
    one_div, ENNReal.lt_rpow_inv_iff hp0, lintegral_eq_iSup_trunc μ' hp0 hY] at hb
  obtain ⟨K, hK⟩ := lt_iSup_iff.1 hb
  have hconv := ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.1 h.tendsto
    (truncPow p hp0 K)
  simp only [ProbabilityMeasure.coe_mk] at hconv
  rw [lintegral_map' (measurable_trunc p hp0 K).aemeasurable hY] at hconv
  filter_upwards [(hconv.eventually (lt_mem_nhds hK))] with k hk
  rw [lintegral_map' (measurable_trunc p hp0 K).aemeasurable (h.forall_aemeasurable k)] at hk
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hpne hptop
    (h.forall_aemeasurable k).aestronglyMeasurable, hpr, one_div, ENNReal.lt_rpow_inv_iff hp0]
  exact hk.trans_le (lintegral_mono fun ω => trunc_le p hp0 K _)

end Fatou

end KPZ.SHF.StrongLimitsProof
