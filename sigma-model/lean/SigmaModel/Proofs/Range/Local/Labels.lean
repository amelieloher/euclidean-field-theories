module

public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Fields on finitely many labels from functions of finitely many spins

The ambient fields of a form in the spins of a finite region are functions `Ψ_s(u(r(ω)))` of a label
`s` and of the restriction `r(ω)`. If the marginal law of `r` is dominated by `ν`, convergence in
`L²(ν)` gives convergence of these fields. This passes from the conditional law to the ambient law.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace SigmaModel.RangeLocal

variable {Ω X S : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace S]
  [MeasurableSingletonClass S] [Countable S] {μ : Measure Ω} [SFinite μ] {ν : Measure X} {r : Ω → X} {c : ℝ≥0∞}
  {A E : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A] [NormedAddCommGroup E] [NormedSpace ℂ E]

omit [SFinite μ] [NormedSpace ℂ A] in
/-- A function of the restriction is bounded in `L²` by the dominating law. -/
theorem restrict_bound (hr : Measurable r) (h : μ.map r ≤ c • ν) {u : X → A}
    (hu : AEStronglyMeasurable u ν) :
    AEStronglyMeasurable (fun ω => u (r ω)) μ ∧
      eLpNorm (fun ω => u (r ω)) 2 μ ≤ c ^ (1 / 2 : ℝ) * eLpNorm u 2 ν := by
  have h1 : AEStronglyMeasurable u (μ.map r) := hu.mono_ac (Measure.absolutelyContinuous_of_le_smul h)
  refine ⟨h1.comp_measurable hr, ?_⟩
  have h2 : eLpNorm (fun ω => u (r ω)) 2 μ = eLpNorm u 2 (μ.map r) :=
    (eLpNorm_map_measure h1 hr.aemeasurable).symm
  rw [h2]
  refine (eLpNorm_mono_measure u h).trans (le_of_eq ?_)
  rw [eLpNorm_smul_measure_of_ne_top (by norm_num) _ _ hu]
  simp

omit [NormedSpace ℂ E] in
/-- The field on a single label. -/
theorem single_label (s : S) {f : Ω → E} (hf : AEStronglyMeasurable f μ) :
    AEStronglyMeasurable ((Prod.snd ⁻¹' {s}).indicator fun z : Ω × S => f z.1)
        (μ.prod Measure.count) ∧
      eLpNorm ((Prod.snd ⁻¹' {s}).indicator fun z : Ω × S => f z.1) 2 (μ.prod Measure.count) =
        eLpNorm f 2 μ := by
  have h1 : AEStronglyMeasurable (fun z : Ω × S => f z.1) (μ.prod Measure.count) :=
    hf.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  have h2 : MeasurableSet (Prod.snd ⁻¹' {s} : Set (Ω × S)) := measurable_snd (measurableSet_singleton s)
  refine ⟨h1.indicator h2, ?_⟩
  rw [eLpNorm_indicator_eq_eLpNorm_restrict h2]
  have h3 : (μ.prod (Measure.count : Measure S)).restrict (Prod.snd ⁻¹' {s}) = μ.prod (Measure.dirac s) := by
    rw [← Set.univ_prod, ← Measure.prod_restrict, Measure.restrict_univ, Measure.restrict_singleton]
    simp
  have h4 : AEStronglyMeasurable (fun z : Ω × S => f z.1) (μ.map fun ω => (ω, s)) := by
    rw [← Measure.prod_dirac]
    exact hf.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  rw [h3, Measure.prod_dirac, eLpNorm_map_measure h4 (by fun_prop)]
  rfl

/-- Fields on finitely many labels are bounded in `L²` by the dominating law. -/
theorem labels_bound (hr : Measurable r) (h : μ.map r ≤ c • ν) (K : Finset S) (Ψ : S → A →L[ℂ] E)
    (hK : ∀ s ∉ K, Ψ s = 0) {u : X → A} (hu : AEStronglyMeasurable u ν) :
    AEStronglyMeasurable (fun z : Ω × S => Ψ z.2 (u (r z.1))) (μ.prod Measure.count) ∧
      eLpNorm (fun z : Ω × S => Ψ z.2 (u (r z.1))) 2 (μ.prod Measure.count) ≤
        (∑ s ∈ K, ENNReal.ofReal ‖Ψ s‖) * c ^ (1 / 2 : ℝ) * eLpNorm u 2 ν := by
  classical
  obtain ⟨h1, h2⟩ := restrict_bound hr h hu
  have h3 (s : S) : AEStronglyMeasurable (fun ω => Ψ s (u (r ω))) μ :=
    (Ψ s).continuous.comp_aestronglyMeasurable h1
  have he : (fun z : Ω × S => Ψ z.2 (u (r z.1))) =
      ∑ s ∈ K, (Prod.snd ⁻¹' {s}).indicator fun z : Ω × S => Ψ s (u (r z.1)) := by
    funext z
    rw [Finset.sum_apply]
    have h4 (s : S) : (Prod.snd ⁻¹' {s}).indicator (fun z : Ω × S => Ψ s (u (r z.1))) z =
        if s = z.2 then Ψ s (u (r z.1)) else 0 := by
      simp [Set.indicator_apply, eq_comm]
    simp_rw [h4, Finset.sum_ite_eq']
    split_ifs with hz
    · rfl
    · rw [hK _ hz]; rfl
  rw [he]
  refine ⟨Finset.aestronglyMeasurable_sum _ fun s _ => (single_label s (h3 s)).1,
    (eLpNorm_sum_le (by norm_num)).trans ?_⟩
  rw [mul_assoc, Finset.sum_mul]
  refine Finset.sum_le_sum fun s _ => ?_
  rw [(single_label s (h3 s)).2]
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (h3 s) (.of_forall fun ω => (Ψ s).le_opNorm _) 2).trans ?_
  gcongr

/-- `L²(ν)` convergence gives convergence of the fields on labels. -/
theorem labels_tendsto (hr : Measurable r) (hc : c ≠ ∞) (h : μ.map r ≤ c • ν) (K : Finset S)
    (Ψ : S → A →L[ℂ] E) (hK : ∀ s ∉ K, Ψ s = 0) {u : ℕ → X → A} {v : X → A}
    (hu : ∀ k, MemLp (u k) 2 ν) (hv : MemLp v 2 ν)
    (hl : Tendsto (fun k => eLpNorm (fun x => u k x - v x) 2 ν) atTop (𝓝 0)) :
    ∃ (G : ℕ → Lp E 2 (μ.prod (Measure.count : Measure S))) (g : Lp E 2 (μ.prod (Measure.count : Measure S))),
      (∀ k, G k =ᵐ[μ.prod Measure.count] fun z => Ψ z.2 (u k (r z.1))) ∧
      g =ᵐ[μ.prod Measure.count] (fun z => Ψ z.2 (v (r z.1))) ∧ Tendsto G atTop (𝓝 g) := by
  have hC : (∑ s ∈ K, ENNReal.ofReal ‖Ψ s‖) * c ^ (1 / 2 : ℝ) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.sum_ne_top.2 fun _ _ => ENNReal.ofReal_ne_top)
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hc)
  have hm {f : X → A} (hf : MemLp f 2 ν) :
      MemLp (fun z : Ω × S => Ψ z.2 (f (r z.1))) 2 (μ.prod Measure.count) :=
    (labels_bound hr h K Ψ hK hf.aestronglyMeasurable).2.trans_lt (ENNReal.mul_lt_top hC.lt_top hf)
  refine ⟨fun k => (hm (hu k)).toLp _, (hm hv).toLp _, fun k => (hm (hu k)).coeFn_toLp,
    (hm hv).coeFn_toLp, ?_⟩
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'']
  have hz : Tendsto (fun k => (∑ s ∈ K, ENNReal.ofReal ‖Ψ s‖) * c ^ (1 / 2 : ℝ) *
      eLpNorm (fun x => u k x - v x) 2 ν) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul hl (Or.inr hC)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hz (fun _ => zero_le) fun k => ?_
  have h1 := (labels_bound hr h K Ψ hK ((hu k).sub hv).aestronglyMeasurable).2
  refine le_trans (le_of_eq ?_) h1
  congr 1
  funext z
  simp [map_sub]

omit [SFinite μ] in
/-- `L²(ν)` convergence gives convergence of functions of the restriction. -/
theorem restrict_tendsto (hr : Measurable r) (hc : c ≠ ∞) (h : μ.map r ≤ c • ν)
    (Ψ : A →L[ℂ] E) {u : ℕ → X → A} {v : X → A}
    (hu : ∀ k, MemLp (u k) 2 ν) (hv : MemLp v 2 ν)
    (hl : Tendsto (fun k => eLpNorm (fun x => u k x - v x) 2 ν) atTop (𝓝 0)) :
    ∃ (G : ℕ → Lp E 2 μ) (g : Lp E 2 μ), (∀ k, G k =ᵐ[μ] fun ω => Ψ (u k (r ω))) ∧
      g =ᵐ[μ] (fun ω => Ψ (v (r ω))) ∧ Tendsto G atTop (𝓝 g) := by
  have hC : ENNReal.ofReal ‖Ψ‖ * c ^ (1 / 2 : ℝ) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hc)
  have hb {f : X → A} (hf : AEStronglyMeasurable f ν) : eLpNorm (fun ω => Ψ (f (r ω))) 2 μ ≤
      ENNReal.ofReal ‖Ψ‖ * c ^ (1 / 2 : ℝ) * eLpNorm f 2 ν := by
    obtain ⟨h1, h2⟩ := restrict_bound hr h hf
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (Ψ.continuous.comp_aestronglyMeasurable h1)
      (.of_forall fun ω => Ψ.le_opNorm _) 2).trans ?_
    rw [mul_assoc]
    gcongr
  have hm {f : X → A} (hf : MemLp f 2 ν) : MemLp (fun ω => Ψ (f (r ω))) 2 μ :=
    (hb hf.aestronglyMeasurable).trans_lt (ENNReal.mul_lt_top hC.lt_top hf)
  refine ⟨fun k => (hm (hu k)).toLp _, (hm hv).toLp _, fun k => (hm (hu k)).coeFn_toLp,
    (hm hv).coeFn_toLp, ?_⟩
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'']
  have hz : Tendsto (fun k => ENNReal.ofReal ‖Ψ‖ * c ^ (1 / 2 : ℝ) *
      eLpNorm (fun x => u k x - v x) 2 ν) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul hl (Or.inr hC)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hz (fun _ => zero_le) fun k => ?_
  refine le_trans (le_of_eq ?_) (hb ((hu k).sub hv).aestronglyMeasurable)
  congr 1
  funext z
  simp [map_sub]

end SigmaModel.RangeLocal
