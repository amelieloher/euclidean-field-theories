module

public import SigmaModel.Proofs.Point.DifferenceGraph.Frame
public import SigmaModel.Proofs.Field.Dual.Conditional
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Integral.Prod

/-! Synthesis of closed-gradient candidates from finitely many L² rotation
derivatives, with the Parseval bound of L7431–L7435. -/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace SigmaModel.DifferenceGraph

open Bg

noncomputable section

variable {ι : Type*} [MeasurableSpace ι] [MeasurableSingletonClass ι] [Countable ι]
  {n : ℕ} {μ : Measure (Config ι n)} [IsFiniteMeasure μ]

/-- Reconstruct the vector at each site in the prescribed finite set. -/
def synthField (N : Finset ι) (a : N → RotPlane n → FunL2 μ)
    (z : Config ι n × ι) : EuclideanSpace ℂ (Fin n) := by
  classical
  exact if h : z.2 ∈ N then synth (z.1 z.2) (fun τ => a ⟨z.2, h⟩ τ z.1) else 0

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] [Countable ι] [IsFiniteMeasure μ] in
theorem synthField_in (N : Finset ι) (a : N → RotPlane n → FunL2 μ)
    (q : Config ι n) (y : N) :
    synthField N a (q, y.val) = synth (q y) (fun τ => a y τ q) := by
  simp [synthField, y.property]

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] [Countable ι] [IsFiniteMeasure μ] in
theorem synthField_out (N : Finset ι) (a : N → RotPlane n → FunL2 μ)
    (q : Config ι n) (y : ι) (hy : y ∉ N) : synthField N a (q, y) = 0 := by
  simp [synthField, hy]

omit [IsFiniteMeasure μ] in
private theorem measurable_synthField (N : Finset ι) (a : N → RotPlane n → FunL2 μ) :
    Measurable (synthField N a) := by
  classical
  apply measurable_from_prod_countable_left
  intro y
  by_cases hy : y ∈ N
  · simp only [synthField, hy, dite_true, synth]
    apply (PiLp.continuous_toLp 2 _).measurable.comp
    apply Measurable.of_eval
    intro i
    apply Finset.measurable_sum
    intro τ _
    apply Measurable.mul _ (Lp.stronglyMeasurable (a ⟨y, hy⟩ τ)).measurable
    exact (Complex.continuous_ofReal.comp
      ((PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) i).comp
        ((planeGenerator τ).continuous.comp
          (continuous_subtype_val.comp (continuous_apply y))))).measurable
  · simp only [synthField, hy, dite_false]
    exact measurable_const

omit [IsFiniteMeasure μ] in
private theorem synthField_slice_integrable (N : Finset ι) (a : N → RotPlane n → FunL2 μ)
    (y : ι) : Integrable (fun q => ‖synthField N a (q, y)‖ ^ 2) μ := by
  classical
  by_cases hy : y ∈ N
  · have hsum : Integrable (fun q => ∑ τ, ‖a ⟨y, hy⟩ τ q‖ ^ 2) μ :=
      integrable_finsetSum _ fun τ _ => (Lp.memLp (a ⟨y, hy⟩ τ)).integrable_norm_pow
        (by norm_num)
    refine hsum.mono' ?_ (.of_forall fun q => ?_)
    · have hm := (measurable_synthField N a).comp
        (measurable_id.prodMk measurable_const : Measurable fun q : Config ι n => (q, y))
      exact (hm.norm.pow_const _).aestronglyMeasurable
    · rw [synthField_in N a q ⟨y, hy⟩, Real.norm_of_nonneg (sq_nonneg _)]
      exact synth_bound (q y) _
  · simp only [synthField_out N a _ y hy, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0)]
    exact integrable_zero _ _ _

private theorem synthField_memLp (N : Finset ι) (a : N → RotPlane n → FunL2 μ) :
    MemLp (synthField N a) 2 (μ.prod Measure.count) := by
  classical
  have hm := measurable_synthField N a
  apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr
  apply (integrable_prod_iff' (hm.norm.pow_const 2).aestronglyMeasurable).mpr
  refine ⟨.of_forall (synthField_slice_integrable N a), ?_⟩
  apply integrable_count_iff.mpr
  apply summable_of_ne_finset_zero (s := N)
  intro y hy
  simp [synthField_out N a _ y hy]

/-- The one-form class reconstructed from square-integrable rotation derivatives. -/
def synthClass (N : Finset ι) (a : N → RotPlane n → FunL2 μ) : FormL2 μ :=
  (synthField_memLp N a).toLp _

theorem synthClass_ae (N : Finset ι) (a : N → RotPlane n → FunL2 μ) :
    synthClass N a =ᵐ[μ.prod Measure.count] synthField N a :=
  (synthField_memLp N a).coeFn_toLp

/-- Synthesis does not increase the sum of the squared rotation norms. -/
theorem synthClass_bound (N : Finset ι) (a : N → RotPlane n → FunL2 μ) :
    ‖synthClass N a‖ ^ 2 ≤ ∑ y : N, ∑ τ, ‖a y τ‖ ^ 2 := by
  classical
  rw [PointDual.lp_norm_sq_eq_integral _ (synthClass_ae N a)]
  have hi := (memLp_two_iff_integrable_sq_norm (synthField_memLp N a).aestronglyMeasurable).mp
    (synthField_memLp N a)
  rw [integral_prod_symm _ hi, integral_countable hi.integral_prod_right]
  simp only [measureReal_def, Measure.count_singleton, ENNReal.toReal_one, one_smul]
  rw [tsum_eq_sum (s := N) (fun y hy => by simp [synthField_out N a _ y hy])]
  rw [← Finset.sum_attach N]
  apply Finset.sum_le_sum
  intro y _
  simp_rw [PointDual.lp_norm_sq_eq_integral (a y _) (EventuallyEq.rfl), ← integral_finsetSum _
    (fun τ _ => (Lp.memLp (a y τ)).integrable_norm_pow (by norm_num))]
  apply integral_mono (synthField_slice_integrable N a y)
    (integrable_finsetSum _ fun τ _ => (Lp.memLp (a y τ)).integrable_norm_pow (by norm_num))
  intro q
  change ‖synthField N a (q, y.val)‖ ^ 2 ≤ ∑ τ, ‖a y τ q‖ ^ 2
  rw [synthField_in]
  exact synth_bound _ _

theorem synthClass_sub (N : Finset ι) (a b : N → RotPlane n → FunL2 μ) :
    synthClass N (fun y τ => a y τ - b y τ) = synthClass N a - synthClass N b := by
  classical
  apply Lp.ext
  have hf : ∀ᵐ q ∂μ, ∀ y : N, ∀ τ, (a y τ - b y τ) q = a y τ q - b y τ q := by
    rw [ae_all_iff]
    intro y
    rw [ae_all_iff]
    intro τ
    exact Lp.coeFn_sub _ _
  filter_upwards [synthClass_ae N (fun y τ => a y τ - b y τ), synthClass_ae N a,
    synthClass_ae N b, Lp.coeFn_sub (synthClass N a) (synthClass N b),
    (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := Measure.count)).ae hf]
      with z h₁ h₂ h₃ h₄ hz
  rw [h₁, h₄, Pi.sub_apply, h₂, h₃]
  by_cases hy : z.2 ∈ N
  · simp only [synthField, hy, dite_true]
    ext i
    simp only [synth, WithLp.ofLp_toLp, PiLp.sub_apply]
    change (∑ τ, (planeGenerator τ (z.1 z.2) i : ℂ) *
      (a ⟨z.2, hy⟩ τ - b ⟨z.2, hy⟩ τ) z.1) = _
    simp_rw [hz, mul_sub, Finset.sum_sub_distrib]
  · simp [synthField, hy]

theorem synthClass_tendsto {α : Type*} {l : Filter α} (N : Finset ι)
    (a : α → N → RotPlane n → FunL2 μ) (b : N → RotPlane n → FunL2 μ)
    (h : ∀ y τ, Tendsto (fun k => a k y τ) l (𝓝 (b y τ))) :
    Tendsto (fun k => synthClass N (a k)) l (𝓝 (synthClass N b)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hsum : Tendsto (fun k => ∑ y : N, ∑ τ, ‖a k y τ - b y τ‖ ^ 2) l (𝓝 0) := by
    have ht (y : N) (τ : RotPlane n) :
        Tendsto (fun k => ‖a k y τ - b y τ‖ ^ 2) l (𝓝 0) := by
      simpa using ((h y τ).sub (tendsto_const_nhds (x := b y τ))).norm.pow 2
    simpa using tendsto_finsetSum Finset.univ fun y _ =>
      tendsto_finsetSum Finset.univ fun τ _ => ht y τ
  filter_upwards [hsum.eventually (gt_mem_nhds (show 0 < ε ^ 2 by positivity))] with k hk
  rw [dist_eq_norm, ← synthClass_sub]
  have hle := synthClass_bound N (fun y τ => a k y τ - b y τ)
  exact lt_of_pow_lt_pow_left₀ 2 hε.le (hle.trans_lt hk)

end

end SigmaModel.DifferenceGraph
