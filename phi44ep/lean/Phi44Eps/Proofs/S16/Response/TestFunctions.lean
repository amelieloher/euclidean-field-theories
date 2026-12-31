module

public import Phi44Eps.Defs.P1b.FiniteDiffusion
public import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.UniformSpace.CompactConvergence

/-!
# The response depends measurably on the law

The response `inf_F (∫ (f - F)² dμ + κ⁻¹ ∫ |B ∂F|² dμ)` of a reversible diffusion is an infimum over an uncountable set of test functions `F`. There is one countable set of test functions which is dense for bounded
pointwise convergence of the functions and of their gradients (`exists_countable_test`). So for all laws `μ` at once the infimum is over this countable set, and the response for the laws `ν k` of a Markov kernel is a
measurable function of `k` (`measurable_diffusionResponse`). This is used for paper `paper/phi44eps.tex`, line 6205, where the response of the base `(ρ,h_ρ)` is integrated over `h_ρ`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ContDiff Matrix ENNReal Topology

namespace Phi44Eps.Proofs.ObsResponse

variable {X : Type*} [Fintype X] [DecidableEq X]

private theorem continuous_spinGradient (F : SpinTestFunction X) : Continuous (spinGradient F.1) :=
  continuous_pi fun x => ((F.2.1.of_le (by simp : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))).continuous_fderiv one_ne_zero).clm_apply continuous_const

/-- A test function with its gradient, as a continuous function. -/
private noncomputable def testMap (F : SpinTestFunction X) : C(X → ℝ, ℝ × (X → ℝ)) := ⟨fun φ => (F.1 φ, spinGradient F.1 φ), F.2.1.continuous.prodMk (continuous_spinGradient F)⟩

private theorem testMap_eq_zero {F : SpinTestFunction X} {φ : X → ℝ} (h : φ ∉ tsupport F.1) : testMap F φ = 0 := by
  refine Prod.ext (show F.1 φ = 0 from image_eq_zero_of_notMem_tsupport h) ?_
  funext x
  change fderiv ℝ F.1 φ _ = 0
  rw [fderiv_of_notMem_tsupport ℝ h]
  rfl

/-- **A countable set of test functions** which is dense for bounded pointwise convergence of the functions and their gradients. -/
theorem exists_countable_test (X : Type*) [Fintype X] [DecidableEq X] : ∃ D : Set (SpinTestFunction X), D.Countable ∧ ∀ F₀ : SpinTestFunction X, ∃ (F : ℕ → D) (C : ℝ),
    (∀ n φ, |(F n).1.1 φ| ≤ C ∧ ‖spinGradient (F n).1.1 φ‖ ≤ C) ∧
    ∀ φ, Tendsto (fun n => (F n).1.1 φ) atTop (𝓝 (F₀.1 φ)) ∧ Tendsto (fun n => spinGradient (F n).1.1 φ) atTop (𝓝 (spinGradient F₀.1 φ)) := by
  let S (m : ℕ) : Set C(X → ℝ, ℝ × (X → ℝ)) := {g | ∃ F : SpinTestFunction X, tsupport F.1 ⊆ Metric.closedBall 0 m ∧ testMap F = g}
  have hS (m : ℕ) (g : S m) : ∃ F : SpinTestFunction X, tsupport F.1 ⊆ Metric.closedBall 0 m ∧ testMap F = g.1 := g.2
  choose T hT hT' using hS
  choose A hA hA' using fun m => TopologicalSpace.exists_countable_dense (S m)
  refine ⟨⋃ m, T m '' A m, countable_iUnion fun m => (hA m).image _, fun F₀ => ?_⟩
  obtain ⟨r, hr⟩ := F₀.2.2.isCompact.isBounded.subset_closedBall 0
  obtain ⟨m, hm⟩ := exists_nat_ge r
  let g₀ : S m := ⟨testMap F₀, F₀, hr.trans (Metric.closedBall_subset_closedBall hm), rfl⟩
  obtain ⟨g, hg, hlim⟩ := mem_closure_iff_seq_limit.1 (hA' m g₀)
  have hlim' : Tendsto (fun n => (g n).1) atTop (𝓝 (testMap F₀)) := (continuous_subtype_val.tendsto g₀).comp hlim
  have hK : IsCompact (Metric.closedBall (0 : X → ℝ) m) := isCompact_closedBall _ _
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (testMap F₀).continuous.continuousOn
  have hu := ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.1 hlim' _ hK
  obtain ⟨N, hN⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.1 hu 1 one_pos)
  have hbound (n : ℕ) (φ : X → ℝ) : ‖testMap (T m (g (n + N))) φ‖ ≤ max (C + 1) 0 := by
    by_cases h : φ ∈ Metric.closedBall (0 : X → ℝ) m
    · refine le_max_of_le_left ?_
      have h1 := hN (n + N) (Nat.le_add_left _ _) φ h
      rw [← hT' m (g (n + N)), dist_comm, dist_eq_norm] at h1
      have h2 := norm_sub_norm_le (testMap (T m (g (n + N))) φ) (testMap F₀ φ)
      linarith [hC φ h]
    · rw [testMap_eq_zero fun h1 => h (hT m _ h1), norm_zero]
      exact le_max_right _ _
  have hpt (φ : X → ℝ) : Tendsto (fun n => testMap (T m (g (n + N))) φ) atTop (𝓝 (testMap F₀ φ)) := by
    simp only [hT']
    exact (((continuous_eval_const φ).tendsto (testMap F₀)).comp hlim').comp (tendsto_add_atTop_nat N)
  refine ⟨fun n => ⟨T m (g (n + N)), mem_iUnion.2 ⟨m, mem_image_of_mem _ (hg _)⟩⟩, max (C + 1) 0, fun n φ => ?_, fun φ => ?_⟩
  · exact ⟨(norm_fst_le _).trans (hbound n φ), (norm_snd_le _).trans (hbound n φ)⟩
  · exact ⟨(continuous_fst.tendsto _).comp (hpt φ), (continuous_snd.tendsto _).comp (hpt φ)⟩

/-- **The response is measurable in the law.** Here `f k` is an observable that may depend on `k`. -/
theorem measurable_diffusionResponse {E : Type*} [MeasurableSpace E] (B : Matrix X X ℝ) {κ : ℝ} (hκ : 0 < κ) {ν : Kernel E (X → ℝ)} [IsMarkovKernel ν] {f : E → (X → ℝ) → ℝ}
    (hf : Measurable (Function.uncurry f)) (hf₂ : ∀ k, MemLp (f k) 2 (ν k)) : Measurable fun k => diffusionResponse B (ν k) κ (f k) := by
  obtain ⟨D, hD, happ⟩ := exists_countable_test X
  have hDc : Countable D := hD.to_subtype
  let J (k : E) (F : SpinTestFunction X) : ℝ := (∫ φ, (f k φ - F.1 φ) ^ 2 ∂ν k) + κ⁻¹ * dirichletEnergy B (ν k) F.1
  have hJ0 (k : E) (F : SpinTestFunction X) : 0 ≤ J k F :=
    add_nonneg (integral_nonneg fun φ => sq_nonneg _) (mul_nonneg (inv_pos.2 hκ).le (integral_nonneg fun φ => Finset.sum_nonneg fun x _ => sq_nonneg _))
  have hbd (k : E) : BddBelow (range (J k)) := ⟨0, forall_mem_range.2 (hJ0 k)⟩
  have hbd' (k : E) : BddBelow (range fun d : D => J k d) := ⟨0, forall_mem_range.2 fun d => hJ0 k d⟩
  let q (v : X → ℝ) : ℝ := ∑ x, (B *ᵥ v) x ^ 2
  have hq : Continuous q := by
    simp only [q, Matrix.mulVec, dotProduct]
    fun_prop
  have hJm (F : SpinTestFunction X) : Measurable fun k => J k F := by
    have h1 : StronglyMeasurable (Function.uncurry fun (k : E) (φ : X → ℝ) => (f k φ - F.1 φ) ^ 2) := ((hf.sub (F.2.1.continuous.measurable.comp measurable_snd)).pow_const 2).stronglyMeasurable
    have h2 : StronglyMeasurable (Function.uncurry fun (_ : E) (φ : X → ℝ) => q (spinGradient F.1 φ)) := ((hq.comp (continuous_spinGradient F)).measurable.comp measurable_snd).stronglyMeasurable
    exact h1.integral_kernel_prod_right.measurable.add (h2.integral_kernel_prod_right.measurable.const_mul κ⁻¹)
  -- the functional is continuous for bounded pointwise convergence
  have hJc (k : E) (F₀ : SpinTestFunction X) : ∃ F : ℕ → D, Tendsto (fun n => J k (F n)) atTop (𝓝 (J k F₀)) := by
    obtain ⟨F, C, hC, hl⟩ := happ F₀
    refine ⟨F, Tendsto.add ?_ (Tendsto.const_mul _ ?_)⟩
    · refine tendsto_integral_of_dominated_convergence (fun φ => 2 * f k φ ^ 2 + 2 * C ^ 2) (fun n => ((hf₂ k).aestronglyMeasurable.sub (F n).1.2.1.continuous.aestronglyMeasurable).pow 2)
        (((hf₂ k).integrable_sq.const_mul 2).add (integrable_const _)) (fun n => .of_forall fun φ => ?_) (.of_forall fun φ => ((hl φ).1.const_sub _).pow 2)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have h1 : (F n).1.1 φ ^ 2 ≤ C ^ 2 := sq_le_sq' (abs_le.1 (hC n φ).1).1 (abs_le.1 (hC n φ).1).2
      nlinarith only [h1, sq_nonneg (f k φ + (F n).1.1 φ)]
    · obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : X → ℝ) C).exists_bound_of_continuousOn hq.continuousOn
      exact tendsto_integral_of_dominated_convergence (fun _ => K) (fun n => (hq.comp (continuous_spinGradient (F n).1)).aestronglyMeasurable) (integrable_const _)
        (fun n => .of_forall fun φ => hK _ (mem_closedBall_zero_iff.2 (hC n φ).2)) (.of_forall fun φ => (hq.tendsto _).comp (hl φ).2)
  have e (k : E) : diffusionResponse B (ν k) κ (f k) = ⨅ d : D, J k d := by
    obtain ⟨F₁, -⟩ := hJc k 0
    have hne : Nonempty D := ⟨F₁ 0⟩
    have hne' : Nonempty (SpinTestFunction X) := ⟨0⟩
    refine le_antisymm (le_ciInf fun d => ciInf_le (hbd k) d.1) (le_ciInf fun F₀ => ?_)
    obtain ⟨F, hF⟩ := hJc k F₀
    exact ge_of_tendsto' hF fun n => ciInf_le (hbd' k) (F n)
  simp only [e]
  exact Measurable.iInf fun d => hJm d

end Phi44Eps.Proofs.ObsResponse
