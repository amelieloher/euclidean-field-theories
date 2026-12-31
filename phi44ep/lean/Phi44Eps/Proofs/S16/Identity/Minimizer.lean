module

public import Phi44Eps.Defs.P1b.FiniteDiffusion
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Probability.Kernel.Defs
import Phi44Eps.Proofs.Foundations.Semigroup.Resolvent
import Phi44Eps.Proofs.S16.Response.TestFunctions
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# The slow part depends measurably on the law

Paper `paper/phi44eps.tex`, line 6303: the functions `U'_v`, `Y'_v` belong to the base `(ρ,h_ρ)`, so they are elements of an `L²` space that depends on `h_ρ`. Here they are given as functions of the pair `(h_ρ, η)`.
For the laws `ν k` of a Markov kernel and observables `f k` the resolvent `κ(κ - 𝓛)⁻¹ f k` and its gradient have versions which are measurable functions of `(k, φ)` (`exists_measurable_resolvent`). In a countable set
of test functions, dense for bounded pointwise convergence, take the first one whose value of the quadratic functional is within `4^{-j}` of the minimum. The errors are summable, so these functions converge almost
everywhere for every `k`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ContDiff Matrix ENNReal Topology InnerProductSpace

namespace Phi44Eps.Proofs.TwoScale

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- If the squared distances in `L²` are summable, the functions converge almost everywhere. -/
private theorem ae_tendsto_of_dist {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {u : ℕ → Lp E 2 μ} {w : Lp E 2 μ}
    (h : ∀ j, ‖u j - w‖ ^ 2 ≤ (1 / 4 : ℝ) ^ j) : ∀ᵐ x ∂μ, Tendsto (fun j => u j x) atTop (𝓝 (w x)) := by
  have h1 (j : ℕ) : ∫⁻ x, ENNReal.ofReal (‖(u j - w) x‖ ^ 2) ∂μ ≤ ENNReal.ofReal ((1 / 4 : ℝ) ^ j) := by
    have hi : Integrable (fun x => ‖(u j - w) x‖ ^ 2) μ := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).1 (Lp.memLp (u j - w))
    rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun x => sq_nonneg _)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq_of_le ?_ (h j))
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp only [real_inner_self_eq_norm_sq]
  have hm (j : ℕ) : AEMeasurable (fun x => ENNReal.ofReal (‖(u j - w) x‖ ^ 2)) μ := ((Lp.aestronglyMeasurable (u j - w)).norm.aemeasurable.pow_const 2).ennreal_ofReal
  have h2 : ∫⁻ x, ∑' j, ENNReal.ofReal (‖(u j - w) x‖ ^ 2) ∂μ ≠ ⊤ := by
    rw [lintegral_tsum hm]
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum h1)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) (summable_geometric_of_lt_one (by norm_num) (by norm_num))]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top' (AEMeasurable.tsum hm) h2, ae_all_iff.2 fun j => Lp.coeFn_sub (u j) w] with x hx hs
  have h3 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (ENNReal.tendsto_atTop_zero_of_tsum_ne_top hx.ne)
  simp only [Function.comp_def, ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_zero] at h3
  have h4 := h3.sqrt
  simp only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero, hs, Pi.sub_apply] at h4
  exact tendsto_iff_norm_sub_tendsto_zero.2 h4

/-- The second component `κ^{-1/2} B ∂F` of a test function in the graph. -/
private noncomputable def testFlux (B : Matrix X X ℝ) (κ : ℝ) (F : SpinTestFunction X) (φ : X → ℝ) : EuclideanSpace ℝ X := WithLp.toLp 2 ((√κ)⁻¹ • (B *ᵥ spinGradient F.1 φ))

private theorem continuous_spinGradient (F : SpinTestFunction X) : Continuous (spinGradient F.1) :=
  continuous_pi fun x => ((F.2.1.of_le (by simp : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))).continuous_fderiv one_ne_zero).clm_apply continuous_const

private theorem continuous_testFlux (B : Matrix X X ℝ) (κ : ℝ) (F : SpinTestFunction X) : Continuous (testFlux B κ F) :=
  (PiLp.continuous_toLp 2 _).comp ((Continuous.matrix_mulVec (A := fun _ => B) continuous_const (continuous_spinGradient F)).const_smul (√κ)⁻¹)

/-- The functional of the response. -/
private noncomputable def functional (B : Matrix X X ℝ) (κ : ℝ) (μ : Measure (X → ℝ)) (f : (X → ℝ) → ℝ) (F : SpinTestFunction X) : ℝ :=
  (∫ φ, (f φ - F.1 φ) ^ 2 ∂μ) + κ⁻¹ * dirichletEnergy B μ F.1

private theorem norm_sq_eq_integral {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (g : Lp E 2 μ) : ‖g‖ ^ 2 = ∫ φ, ‖g φ‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

/-- A test function whose functional is close to the minimum is close to the minimiser. -/
private theorem exists_pair (B : Matrix X X ℝ) {κ : ℝ} (hκ : 0 < κ) {μ : Measure (X → ℝ)} [IsFiniteMeasure μ] {f : (X → ℝ) → ℝ} (hf : MemLp f 2 μ) (F : SpinTestFunction X) :
    ∃ (u : Lp ℝ 2 μ) (w : Lp (EuclideanSpace ℝ X) 2 μ), u =ᵐ[μ] F.1 ∧ w =ᵐ[μ] testFlux B κ F ∧
      ‖u - ((formGraph B μ κ).starProjection (WithLp.toLp 2 (hf.toLp f, 0))).fst‖ ^ 2 + ‖w - ((formGraph B μ κ).starProjection (WithLp.toLp 2 (hf.toLp f, 0))).snd‖ ^ 2 =
        functional B κ μ f F - diffusionResponse B μ κ f := by
  have m1 : MemLp F.1 2 μ := F.2.1.continuous.memLp_of_hasCompactSupport F.2.2
  have hc : HasCompactSupport (testFlux B κ F) := by
    refine F.2.2.mono' fun φ hφ => ?_
    by_contra hn
    refine hφ ?_
    have h0 : spinGradient F.1 φ = 0 := by
      ext x
      simp [spinGradient, fderiv_of_notMem_tsupport ℝ hn]
    simp [testFlux, h0]
  have m2 : MemLp (testFlux B κ F) 2 μ := (continuous_testFlux B κ F).memLp_of_hasCompactSupport hc
  refine ⟨m1.toLp _, m2.toLp _, m1.coeFn_toLp, m2.coeFn_toLp, ?_⟩
  set z : GraphSpace μ := WithLp.toLp 2 (hf.toLp f, 0) with hz
  set q := (formGraph B μ κ).starProjection z with hqd
  let p : GraphSpace μ := WithLp.toLp 2 (m1.toLp _, m2.toLp _)
  have hp : p ∈ formGraph B μ κ := Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨F, m1.coeFn_toLp, m2.coeFn_toLp⟩)
  have hq : q ∈ formGraph B μ κ := Submodule.starProjection_apply_mem _ _
  have ho (w : GraphSpace μ) (hw : w ∈ formGraph B μ κ) : ⟪z - q, w⟫_ℝ = 0 := Submodule.starProjection_inner_eq_zero _ _ hw
  have h1 : ‖z - p‖ ^ 2 = functional B κ μ f F := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖hf.toLp f - m1.toLp _‖ ^ 2 + ‖0 - m2.toLp _‖ ^ 2 = _
    rw [zero_sub, norm_neg, norm_sq_eq_integral, norm_sq_eq_integral, functional, dirichletEnergy, ← integral_const_mul]
    congr 1
    · refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (hf.toLp f) (m1.toLp _), m1.coeFn_toLp, hf.coeFn_toLp] with φ h₃ h₄ h₅
      rw [h₃, Pi.sub_apply, h₄, h₅, Real.norm_eq_abs, sq_abs]
    · refine integral_congr_ae ?_
      filter_upwards [m2.coeFn_toLp] with φ h₃
      rw [h₃, testFlux, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow, inv_pow, Real.sq_sqrt hκ.le]
  have h2 : ‖z - q‖ ^ 2 = diffusionResponse B μ κ f := by
    have e : diffusionResponse B μ κ f = diffusionResponse B μ κ (hf.toLp f) := by
      refine iInf_congr fun G => ?_
      congr 1
      refine integral_congr_ae ?_
      filter_upwards [hf.coeFn_toLp] with φ h₃
      rw [h₃]
    rw [e, Semigroup.diffusionResponse_eq B hκ, ← real_inner_self_eq_norm_sq, inner_sub_right, ho q hq, sub_zero, WithLp.prod_inner_apply]
    change ⟪hf.toLp f - q.fst, hf.toLp f⟫_ℝ + ⟪0 - q.snd, 0⟫_ℝ = _
    rw [inner_zero_right, add_zero, real_inner_comm]
    rfl
  have h3 : ‖z - p‖ ^ 2 = ‖z - q‖ ^ 2 + ‖p - q‖ ^ 2 := by
    have e : z - p = (z - q) - (p - q) := by abel
    rw [e, norm_sub_sq_real, ho _ (Submodule.sub_mem _ hp hq)]
    ring
  rw [← h1, ← h2, h3, add_sub_cancel_left, WithLp.prod_norm_sq_eq_of_L2]
  rfl

/-- The functional is a measurable function of the law. -/
private theorem measurable_functional {E : Type*} [MeasurableSpace E] (B : Matrix X X ℝ) (κ : ℝ) {ν : Kernel E (X → ℝ)} [IsMarkovKernel ν] {f : E → (X → ℝ) → ℝ} (hf : Measurable (Function.uncurry f))
    (F : SpinTestFunction X) : Measurable fun k => functional B κ (ν k) (f k) F := by
  have hq : Continuous fun v : X → ℝ => ∑ x, (B *ᵥ v) x ^ 2 := by
    simp only [Matrix.mulVec, dotProduct]
    fun_prop
  have h1 : StronglyMeasurable (Function.uncurry fun (k : E) (φ : X → ℝ) => (f k φ - F.1 φ) ^ 2) := ((hf.sub (F.2.1.continuous.measurable.comp measurable_snd)).pow_const 2).stronglyMeasurable
  have h2 : StronglyMeasurable (Function.uncurry fun (_ : E) (φ : X → ℝ) => ∑ x, (B *ᵥ spinGradient F.1 φ) x ^ 2) := ((hq.comp (continuous_spinGradient F)).measurable.comp measurable_snd).stronglyMeasurable
  exact h1.integral_kernel_prod_right.measurable.add (h2.integral_kernel_prod_right.measurable.const_mul κ⁻¹)

/-- The functional is continuous for bounded pointwise convergence of the test functions and their gradients. -/
private theorem tendsto_functional (B : Matrix X X ℝ) (κ : ℝ) {μ : Measure (X → ℝ)} [IsFiniteMeasure μ] {f : (X → ℝ) → ℝ} (hf : MemLp f 2 μ) {F : ℕ → SpinTestFunction X} {F₀ : SpinTestFunction X} {C : ℝ}
    (hC : ∀ n φ, |(F n).1 φ| ≤ C ∧ ‖spinGradient (F n).1 φ‖ ≤ C)
    (hl : ∀ φ, Tendsto (fun n => (F n).1 φ) atTop (𝓝 (F₀.1 φ)) ∧ Tendsto (fun n => spinGradient (F n).1 φ) atTop (𝓝 (spinGradient F₀.1 φ))) :
    Tendsto (fun n => functional B κ μ f (F n)) atTop (𝓝 (functional B κ μ f F₀)) := by
  let q (v : X → ℝ) : ℝ := ∑ x, (B *ᵥ v) x ^ 2
  have hq : Continuous q := by
    simp only [q, Matrix.mulVec, dotProduct]
    fun_prop
  refine Tendsto.add ?_ (Tendsto.const_mul _ ?_)
  · refine tendsto_integral_of_dominated_convergence (fun φ => 2 * f φ ^ 2 + 2 * C ^ 2) (fun n => (hf.aestronglyMeasurable.sub (F n).2.1.continuous.aestronglyMeasurable).pow 2)
      ((hf.integrable_sq.const_mul 2).add (integrable_const _)) (fun n => .of_forall fun φ => ?_) (.of_forall fun φ => ((hl φ).1.const_sub _).pow 2)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h1 : (F n).1 φ ^ 2 ≤ C ^ 2 := sq_le_sq' (abs_le.1 (hC n φ).1).1 (abs_le.1 (hC n φ).1).2
    nlinarith only [h1, sq_nonneg (f φ + (F n).1 φ)]
  · obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : X → ℝ) C).exists_bound_of_continuousOn hq.continuousOn
    exact tendsto_integral_of_dominated_convergence (fun _ => K) (fun n => (hq.comp (continuous_spinGradient (F n))).aestronglyMeasurable) (integrable_const _)
      (fun n => .of_forall fun φ => hK _ (mem_closedBall_zero_iff.2 (hC n φ).2)) (.of_forall fun φ => (hq.tendsto _).comp (hl φ).2)

/-- **Measurable versions of the resolvent and its gradient.** -/
theorem exists_measurable_resolvent {E : Type*} [MeasurableSpace E] (B : Matrix X X ℝ) {κ : ℝ} (hκ : 0 < κ) {ν : Kernel E (X → ℝ)} [IsMarkovKernel ν] {f : E → (X → ℝ) → ℝ}
    (hf : Measurable (Function.uncurry f)) (hf₂ : ∀ k, MemLp (f k) 2 (ν k)) :
    ∃ (G : E × (X → ℝ) → ℝ) (W : E × (X → ℝ) → EuclideanSpace ℝ X), Measurable G ∧ Measurable W ∧ ∀ k,
      (fun φ => G (k, φ)) =ᵐ[ν k] ((formGraph B (ν k) κ).starProjection (WithLp.toLp 2 ((hf₂ k).toLp (f k), 0))).fst ∧
      (fun φ => W (k, φ)) =ᵐ[ν k] ((formGraph B (ν k) κ).starProjection (WithLp.toLp 2 ((hf₂ k).toLp (f k), 0))).snd := by
  classical
  obtain ⟨D, hD, happ⟩ := ObsResponse.exists_countable_test X
  have hne : D.Nonempty := by
    obtain ⟨F, -⟩ := happ 0
    exact ⟨_, (F 0).2⟩
  obtain ⟨e, he⟩ := hD.exists_eq_range hne
  -- a test function of the countable set which is close to the minimum
  have hex (j : ℕ) (k : E) : ∃ i, functional B κ (ν k) (f k) (e i) < diffusionResponse B (ν k) κ (f k) + (1 / 4 : ℝ) ^ j := by
    have hne' : Nonempty (SpinTestFunction X) := ⟨0⟩
    obtain ⟨F₀, hF₀⟩ := exists_lt_of_ciInf_lt (show (⨅ F, functional B κ (ν k) (f k) F) < diffusionResponse B (ν k) κ (f k) + (1 / 4 : ℝ) ^ j from lt_add_of_pos_right _ (by positivity))
    obtain ⟨F, C, hC, hl⟩ := happ F₀
    obtain ⟨n, hn⟩ := ((tendsto_functional B κ (hf₂ k) hC hl).eventually_lt_const hF₀).exists
    obtain ⟨i, hi⟩ : (F n).1 ∈ range e := he ▸ (F n).2
    exact ⟨i, hi ▸ hn⟩
  let n (j : ℕ) (k : E) : ℕ := Nat.find (hex j k)
  have hn (j : ℕ) : Measurable (n j) := measurable_find (hex j) fun i => measurableSet_lt (measurable_functional B κ hf (e i)) ((ObsResponse.measurable_diffusionResponse B hκ hf hf₂).add_const _)
  let g (j : ℕ) (p : E × (X → ℝ)) : ℝ := (e (n j p.1)).1 p.2
  let w (j : ℕ) (p : E × (X → ℝ)) : EuclideanSpace ℝ X := testFlux B κ (e (n j p.1)) p.2
  have hg (j : ℕ) : Measurable (g j) := by
    have h1 : Measurable fun p : ℕ × (X → ℝ) => (e p.1).1 p.2 := measurable_from_prod_countable_right fun i => (e i).2.1.continuous.measurable
    exact h1.comp (((hn j).comp measurable_fst).prodMk measurable_snd)
  have hw (j : ℕ) : Measurable (w j) := by
    have h1 : Measurable fun p : ℕ × (X → ℝ) => testFlux B κ (e p.1) p.2 := measurable_from_prod_countable_right fun i => (continuous_testFlux B κ (e i)).measurable
    exact h1.comp (((hn j).comp measurable_fst).prodMk measurable_snd)
  refine ⟨fun p => limUnder atTop fun j => g j p, fun p => limUnder atTop fun j => w j p, (StronglyMeasurable.limUnder fun j => (hg j).stronglyMeasurable).measurable,
    (StronglyMeasurable.limUnder fun j => (hw j).stronglyMeasurable).measurable, fun k => ?_⟩
  choose u v hu hv huv using fun j => exists_pair B hκ (hf₂ k) (e (n j k))
  have hle (j : ℕ) := (huv j).trans_le (sub_le_iff_le_add'.2 (Nat.find_spec (hex j k)).le)
  constructor
  · filter_upwards [ae_tendsto_of_dist fun j => (le_add_of_nonneg_right (sq_nonneg _)).trans (hle j), ae_all_iff.2 hu] with φ h1 h2
    simp only [h2] at h1
    exact h1.limUnder_eq
  · filter_upwards [ae_tendsto_of_dist fun j => (le_add_of_nonneg_left (sq_nonneg _)).trans (hle j), ae_all_iff.2 hv] with φ h1 h2
    simp only [h2] at h1
    exact h1.limUnder_eq

end Phi44Eps.Proofs.TwoScale
