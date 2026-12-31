module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Phi44Eps.Proofs.Foundations.SmoothNoise.Isonormal

/-!
# The closed span of a Gaussian process, as a graph over a Hilbert space

Let `X_i` be a centred Gaussian process on `Ω` with the covariance `⟪κ_i, κ_j⟫`, `κ_i ∈ H`. The closed span
`Γ ⊂ H × L²(Ω)` of the pairs `(κ_i, X_i)` is the graph of a linear isometry. Every second component
is a centred Gaussian variable. No other probability space is needed, and the limits in `H` have a second component.
-/

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal InnerProductSpace

namespace Phi44Eps.Proofs.SmoothNoise

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ι : Type*}

/-- The closed span of the pairs `(κ_i, X_i)`. -/
public noncomputable def graph (κ : ι → H) (X : ι → Lp ℝ 2 P) : Submodule ℝ (H × Lp ℝ 2 P) :=
  (Submodule.span ℝ (Set.range fun i => (κ i, X i))).topologicalClosure

public theorem mem_graph (κ : ι → H) (X : ι → Lp ℝ 2 P) (i : ι) : (κ i, X i) ∈ graph κ X :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨i, rfl⟩)

private theorem mem_closure_of_mem_graph {κ : ι → H} {X : ι → Lp ℝ 2 P} {u : H × Lp ℝ 2 P} (hu : u ∈ graph κ X) :
    u ∈ closure (Submodule.span ℝ (Set.range fun i => (κ i, X i)) : Set (H × Lp ℝ 2 P)) := by
  rwa [graph, ← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hu

private theorem isClosed_graph (κ : ι → H) (X : ι → Lp ℝ 2 P) : IsClosed (graph κ X : Set (H × Lp ℝ 2 P)) :=
  Submodule.isClosed_topologicalClosure _

private theorem inner_eq_of_mem_span {κ : ι → H} {X : ι → Lp ℝ 2 P} (h : ∀ i j, ⟪X i, X j⟫_ℝ = ⟪κ i, κ j⟫_ℝ)
    {u v : H × Lp ℝ 2 P} (hu : u ∈ Submodule.span ℝ (Set.range fun i => (κ i, X i)))
    (hv : v ∈ Submodule.span ℝ (Set.range fun i => (κ i, X i))) : ⟪u.2, v.2⟫_ℝ = ⟪u.1, v.1⟫_ℝ := by
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    induction hv using Submodule.span_induction with
    | mem y hy => obtain ⟨j, rfl⟩ := hy; exact h i j
    | zero => simp
    | add x y _ _ hx hy => simp only [Prod.fst_add, Prod.snd_add, inner_add_right, hx, hy]
    | smul c x _ hx => simp only [Prod.smul_fst, Prod.smul_snd, real_inner_smul_right, hx]
  | zero => simp
  | add x y _ _ hx hy => simp only [Prod.fst_add, Prod.snd_add, inner_add_left, hx, hy]
  | smul c x _ hx => simp only [Prod.smul_fst, Prod.smul_snd, real_inner_smul_left, hx]

/-- The two components have the same norm. -/
public theorem norm_eq_of_mem_graph {κ : ι → H} {X : ι → Lp ℝ 2 P} (h : ∀ i j, ⟪X i, X j⟫_ℝ = ⟪κ i, κ j⟫_ℝ)
    {u : H × Lp ℝ 2 P} (hu : u ∈ graph κ X) : ‖u.2‖ = ‖u.1‖ := by
  have hc : IsClosed {u : H × Lp ℝ 2 P | ‖u.2‖ = ‖u.1‖} :=
    isClosed_eq continuous_snd.norm continuous_fst.norm
  suffices hs : (Submodule.span ℝ (Set.range fun i => (κ i, X i)) : Set (H × Lp ℝ 2 P)) ⊆ {u | ‖u.2‖ = ‖u.1‖} from
    closure_minimal hs hc (mem_closure_of_mem_graph hu)
  intro v hv
  rw [SetLike.mem_coe] at hv
  have e : ‖v.2‖ ^ 2 = ‖v.1‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq v.2, ← real_inner_self_eq_norm_sq v.1]
    exact inner_eq_of_mem_span h hv hv
  change ‖v.2‖ = ‖v.1‖
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 e

/-- A limit of first components has a second component. -/
public theorem exists_mem_graph_of_tendsto {κ : ι → H} {X : ι → Lp ℝ 2 P}
    (h : ∀ i j, ⟪X i, X j⟫_ℝ = ⟪κ i, κ j⟫_ℝ) {u : ℕ → H × Lp ℝ 2 P} (hu : ∀ n, u n ∈ graph κ X) {a : H}
    (ha : Tendsto (fun n => (u n).1) atTop (𝓝 a)) : ∃ x, (a, x) ∈ graph κ X := by
  have hd (m n : ℕ) : dist (u m).2 (u n).2 = dist (u m).1 (u n).1 := by
    have e := norm_eq_of_mem_graph h ((graph κ X).sub_mem (hu m) (hu n))
    rw [Prod.snd_sub, Prod.fst_sub] at e
    rw [dist_eq_norm, dist_eq_norm, e]
  have hC : CauchySeq fun n => (u n).2 := by
    refine Metric.cauchySeq_iff.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 ha.cauchySeq ε hε
    exact ⟨N, fun m hm n hn => (hd m n).trans_lt (hN m hm n hn)⟩
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hC
  exact ⟨x, (isClosed_graph κ X).mem_of_tendsto (ha.prodMk_nhds hx)
    (Eventually.of_forall hu)⟩

variable [IsProbabilityMeasure P]

private theorem continuous_integral_l2_real : Continuous (fun f : Lp ℝ 2 P => ∫ ω, f ω ∂P) := by
  simpa only [L2.inner_indicatorConstLp_one, Measure.restrict_univ] using
    (continuous_const.inner continuous_id : Continuous (fun f : Lp ℝ 2 P =>
        ⟪indicatorConstLp 2 MeasurableSet.univ (measure_ne_top P _) (1 : ℝ), f⟫_ℝ))

/-- The variables of the closed span are Gaussian and centred. -/
public theorem gaussian_of_mem_graph {κ : ι → H} {X : ι → Lp ℝ 2 P}
    (hG : IsGaussianProcess (fun i ω => X i ω) P) (h0 : ∀ i, ∫ ω, X i ω ∂P = 0)
    {u : H × Lp ℝ 2 P} (hu : u ∈ graph κ X) : HasGaussianLaw (u.2 : Ω → ℝ) P ∧ ∫ ω, u.2 ω ∂P = 0 := by
  classical
  have hspan (v : H × Lp ℝ 2 P) (hv : v ∈ Submodule.span ℝ (Set.range fun i => (κ i, X i))) :
      HasGaussianLaw (v.2 : Ω → ℝ) P ∧ ∫ ω, v.2 ω ∂P = 0 := by
    obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hv
    have e : (c.sum fun i a => a • (κ i, X i)).2 = ∑ i ∈ c.support, c i • X i := by
      rw [Finsupp.sum, Prod.snd_sum]
      rfl
    have hae : (⇑(∑ i ∈ c.support, c i • X i) : Ω → ℝ) =ᵐ[P] fun ω => ∑ i ∈ c.support, c i • X i ω := by
      refine (Lp.coeFn_finsetSum _ _).trans ?_
      have := (ae_ball_iff c.support.countable_toSet).2 fun i _ => Lp.coeFn_smul (c i) (X i)
      filter_upwards [this] with ω hω
      rw [Finset.sum_apply]
      exact Finset.sum_congr rfl fun i hi => hω i hi
    rw [e]
    refine ⟨((hG.smul c).hasGaussianLaw_fun_sum (I := c.support)).congr hae.symm, ?_⟩
    rw [integral_congr_ae hae, integral_finsetSum (f := fun i ω => c i • X i ω) _ fun i _ =>
      ((Lp.memLp (X i)).integrable one_le_two).smul (c i)]
    exact Finset.sum_eq_zero fun i _ => by rw [integral_smul, h0, smul_zero]
  obtain ⟨v, hv, hlim⟩ := mem_closure_iff_seq_limit.1 (mem_closure_of_mem_graph hu)
  have h2 : Tendsto (fun n => (v n).2) atTop (𝓝 u.2) := (continuous_snd.tendsto _).comp hlim
  refine ⟨hasGaussianLaw_of_tendsto_l2 (fun n => (hspan _ (hv n)).1) h2, ?_⟩
  refine tendsto_nhds_unique ((continuous_integral_l2_real.tendsto _).comp h2) ?_
  simp only [Function.comp_def, (hspan _ (hv _)).2, tendsto_const_nhds]

/-- The moment of the order `n` of the standard Gaussian law. -/
public noncomputable def gaussianMoment (n : ℕ) : ℝ≥0∞ := ∫⁻ x, ‖x‖ₑ ^ n ∂gaussianReal 0 1

public theorem gaussianMoment_ne_top (n : ℕ) : gaussianMoment n ≠ ⊤ := by
  have h := (memLp_id_gaussianReal (μ := 0) (v := 1) (n : NNReal)).eLpNorm_lt_top
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [gaussianMoment]
  · have h' := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top (by exact_mod_cast hn.ne') (by simp) h
    simpa [gaussianMoment] using h'.ne

/-- The moments of the variables of the closed span. -/
public theorem lintegral_pow_of_mem_graph {κ : ι → H} {X : ι → Lp ℝ 2 P}
    (h : ∀ i j, ⟪X i, X j⟫_ℝ = ⟪κ i, κ j⟫_ℝ)
    (hG : IsGaussianProcess (fun i ω => X i ω) P) (h0 : ∀ i, ∫ ω, X i ω ∂P = 0)
    {u : H × Lp ℝ 2 P} (hu : u ∈ graph κ X) (n : ℕ) :
    ∫⁻ ω, ‖u.2 ω‖ₑ ^ n ∂P = ENNReal.ofReal ‖u.1‖ ^ n * gaussianMoment n := by
  obtain ⟨hg, hz⟩ := gaussian_of_mem_graph hG h0 hu
  have hvar : Var[(u.2 : Ω → ℝ); P] = ‖u.1‖ ^ 2 := by
    rw [variance_eq_sub (Lp.memLp _), hz, ← norm_eq_of_mem_graph h hu, ← real_inner_self_eq_norm_sq, L2.inner_def]
    simp [pow_two]
  have hlaw := hg.map_eq_gaussianReal
  have hscale := gaussianReal_map_const_mul (μ := 0) (v := 1) ‖u.1‖
  have e : P.map (u.2 : Ω → ℝ) = (gaussianReal 0 1).map (‖u.1‖ * ·) := by
    rw [hlaw, hz, hvar, hscale, mul_zero, mul_one]
    congr 1
    ext
    simp
  have hm : Measurable fun x : ℝ => ‖x‖ₑ ^ n := measurable_enorm.pow_const n
  rw [← lintegral_map' hm.aemeasurable hg.aemeasurable, e, lintegral_map hm (measurable_const_mul _)]
  simp_rw [enorm_mul, mul_pow]
  rw [lintegral_const_mul _ hm, gaussianMoment, Real.enorm_eq_ofReal (norm_nonneg _)]

end Phi44Eps.Proofs.SmoothNoise
