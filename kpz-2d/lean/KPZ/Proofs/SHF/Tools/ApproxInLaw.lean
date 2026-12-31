module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import KPZ.Defs.SHF.Flows
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Uniform approximation in probability and convergence in law (Billingsley, Theorem 3.2)

Tools of the SHF paper (`paper-shf/`) shared by the tasks P1.2 (`KernelLimit.partTests`),
P3.2 (Lemma 4.4, `Truncation`), P3.3 (Lemma 4.5), P6.2 (Lemma 7.1) and P6.8 (Theorem F):

* `KPZ.SHF.tendstoInDistribution_of_approx` (**Billingsley, Convergence of probability measures,
  Theorem 3.2**): if `X m n → X' m` in law as `n → l` for each `m`, `X' m → Z` in law as
  `m → lm`, and `lim_m limsup_n P[dist (X m n) (Y n) ≥ δ] = 0` for every `δ > 0` (stated as:
  for all `δ, ε > 0`, eventually in `m`, eventually in `n`, `P[δ ≤ dist (X m n) (Y n)] ≤ ε`),
  then `Y n → Z` in law. The random variables of the sequence `n` live on the spaces `Ω n`, those
  of the approximations `X' m` on `Ω' m`, the limit on `Ω''`; the values are in a pseudo-metric
  space (for example `ℝ`, `Fin k → ℝ` with the sup distance, or products of these with a Polish
  space carrying a compatible metric `TopologicalSpace.pseudoMetrizableSpacePseudoMetric`).
  Mathlib has only the case of one probability space and `X m n = X n`
  (`tendstoInDistribution_of_tendstoInMeasure_sub`).
* `KPZ.SHF.fddTendsto_of_approx`: the same for convergence in finite-dimensional law
  (`KPZ.SHF.FddTendsto` of `Defs/SHF/Flows.lean`, real families indexed by a type `J`), with the
  approximation in probability coordinatewise.
* The portmanteau consequences in the form of `TendstoInDistribution`:
  `TendstoInDistribution.limsup_measure_preimage_closed_le` (lim sup on closed sets),
  `TendstoInDistribution.measure_preimage_open_le_liminf` (lim inf on open sets), and the bound
  by the supremum `TendstoInDistribution.measure_preimage_open_le_iSup`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction

namespace KPZ.SHF

section Portmanteau

variable {ι E Ω' : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
  {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
  [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
  [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E] [HasOuterApproxClosed E]
  {X : ∀ i, Ω i → E} {Z : Ω' → E} {l : Filter ι}

/-- **Portmanteau, closed sets**: if `X i → Z` in law, then
`limsup_i P[X i ∈ F] ≤ P[Z ∈ F]` for closed `F`. -/
public theorem TendstoInDistribution.limsup_measure_preimage_closed_le
    (h : TendstoInDistribution X l Z μ μ') {F : Set E} (hF : IsClosed F) :
    limsup (fun i => μ i (X i ⁻¹' F)) l ≤ μ' (Z ⁻¹' F) := by
  have key := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h.tendsto hF
  simp only [ProbabilityMeasure.coe_mk] at key
  rw [Measure.map_apply_of_aemeasurable h.aemeasurable_limit hF.measurableSet] at key
  simpa only [Measure.map_apply_of_aemeasurable (h.forall_aemeasurable _) hF.measurableSet]
    using key

/-- **Portmanteau, open sets**: if `X i → Z` in law, then
`P[Z ∈ G] ≤ liminf_i P[X i ∈ G]` for open `G`. -/
public theorem TendstoInDistribution.measure_preimage_open_le_liminf
    (h : TendstoInDistribution X l Z μ μ') {G : Set E} (hG : IsOpen G) :
    μ' (Z ⁻¹' G) ≤ liminf (fun i => μ i (X i ⁻¹' G)) l := by
  have key := ProbabilityMeasure.le_liminf_measure_open_of_tendsto h.tendsto hG
  simp only [ProbabilityMeasure.coe_mk] at key
  rw [Measure.map_apply_of_aemeasurable h.aemeasurable_limit hG.measurableSet] at key
  simpa only [Measure.map_apply_of_aemeasurable (h.forall_aemeasurable _) hG.measurableSet]
    using key

/-- If `X i → Z` in law along a nontrivial filter, then `P[Z ∈ G] ≤ sup_i P[X i ∈ G]` for
open `G`. -/
public theorem TendstoInDistribution.measure_preimage_open_le_iSup [l.NeBot]
    (h : TendstoInDistribution X l Z μ μ') {G : Set E} (hG : IsOpen G) :
    μ' (Z ⁻¹' G) ≤ ⨆ i, μ i (X i ⁻¹' G) :=
  (KPZ.SHF.TendstoInDistribution.measure_preimage_open_le_liminf h hG).trans
    (liminf_le_of_frequently_le' (Frequently.of_forall fun i => le_iSup (fun i => μ i (X i ⁻¹' G)) i))

end Portmanteau

section Approx

variable {ι κ E Ω'' : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
  {l : Filter ι} {lm : Filter κ}
  {Ω : ι → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)]
  {Ω' : κ → Type*} [∀ m, MeasurableSpace (Ω' m)] {μ' : ∀ m, Measure (Ω' m)}
  [∀ m, IsProbabilityMeasure (μ' m)]
  [MeasurableSpace Ω''] {μ'' : Measure Ω''} [IsProbabilityMeasure μ'']

/-- The difference of the means of a bounded Lipschitz function at two random variables that are
`δ`-close outside an event of probability at most `η`. -/
private theorem abs_integral_sub_le {Ω₀ : Type*} [MeasurableSpace Ω₀] {ν : Measure Ω₀}
    [IsProbabilityMeasure ν] (F : E → ℝ) (C : ℝ) (hC : ∀ x y, dist (F x) (F y) ≤ C)
    {L : NNReal} (hL : LipschitzWith L F) {A B : Ω₀ → E} (hA : AEMeasurable A ν)
    (hB : AEMeasurable B ν) {δ η : ℝ} (hδ : 0 ≤ δ) (hη0 : 0 ≤ η)
    (hη : ν {ω | δ ≤ dist (A ω) (B ω)} ≤ ENNReal.ofReal η) :
    |∫ ω, F (A ω) ∂ν - ∫ ω, F (B ω) ∂ν| ≤ L * δ + max C 0 * η := by
  have hFc : Continuous F := hL.continuous
  let Fb : E →ᵇ ℝ := BoundedContinuousFunction.mkOfBound ⟨F, hFc⟩ C hC
  have hint : ∀ {D : Ω₀ → E}, AEMeasurable D ν → Integrable (fun ω => F (D ω)) ν := fun hD =>
    Integrable.of_bound (hFc.measurable.comp_aemeasurable hD).aestronglyMeasurable ‖Fb‖
      (ae_of_all _ fun ω => Fb.norm_coe_le_norm _)
  set T := {ω | δ ≤ dist (A ω) (B ω)}
  set S := toMeasurable ν T
  have hS : MeasurableSet S := measurableSet_toMeasurable ν T
  have hpt : ∀ ω, |F (A ω) - F (B ω)| ≤ L * δ + max C 0 * S.indicator 1 ω := by
    intro ω
    rw [← Real.dist_eq]
    by_cases hω : ω ∈ S
    · simp only [Set.indicator_of_mem hω, Pi.one_apply, mul_one]
      have : (0 : ℝ) ≤ L * δ := mul_nonneg L.2 hδ
      linarith [hC (A ω) (B ω), le_max_left C 0]
    · have hT : ω ∉ T := fun h => hω (subset_toMeasurable ν T h)
      simp only [T, Set.mem_ofPred_eq, not_le] at hT
      simp only [Set.indicator_of_notMem hω, mul_zero, add_zero]
      exact (hL.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left hT.le L.2)
  have hSη : ν.real S ≤ η := by
    rw [measureReal_def, measure_toMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hη0 hη
  have hind : Integrable (S.indicator (1 : Ω₀ → ℝ)) ν := (integrable_const 1).indicator hS
  calc |∫ ω, F (A ω) ∂ν - ∫ ω, F (B ω) ∂ν|
      = |∫ ω, (F (A ω) - F (B ω)) ∂ν| := by rw [integral_sub (hint hA) (hint hB)]
    _ ≤ ∫ ω, |F (A ω) - F (B ω)| ∂ν := abs_integral_le_integral_abs
    _ ≤ ∫ ω, (L * δ + max C 0 * S.indicator 1 ω) ∂ν :=
        integral_mono ((hint hA).sub (hint hB)).abs ((integrable_const _).add (hind.const_mul _))
          hpt
    _ = L * δ + max C 0 * ν.real S := by
        rw [integral_add (integrable_const _) (hind.const_mul _), integral_const,
          integral_const_mul, integral_indicator_one hS]
        simp
    _ ≤ L * δ + max C 0 * η := by gcongr

/-- **Billingsley, Theorem 3.2.** If `X m n → X' m` in law as `n → l` for every `m`,
`X' m → Z` in law as `m → lm`, and for all `δ, ε > 0`, eventually in `m`, eventually in `n`,
`P[δ ≤ dist (X m n) (Y n)] ≤ ε` (that is, `lim_m limsup_n P[dist (X m n) (Y n) ≥ δ] = 0`), then
`Y n → Z` in law. -/
public theorem tendstoInDistribution_of_approx [l.IsCountablyGenerated] [lm.NeBot]
    (X : κ → ∀ n, Ω n → E) (X' : ∀ m, Ω' m → E) (Y : ∀ n, Ω n → E) (Z : Ω'' → E)
    (hX : ∀ m, TendstoInDistribution (X m) l (X' m) μ (μ' m))
    (hX' : TendstoInDistribution X' lm Z μ' μ'')
    (happrox : ∀ δ : ℝ, 0 < δ → ∀ ε : ℝ, 0 < ε → ∀ᶠ m in lm, ∀ᶠ n in l,
      μ n {ω | δ ≤ dist (X m n ω) (Y n ω)} ≤ ENNReal.ofReal ε)
    (hY : ∀ n, AEMeasurable (Y n) (μ n)) :
    TendstoInDistribution Y l Z μ μ'' := by
  refine ⟨hY, hX'.aemeasurable_limit, ?_⟩
  refine tendsto_iff_forall_lipschitz_integral_tendsto.2 ?_
  rintro F ⟨C, hC⟩ ⟨L, hL⟩
  have hFc : Continuous F := hL.continuous
  let Fb : E →ᵇ ℝ := BoundedContinuousFunction.mkOfBound ⟨F, hFc⟩ C hC
  have e1 : ∀ n, ∫ x, F x ∂((μ n).map (Y n)) = ∫ ω, F (Y n ω) ∂(μ n) := fun n =>
    integral_map (hY n) hFc.aestronglyMeasurable
  have e2 : ∫ x, F x ∂(μ''.map Z) = ∫ ω, F (Z ω) ∂μ'' :=
    integral_map hX'.aemeasurable_limit hFc.aestronglyMeasurable
  simp only [ProbabilityMeasure.coe_mk, e1, e2]
  have hlim : Tendsto (fun m => ∫ ω, F (X' m ω) ∂(μ' m)) lm (𝓝 (∫ ω, F (Z ω) ∂μ'')) :=
    (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ hX'.forall_aemeasurable
      hX'.aemeasurable_limit).1 hX' Fb
  have hXm : ∀ m, Tendsto (fun n => ∫ ω, F (X m n ω) ∂(μ n)) l
      (𝓝 (∫ ω, F (X' m ω) ∂(μ' m))) := fun m =>
    (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ (hX m).forall_aemeasurable
      (hX m).aemeasurable_limit).1 (hX m) Fb
  rw [Metric.tendsto_nhds]
  intro ε hε
  set C' := max C 0 with hC'
  have hC'0 : 0 ≤ C' := le_max_right C 0
  have hL1 : (0 : ℝ) < L + 1 := by positivity
  have hC1 : (0 : ℝ) < C' + 1 := by positivity
  set δ := ε / 4 / (L + 1) with hδ
  set η := ε / 4 / (C' + 1) with hη
  have hδ0 : 0 < δ := by positivity
  have hη0 : 0 < η := by positivity
  have hLδ : L * δ ≤ ε / 4 := by
    have h := div_le_one_of_le₀ (show (L : ℝ) ≤ L + 1 by linarith) hL1.le
    calc (L : ℝ) * δ = ε / 4 * (L / (L + 1)) := by rw [hδ]; ring
      _ ≤ ε / 4 * 1 := mul_le_mul_of_nonneg_left h (by positivity)
      _ = ε / 4 := mul_one _
  have hCη : C' * η ≤ ε / 4 := by
    have h := div_le_one_of_le₀ (show C' ≤ C' + 1 by linarith) hC1.le
    calc C' * η = ε / 4 * (C' / (C' + 1)) := by rw [hη]; ring
      _ ≤ ε / 4 * 1 := mul_le_mul_of_nonneg_left h (by positivity)
      _ = ε / 4 := mul_one _
  obtain ⟨m, hm1, hm2⟩ :=
    ((Metric.tendsto_nhds.1 hlim (ε / 4) (by positivity)).and (happrox δ hδ0 η hη0)).exists
  filter_upwards [hm2, Metric.tendsto_nhds.1 (hXm m) (ε / 4) (by positivity)] with n hn1 hn2
  have h3 := abs_integral_sub_le F C hC hL ((hX m).forall_aemeasurable n) (hY n) hδ0.le hη0.le
    hn1
  rw [Real.dist_eq] at hm1 hn2 ⊢
  calc |∫ ω, F (Y n ω) ∂(μ n) - ∫ ω, F (Z ω) ∂μ''|
      ≤ |∫ ω, F (X m n ω) ∂(μ n) - ∫ ω, F (Y n ω) ∂(μ n)|
        + |∫ ω, F (X m n ω) ∂(μ n) - ∫ ω, F (X' m ω) ∂(μ' m)|
        + |∫ ω, F (X' m ω) ∂(μ' m) - ∫ ω, F (Z ω) ∂μ''| := by
        rw [abs_sub_comm (∫ ω, F (X m n ω) ∂(μ n))]
        linarith [abs_sub_le (∫ ω, F (Y n ω) ∂(μ n)) (∫ ω, F (X m n ω) ∂(μ n))
            (∫ ω, F (X' m ω) ∂(μ' m)),
          abs_sub_le (∫ ω, F (Y n ω) ∂(μ n)) (∫ ω, F (X' m ω) ∂(μ' m)) (∫ ω, F (Z ω) ∂μ'')]
    _ < ε := by linarith

end Approx

section Fdd

variable {J : Type*} {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] {P : ∀ k, Measure (Ω k)}
  [∀ k, IsProbabilityMeasure (P k)]
  {Ω' : ℕ → Type*} [∀ m, MeasurableSpace (Ω' m)] {P' : ∀ m, Measure (Ω' m)}
  [∀ m, IsProbabilityMeasure (P' m)]
  {Ω'' : Type*} [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']

/-- The event that two vectors are `δ`-apart in the sup distance has probability at most the sum
of the probabilities that their coordinates are. -/
private theorem measure_dist_le_sum {Ω₀ : Type*} [MeasurableSpace Ω₀] (ν : Measure Ω₀) {n : ℕ}
    (A B : Ω₀ → Fin n → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ν {ω | δ ≤ dist (A ω) (B ω)} ≤ ∑ i, ν {ω | δ ≤ |A ω i - B ω i|} := by
  refine (measure_mono fun ω hω => ?_).trans (measure_iUnion_fintype_le ν _)
  simp only [Set.mem_ofPred_eq] at hω
  by_contra h
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at h
  exact (not_le.2 ((dist_pi_lt_iff hδ).2 fun i => by rw [Real.dist_eq]; exact h i)) hω

/-- **Billingsley, Theorem 3.2, in finite-dimensional law.** If `X m → X' m` in
finite-dimensional law (as `k → ∞`) for every `m`, `X' m → Z` in finite-dimensional law as
`m → ∞`, and for every index `j` and all `δ, ε > 0`, eventually in `m`, eventually in `k`,
`P_k[δ ≤ |X m k j - Y k j|] ≤ ε`, then `Y → Z` in finite-dimensional law. -/
public theorem fddTendsto_of_approx (X : ℕ → ∀ k, J → Ω k → ℝ) (X' : ∀ m, J → Ω' m → ℝ)
    (Y : ∀ k, J → Ω k → ℝ) (Z : J → Ω'' → ℝ) (hX : ∀ m, FddTendsto P (X m) (P' m) (X' m))
    (hX' : FddTendsto P' X' P'' Z)
    (happrox : ∀ j : J, ∀ δ : ℝ, 0 < δ → ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, ∀ᶠ k in atTop,
      P k {ω | δ ≤ |X m k j ω - Y k j ω|} ≤ ENNReal.ofReal ε)
    (hY : ∀ k j, AEMeasurable (Y k j) (P k)) :
    FddTendsto P Y P'' Z := by
  intro n j
  refine tendstoInDistribution_of_approx (fun m k ω i => X m k (j i) ω)
    (fun m ω i => X' m (j i) ω) (fun k ω i => Y k (j i) ω) (fun ω i => Z (j i) ω)
    (fun m => hX m n j) (hX' n j) ?_ (fun k => AEMeasurable.of_eval fun i => hY k (j i))
  intro δ hδ ε hε
  have hε' : 0 < ε / (n + 1) := by positivity
  have hall : ∀ᶠ m in atTop, ∀ i, ∀ᶠ k in atTop,
      P k {ω | δ ≤ |X m k (j i) ω - Y k (j i) ω|} ≤ ENNReal.ofReal (ε / (n + 1)) :=
    eventually_all.2 fun i => happrox (j i) δ hδ _ hε'
  filter_upwards [hall] with m hm
  filter_upwards [eventually_all.2 hm] with k hk
  refine (measure_dist_le_sum (P k) _ _ hδ).trans ?_
  calc ∑ i, P k {ω | δ ≤ |X m k (j i) ω - Y k (j i) ω|}
      ≤ ∑ _i : Fin n, ENNReal.ofReal (ε / (n + 1)) := Finset.sum_le_sum fun i _ => hk i
    _ = ENNReal.ofReal (n * (ε / (n + 1))) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal ε := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith

end Fdd

end KPZ.SHF
