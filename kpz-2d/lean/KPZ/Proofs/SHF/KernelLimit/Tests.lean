module

public import KPZ.Statements.SHF.KernelLimit
public import KPZ.Statements.SHF.Setting
import KPZ.Proofs.SHF.KernelLimit.TestsMean
import KPZ.Proofs.SHF.KernelLimit.TestsApprox
import KPZ.Proofs.SHF.Tools.ApproxInLaw
import KPZ.Proofs.Common.GaussianKernels

/-!
# Lemma 2.3(b) of the SHF paper: integrable tests

Source: `paper-shf/sections/02-setting.tex:152` (Lemma 2.3(b) `l.limit`), proof at
`02-setting.tex:162`: "For continuous `f_j` of compact support this is (T2) ... In general we
choose continuous `f^n_j ≥ 0` of compact support with `∬ |f_j - f^n_j| p_{t_j-s_j}(y-x) dx dy ≤
1/n`. The kernel `𝒵_{s_j,t_j}` and the measure `Z^{θ_*}_{s_j,t_j}` have the mean
`p_{t_j-s_j}(y-x)`, by (e.FK) and (T4). So replacing `f_j` by `f^n_j` changes each integral by at
most `1/n` in `L¹`, for every `v` and in the limit, and the claim follows from
[Billingsley, Theorem 3.2]."

In the limit-point reading the convergence for compactly supported tests is the
hypothesis `FlowTendsto`, and the mean of the limit is `LimitMean.Stmt` ((T4)), taken
as a hypothesis (`kernelLimit_partTests_of`). The approximants need not be nonnegative (the
pairings of `FlowTendsto` are defined for all real tests); this changes nothing.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal CompactlySupported

namespace KPZ.SHF

/-- The mean measure `p_r(y-x) dx dy` on pairs of points. -/
@[expose] public noncomputable def heatMeasure (r : ℝ) : Measure (Plane × Plane) :=
  volume.withDensity fun z => ENNReal.ofReal (heatKernel r (z.2 - z.1))

public theorem continuous_heatKernel (r : ℝ) : Continuous (heatKernel r) := by
  unfold heatKernel
  fun_prop

public theorem isLocallyFiniteMeasure_heatMeasure (r : ℝ) :
    IsLocallyFiniteMeasure (heatMeasure r) :=
  IsLocallyFiniteMeasure.withDensity_ofReal
    ((continuous_heatKernel r).comp (continuous_snd.sub continuous_fst))

public theorem lintegral_heatMeasure (r : ℝ) {h : Plane × Plane → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ z, h z ∂heatMeasure r = ∫⁻ z, h z * ENNReal.ofReal (heatKernel r (z.2 - z.1)) := by
  have hm : Measurable fun z : Plane × Plane => ENNReal.ofReal (heatKernel r (z.2 - z.1)) :=
    (measurable_ofReal_heatKernel r).comp (measurable_snd.sub measurable_fst)
  rw [heatMeasure, lintegral_withDensity_eq_lintegral_mul _ hm hh]
  exact lintegral_congr fun z => mul_comm _ _

/-- `ofReal (1/(m+1)) / δ ≤ ε` eventually. -/
public theorem eventually_inv_succ_div_le {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop,
      ENNReal.ofReal (1 / ((m : ℝ) + 1)) / ENNReal.ofReal δ ≤ ENNReal.ofReal ε := by
  have h := tendsto_one_div_add_atTop_nhds_zero_nat.eventually
    (ge_mem_nhds (mul_pos hε hδ))
  filter_upwards [h] with m hm
  refine ENNReal.div_le_of_le_mul ?_
  rw [← ENNReal.ofReal_mul hε.le]
  exact ENNReal.ofReal_le_ofReal hm

/-- The pairing of a flow with a test `q` is measurable in the sample if the flow is. -/
private theorem measurable_integrableTestValue {Ω : Type*} [MeasurableSpace Ω] {Z : Flow Ω}
    (hZ : IsRandomFlow Z) (q : IntegrableTest) : Measurable (integrableTestValue Z q) :=
  ((Measure.measurable_lintegral q.2.2.1).comp (hZ.measurable _ _)).ennreal_toReal

/-- **Lemma 2.3(b)**, given the mean of limit points ((T4), `LimitMean.Stmt`). -/
public theorem kernelLimit_partTests_of (hM : LimitMean.Stmt) : KernelLimit.partTests.Stmt := by
  intro η v hv hv0 N Ω _ P _ Z hZ hconv
  have hRef : IsRefLimitPoint η P Z := ⟨hZ, v, hv, hv0, N, hconv⟩
  have hmeanZ := hM η Ω P Z hRef
  have hd : ∀ k, 0 < refCutoff (v k) := fun k => Real.exp_pos _
  -- the compactly supported approximants
  have happ : ∀ (q : IntegrableTest) (m : ℕ), ∃ g : C_c(Plane × Plane, ℝ),
      ∫⁻ z, ‖(q.1.2.2 z).toReal - g z‖ₑ ∂heatMeasure (q.1.2.1 - q.1.1) ≤
        ENNReal.ofReal (1 / ((m : ℝ) + 1)) ∧
      ∫⁻ z, ‖g z‖ₑ ∂heatMeasure (q.1.2.1 - q.1.1) < ⊤ := by
    intro q m
    have := isLocallyFiniteMeasure_heatMeasure (q.1.2.1 - q.1.1)
    refine exists_compactSupport_approx _ q.2.2.1 ?_ ?_
    · rw [lintegral_heatMeasure _ q.2.2.1]
      exact q.2.2.2
    · exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
  choose g hg hgfin using happ
  -- the means, as integrals against `heatMeasure`
  have hmeanK : ∀ k (q : IntegrableTest) (h : Plane × Plane → ℝ≥0∞), Measurable h →
      ∫⁻ ω, ∫⁻ z, h z ∂(kernelFlow η (refCutoff (v k)) (v k) (N.ξ k) q.1.1 q.1.2.1 ω) ∂N.P k =
        ∫⁻ z, h z ∂heatMeasure (q.1.2.1 - q.1.1) := fun k q h hh => by
    rw [lintegral_heatMeasure _ hh]
    exact lintegral_lintegral_kernelFlow η (N.white k).toIsWhiteNoise (hd k) (hv k).le q.2.1 hh
  have hmeanL : ∀ (q : IntegrableTest) (h : Plane × Plane → ℝ≥0∞), Measurable h →
      ∫⁻ ω, ∫⁻ z, h z ∂(Z q.1.1 q.1.2.1 ω) ∂P = ∫⁻ z, h z ∂heatMeasure (q.1.2.1 - q.1.1) :=
    fun q h hh => by
      rw [lintegral_heatMeasure _ hh]
      exact hmeanZ _ _ q.2.1 h hh
  have hmeasK : ∀ k (q : IntegrableTest) (h : Plane × Plane → ℝ≥0∞), Measurable h →
      Measurable fun ω =>
        ∫⁻ z, h z ∂(kernelFlow η (refCutoff (v k)) (v k) (N.ξ k) q.1.1 q.1.2.1 ω) :=
    fun k q h hh => measurable_lintegral_kernelFlow η (N.white k).toIsWhiteNoise (hd k)
      (hv k).le q.2.1 hh
  have hmeasL : ∀ (q : IntegrableTest) (h : Plane × Plane → ℝ≥0∞), Measurable h →
      Measurable fun ω => ∫⁻ z, h z ∂(Z q.1.1 q.1.2.1 ω) :=
    fun q h hh => (Measure.measurable_lintegral hh).comp (hZ.measurable _ _)
  -- the tests of the approximants as flow tests
  let test : IntegrableTest → ℕ → FlowTest := fun q m => ⟨(q.1.1, q.1.2.1, g q m), q.2.1⟩
  have hX : ∀ m, FddTendsto N.P
      (fun k (q : IntegrableTest) ω =>
        pairing (kernelFlow η (refCutoff (v k)) (v k) (N.ξ k)) q.1.1 q.1.2.1 (g q m) ω) P
      (fun q ω => pairing Z q.1.1 q.1.2.1 (g q m) ω) := fun m n j =>
    hconv n fun i => test (j i) m
  have key := fddTendsto_of_approx (J := IntegrableTest) (P := N.P) (P' := fun _ => P) (P'' := P)
    (fun m k q ω => pairing (kernelFlow η (refCutoff (v k)) (v k) (N.ξ k)) q.1.1 q.1.2.1 (g q m) ω)
    (fun m q ω => pairing Z q.1.1 q.1.2.1 (g q m) ω)
    (fun k => integrableTestValue (kernelFlow η (refCutoff (v k)) (v k) (N.ξ k)))
    (integrableTestValue Z) hX
  refine key ?_ ?_ ?_
  · -- the approximants converge in probability in the limit
    refine fddTendsto_of_forall_measure_le _ _ (fun m q => ?_)
      (fun q => (measurable_integrableTestValue hZ q).aemeasurable) ?_
    · exact (measurable_pi_apply 0).comp_aemeasurable
        (hconv 1 fun _ => test q m).aemeasurable_limit
    · intro q δ hδ ε hε
      filter_upwards [eventually_inv_succ_div_le hδ hε] with m hm
      refine le_trans ?_ ((ENNReal.div_le_div_right (hg q m) _).trans hm)
      have hfin : ∫⁻ z, q.1.2.2 z ∂heatMeasure (q.1.2.1 - q.1.1) < ⊤ := by
        rw [lintegral_heatMeasure _ q.2.2.1]
        exact q.2.2.2
      have h := measure_le_of_mean (P := P) (μ := fun ω => Z q.1.1 q.1.2.1 ω)
        (hmeasL q) (hmeanL q) q.2.2.1 hfin (g := fun z => g q m z) (g q m).continuous.measurable
        (hgfin q m) hδ
      refine le_trans (measure_mono fun ω hω => ?_) h
      simp only [Set.mem_ofPred_eq, pairing, integrableTestValue] at hω ⊢
      rwa [abs_sub_comm] at hω
  · -- the approximation error, uniformly along the sequence
    intro q δ hδ ε hε
    filter_upwards [eventually_inv_succ_div_le hδ hε] with m hm
    refine Eventually.of_forall fun k => ?_
    refine le_trans ?_ ((ENNReal.div_le_div_right (hg q m) _).trans hm)
    have hfin : ∫⁻ z, q.1.2.2 z ∂heatMeasure (q.1.2.1 - q.1.1) < ⊤ := by
      rw [lintegral_heatMeasure _ q.2.2.1]
      exact q.2.2.2
    have h := measure_le_of_mean (P := N.P k)
      (μ := fun ω => kernelFlow η (refCutoff (v k)) (v k) (N.ξ k) q.1.1 q.1.2.1 ω)
      (hmeasK k q) (hmeanK k q) q.2.2.1 hfin (g := fun z => g q m z)
      (g q m).continuous.measurable (hgfin q m) hδ
    refine le_trans (measure_mono fun ω hω => ?_) h
    simp only [Set.mem_ofPred_eq, pairing, integrableTestValue] at hω ⊢
    rwa [abs_sub_comm] at hω
  · intro k q
    exact (hmeasK k q _ q.2.2.1).ennreal_toReal.aemeasurable

end KPZ.SHF
