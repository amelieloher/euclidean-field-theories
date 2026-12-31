module

public import Phi44.Statements.S1314.Kernel
public import Phi44.Proofs.S1314.KLimit.Moment
import Phi44.Proofs.P1.DynExist.PairEstimate
import Phi44.Proofs.P1.DynExist.TimeIntegral

/-!
# Averaging the lattice and torus walk comparison

At lines 4481 and 4539 the potential differences vanish in mean on each
finite ball. The remaining tail vanishes as the ball grows.
-/

open Filter MeasureTheory Set
open scoped ENNReal Interval Topology

namespace Phi44.Proofs.KLimit

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {L : ℕ → ℕ} [∀ M, NeZero (L M)] {m : ℕ → ℝ} {lam : ℝ}
    {V : ℝ → Ω → Field} {U : ∀ M, ℝ → Ω → TorusField (L M)}
    {v : ℝ → Ω → Field} {u : ∀ M, ℝ → Ω → TorusField (L M)}

private theorem tail_tendsto {T : ℝ} (hT : 0 ≤ T) :
    Tendsto (expTail T) atTop (𝓝 0) := by
  have hh := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)).mul_const (DynExist.expSeries16 T)
  rw [zero_mul] at hh
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
    (DynExist.expTail_nonneg hT) (DynExist.expTail_le hT)

omit [IsProbabilityMeasure P] in
private theorem ae_abs {f : Ω → ℝ} (hf : AEMeasurable f P) :
    AEMeasurable (fun ω => |f ω|) P := by simpa only [Real.norm_eq_abs] using hf.norm

omit [IsProbabilityMeasure P] [∀ M, NeZero (L M)] in
private theorem expectation_bound (hseries : LatticeWalkSeriesDomain.Stmt) {ρ : ℕ} {M : ℕ}
    (hc : ∀ᵐ ω ∂P, ∀ z, ContinuousOn (fun s => U M s ω z) (Ici 0))
    (hc' : ∀ᵐ ω ∂P, ∀ z, ContinuousOn (fun s => V s ω z) (Ici 0))
    (hm : ∀ s, 0 ≤ s → ∀ z, AEMeasurable (fun ω => U M s ω z) P)
    (hm' : ∀ s, 0 ≤ s → ∀ z, AEMeasurable (fun ω => V s ω z) P)
    {t : ℝ} (ht : 0 ≤ t) (B : Site → ℝ≥0∞)
    (hB : ∀ s ∈ Icc 0 t, ∀ z, ∫⁻ ω,
      ENNReal.ofReal |U M s ω (toTorusSite (L M) z) - V s ω z| ∂P ≤ B z) :
    let S := (box ρ).filter (fun z => siteDistOne z 0 ≤ ρ)
    ∫⁻ ω, ENNReal.ofReal (∫ s in (0 : ℝ)..t,
      ∑ z ∈ S, walkKernel s z * |U M s ω (toTorusSite (L M) z) - V s ω z|) ∂P
      ≤ ENNReal.ofReal t * ∑ z ∈ S, B z := by
  intro S
  let D := fun s ω => ∑ z ∈ S, walkKernel s z * |U M s ω (toTorusSite (L M) z) - V s ω z|
  have hD (s : ℝ) (hs : 0 ≤ s) (ω : Ω) : 0 ≤ D s ω :=
    Finset.sum_nonneg fun z _ => mul_nonneg ((hseries.2 s hs).1 z).1 (abs_nonneg _)
  have hw (s : ℝ) (hs : 0 ≤ s) (z : Site) : walkKernel s z ≤ 1 := by
    have hh := (hseries.2 s hs).2.1
    rw [← hh.tsum_eq]
    exact hh.summable.le_tsum z (fun y _ => ((hseries.2 s hs).1 y).1)
  refine lintegral_intervalIntegral_le ht ?_ ?_
    (Filter.Eventually.of_forall fun ω s hs => hD s hs.1 ω) ?_
  · filter_upwards [hc, hc'] with ω hω hω'
    exact (continuousOn_finsetSum _ fun z _ => (hseries.1 z).mul
      (((hω _).sub (hω' z)).abs)).mono Icc_subset_Ici_self
  · intro s hs
    exact Finset.aemeasurable_fun_sum _ fun z _ =>
      (ae_abs ((hm s hs.1 (toTorusSite (L M) z)).sub (hm' s hs.1 z))).const_mul _
  · intro s hs
    have hh (ω : Ω) : D s ω ≤ ∑ z ∈ S, |U M s ω (toTorusSite (L M) z) - V s ω z| :=
      Finset.sum_le_sum fun z _ => mul_le_of_le_one_left (abs_nonneg _) (hw s hs.1 z)
    refine (lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (hh ω)).trans ?_
    simp_rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _)]
    rw [lintegral_finsetSum']
    · exact Finset.sum_le_sum fun z _ => hB s hs z
    · exact fun z _ => ENNReal.measurable_ofReal.comp_aemeasurable (ae_abs ((hm s hs.1 (toTorusSite (L M) z)).sub (hm' s hs.1 z)))

/-- Pass the pathwise torus–lattice comparison to expected first variations,
uniformly on the time interval. -/
public theorem tendstoUniformlyOn_variation
    (hcompare : TorusLatticeWalkComparison.Stmt) (hseries : LatticeWalkSeriesDomain.Stmt)
    (hL : Tendsto L atTop atTop) {A : ℝ} (hA : ∀ M, |m M| + |lam| ≤ A)
    (hU : ∀ M, ∀ᵐ ω ∂P, (∀ z, ContinuousOn (fun s => U M s ω z) (Ici 0)) ∧
      (∀ s, 0 ≤ s → ∀ z, m M ≤ U M s ω z) ∧ IsTorusWalkSolution (L M) (fun s => U M s ω) (fun s => u M s ω))
    (hV : ∀ᵐ ω ∂P, (∀ z, ContinuousOn (fun s => V s ω z) (Ici 0)) ∧
      (∀ s, 0 ≤ s → ∀ z, lam ≤ V s ω z) ∧ IsLatticeWalkSolution (fun s => V s ω) (fun s => v s ω) ∧
      ∀ s, 0 ≤ s → weightedPathSize (fun r => v r ω) s < ⊤)
    (hmU : ∀ M s, 0 ≤ s → ∀ z, AEMeasurable (fun ω => U M s ω z) P)
    (hmV : ∀ s, 0 ≤ s → ∀ z, AEMeasurable (fun ω => V s ω z) P)
    (hiU : ∀ M s, 0 ≤ s → ∀ z, Integrable (fun ω => u M s ω z) P)
    (hiV : ∀ s, 0 ≤ s → ∀ z, Integrable (fun ω => v s ω z) P)
    {T : ℝ} (hT : 0 ≤ T) (B : ℕ → Site → ℝ≥0∞)
    (hB : ∀ M s, s ∈ Icc 0 T → ∀ z,
      (∫⁻ ω, ENNReal.ofReal |U M s ω (toTorusSite (L M) z) - V s ω z| ∂P) ≤ B M z)
    (hB0 : ∀ z, Tendsto (fun M => B M z) atTop (𝓝 0)) (x : Site) :
    TendstoUniformlyOn (fun M t => ∫ ω, u M t ω (toTorusSite (L M) x) ∂P)
      (fun t => ∫ ω, v t ω x ∂P) atTop (Icc 0 T) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let E := Real.exp (A * T)
  have hE : 0 < E := Real.exp_pos _
  have htail := ((tail_tendsto hT).const_mul (E * 2)).eventually
    (eventually_lt_nhds (show E * 2 * 0 < ε by simpa only [mul_zero] using hε))
  obtain ⟨ρ, hx, hr⟩ := ((eventually_ge_atTop (siteDistOne x 0)).and htail).exists
  let S := (box ρ).filter (fun z => siteDistOne z 0 ≤ ρ)
  have hsum : Tendsto (fun M => ∑ z ∈ S, B M z) atTop (𝓝 0) := by
    have hh := tendsto_finsetSum (s := S) (fun z _ => hB0 z)
    simpa only [Finset.sum_const_zero] using hh
  have h0 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal T) hsum (Or.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at h0
  have h1 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal E)
    (h0.add tendsto_const_nhds : Tendsto
      (fun M => ENNReal.ofReal T * (∑ z ∈ S, B M z) + ENNReal.ofReal (2 * expTail T ρ))
      atTop (𝓝 (0 + ENNReal.ofReal (2 * expTail T ρ)))) (Or.inr ENNReal.ofReal_ne_top)
  rw [zero_add, ← ENNReal.ofReal_mul hE.le] at h1
  have hr' : ENNReal.ofReal (E * (2 * expTail T ρ)) < ENNReal.ofReal ε :=
    (ENNReal.ofReal_lt_ofReal_iff hε).2 (by simpa only [mul_assoc] using hr)
  filter_upwards [hL.eventually_ge_atTop (2 * ρ + 3), h1.eventually (eventually_lt_nhds hr')] with M hLM hsmall t ht
  let F := fun s ω => ∑ z ∈ S, walkKernel s z * |U M s ω (toTorusSite (L M) z) - V s ω z|
  let J := fun ω => ∫ s in (0 : ℝ)..t, F s ω
  have hJ : ∀ᵐ ω ∂P, 0 ≤ J ω := Filter.Eventually.of_forall fun ω =>
    intervalIntegral.integral_nonneg ht.1 fun s hs =>
      Finset.sum_nonneg fun z _ => mul_nonneg ((hseries.2 s hs.1).1 z).1 (abs_nonneg _)
  have hJm : AEMeasurable J P := DynExist.aemeasurable_intervalIntegral ht.1 (by
    filter_upwards [hU M, hV] with ω hω hω'
    exact (continuousOn_finsetSum _ fun z _ => (hseries.1 z).mul
      (((hω.1 _).sub (hω'.1 z)).abs)).mono Icc_subset_Ici_self)
    (fun s hs => Finset.aemeasurable_fun_sum _ fun z _ =>
      (ae_abs ((hmU M s hs.1 (toTorusSite (L M) z)).sub (hmV s hs.1 z))).const_mul _)
  have hJb : (∫⁻ ω, ENNReal.ofReal (J ω) ∂P) ≤ ENNReal.ofReal t * ∑ z ∈ S, B M z :=
    expectation_bound hseries ((hU M).mono fun _ h => h.1) (hV.mono fun _ h => h.1)
      (hmU M) hmV ht.1 (B M) (fun s hs z => hB M s ⟨hs.1, hs.2.trans ht.2⟩ z)
  have hpt : ∀ᵐ ω ∂P, |u M t ω (toTorusSite (L M) x) - v t ω x| ≤
      E * (J ω + 2 * expTail T ρ) := by
    filter_upwards [hU M, hV, hJ] with ω hω hω' hJω
    have hh := (hcompare (L M) ρ (by omega) (m M) lam (fun s => U M s ω)
      (fun s => u M s ω) (fun s => V s ω) (fun s => v s ω)
      hω.1 hω.2.1 hω.2.2 hω'.1 hω'.2.1 hω'.2.2.1 hω'.2.2.2 t ht.1).2 x hx
    refine hh.trans (mul_le_mul ?_ ?_ ?_ hE.le)
    · apply Real.exp_le_exp.mpr
      exact (mul_le_mul_of_nonneg_right (hA M) ht.1).trans
        (mul_le_mul_of_nonneg_left ht.2 ((add_nonneg (abs_nonneg _) (abs_nonneg _)).trans (hA M)))
    · exact add_le_add_right (mul_le_mul_of_nonneg_left (DynExist.expTail_mono ht.1 ht.2 ρ) (by norm_num : (0 : ℝ) ≤ 2)) (J ω)
    · exact add_nonneg hJω (mul_nonneg (by norm_num) (DynExist.expTail_nonneg ht.1 ρ))
  have hd := edist_integral_le_lintegral_edist (hiU M t ht.1 (toTorusSite (L M) x)) (hiV t ht.1 x)
  have he : edist (∫ ω, u M t ω (toTorusSite (L M) x) ∂P) (∫ ω, v t ω x ∂P) <
      ENNReal.ofReal ε := by
    refine hd.trans_lt ?_
    refine (lintegral_mono_ae (g := fun ω => ENNReal.ofReal (E * (J ω + 2 * expTail T ρ))) ?_).trans_lt ?_
    · filter_upwards [hpt] with ω hω
      rw [edist_dist, Real.dist_eq]
      exact ENNReal.ofReal_le_ofReal hω
    · have hJ0 : ∀ᵐ ω ∂P, ENNReal.ofReal (E * (J ω + 2 * expTail T ρ)) =
          ENNReal.ofReal E * (ENNReal.ofReal (J ω) + ENNReal.ofReal (2 * expTail T ρ)) := by
        filter_upwards [hJ] with ω hω
        rw [ENNReal.ofReal_mul hE.le, ENNReal.ofReal_add hω
          (mul_nonneg (by norm_num) (DynExist.expTail_nonneg hT ρ))]
      have hjm : AEMeasurable (fun ω => ENNReal.ofReal (J ω)) P :=
        ENNReal.measurable_ofReal.comp_aemeasurable hJm
      rw [lintegral_congr_ae hJ0, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_add_left' hjm (fun _ => ENNReal.ofReal (2 * expTail T ρ)), lintegral_const,
        measure_univ, mul_one]
      refine lt_of_le_of_lt ?_ hsmall
      gcongr
      exact hJb.trans (by gcongr; exact ht.2)
  rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff hε] at he
  simpa only [dist_comm] using he

end Phi44.Proofs.KLimit
