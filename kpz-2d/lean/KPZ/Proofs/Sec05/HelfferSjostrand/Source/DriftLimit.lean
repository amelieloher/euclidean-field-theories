module

public import KPZ.Proofs.Sec05.HelfferSjostrand.Source.Drift
import KPZ.Proofs.Sec05.HelfferSjostrand.Source.Averaging
import KPZ.Proofs.Sec05.HelfferSjostrand.Source.MeasureLimit
import KPZ.Proofs.Sec05.HelfferSjostrand.Source.Transfer
import KPZ.Proofs.Foundations.Flow.Solves
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Calculus
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean
import KPZ.Proofs.Sec08.MomentKernels.Potential
import KPZ.Proofs.Sec05.Trial.Spatial

/-!
# The initial source drift

In the one-position identity of Lemma 5.2, the normalized time integral tends to the negative
of the source in (2.6). Continuity at the initial height and the probability bounds give the
two dominated-convergence arguments in time and noise.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Interval Topology

namespace KPZ.HelfferSjostrand.Source

private noncomputable def potentialAverage (w : Plane → ℝ) (m : Measure Plane) (y : Plane) :=
  ∫ z, w (y - z) ∂m

private noncomputable def driftReadout (w : Plane → ℝ) (m : Measure Plane) (a : Plane → ℝ) :=
  ∫ y, ((∫ z, potentialAverage w m z ∂m) - potentialAverage w m y) * a y ∂m

private theorem abs_integral_prob {m : Measure Plane} [IsProbabilityMeasure m]
    {f : Plane → ℝ} {C : ℝ} (hb : ∀ y, |f y| ≤ C) :
    |∫ y, f y ∂m| ≤ C := by
  simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using
    (norm_integral_le_of_norm_le_const
      (μ := m) (f := f) (C := C) (ae_of_all _ fun y => (Real.norm_eq_abs _).trans_le (hb y)))

private theorem potential_measurable (w : Plane → ℝ) (hw : Continuous w)
    (m : Measure Plane) [IsProbabilityMeasure m] :
    Measurable (potentialAverage w m) := by
  have hm : StronglyMeasurable (fun p : Plane × Plane => w (p.1 - p.2)) :=
    (hw.comp (continuous_fst.sub continuous_snd)).measurable.stronglyMeasurable
  exact (hm.integral_prod_right' (ν := m)).measurable

private theorem drift_readout_bound (w : Plane → ℝ) {m : Measure Plane}
    [IsProbabilityMeasure m] {a : Plane → ℝ} {K C : ℝ}
    (hK : ∀ x, |w x| ≤ K) (hC : ∀ x, |a x| ≤ C) :
    ‖driftReadout w m a‖ ≤ (K + K) * C := by
  have hk (y : Plane) : |potentialAverage w m y| ≤ K := abs_integral_prob fun z => hK (y - z)
  have he : |∫ z, potentialAverage w m z ∂m| ≤ K := abs_integral_prob hk
  rw [Real.norm_eq_abs]
  refine abs_integral_prob fun y => ?_
  rw [abs_mul]
  exact mul_le_mul ((abs_sub _ _).trans (add_le_add he (hk y))) (hC y) (abs_nonneg _)
    (add_nonneg ((abs_nonneg _).trans (hK 0)) ((abs_nonneg _).trans (hK 0)))

private theorem drift_readout_tendsto {s : ℝ} (hs : 0 < s) {r : ℕ → ℝ}
    (hr : ∀ n, 0 < r n) (hrs : Tendsto r atTop (𝓝 s))
    {h : Height} {H : ℕ → Height} {B : ℝ}
    (hB : ∀ᶠ n in atTop, ∀ x, H n x ≤ B) (hh : ∀ x, h x ≤ B)
    (hlim : ∀ x, Tendsto (fun n => H n x) atTop (𝓝 (h x)))
    (hprob : ∀ n, IsProbabilityMeasure (maximiser (r n) (H n) 0))
    {w : Plane → ℝ} (hw : Continuous w) {K : ℝ} (hK : ∀ x, |w x| ≤ K)
    {a : Plane → ℝ} {g : ℕ → Plane → ℝ} {C : ℝ}
    (hgm : ∀ n, Measurable (g n)) (hgB : ∀ n y, |g n y| ≤ C)
    (hg : ∀ y, Tendsto (fun n => g n y) atTop (𝓝 (a y))) :
    Tendsto (fun n => driftReadout w (maximiser (r n) (H n) 0) (g n)) atTop
      (𝓝 (driftReadout w (maximiser s h 0) a)) := by
  let m n := maximiser (r n) (H n) 0
  let m₀ := maximiser s h 0
  let k n := potentialAverage w (m n)
  let k₀ := potentialAverage w m₀
  let e n := ∫ y, k n y ∂m n
  let e₀ := ∫ y, k₀ y ∂m₀
  have hk (y : Plane) : Tendsto (fun n => k n y) atTop (𝓝 (k₀ y)) :=
    maximiser_integral_tendsto hs hr hrs hB hh hlim
      (fun _ => (hw.comp (continuous_const.sub continuous_id)).measurable)
      (fun _ z => hK (y - z)) (fun _ => tendsto_const_nhds)
  have hkb (n : ℕ) (y : Plane) : |k n y| ≤ K := by
    let : IsProbabilityMeasure (m n) := hprob n
    exact abs_integral_prob fun z => hK (y - z)
  have hkm (n : ℕ) : Measurable (k n) := by
    let : IsProbabilityMeasure (m n) := hprob n
    exact potential_measurable w hw (m n)
  have he : Tendsto e atTop (𝓝 e₀) :=
    maximiser_integral_tendsto hs hr hrs hB hh hlim hkm hkb hk
  have heb (n : ℕ) : |e n| ≤ K := by
    let : IsProbabilityMeasure (m n) := hprob n
    exact abs_integral_prob (hkb n)
  change Tendsto (fun n => ∫ y, (e n - k n y) * g n y ∂m n) atTop
    (𝓝 (∫ y, (e₀ - k₀ y) * a y ∂m₀))
  refine maximiser_integral_tendsto hs hr hrs hB hh hlim
    (fun n => (measurable_const.sub (hkm n)).mul (hgm n)) (C := (K + K) * C) ?_ ?_
  · intro n y
    rw [abs_mul]
    exact mul_le_mul ((abs_sub _ _).trans (add_le_add (heb n) (hkb n y))) (hgB n y)
      (abs_nonneg _) (add_nonneg ((abs_nonneg _).trans (hK 0)) ((abs_nonneg _).trans (hK 0)))
  · intro y
    exact (he.sub (hk y)).mul (hg y)

private theorem periodic_family_bound {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤)
    {H : ℕ → Height} {h : Height} (hh : IsPeriodic l h)
    (hp : ∀ n, IsPeriodic l (H n)) (hlim : Tendsto H atTop (𝓝 h)) :
    ∃ B, (∀ᶠ n in atTop, ∀ x, H n x ≤ B) ∧ (∀ x, h x ≤ B) := by
  obtain ⟨C, hC⟩ := Foundations.Tools.bounded_of_periodic hl hlt hh
  have hU := ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp hlim
    (Metric.closedBall 0 l.toReal) (isCompact_closedBall _ _)
  refine ⟨C + 1, ?_, fun x =>
    (le_abs_self _).trans ((hC x).trans (le_add_of_nonneg_right zero_le_one))⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hU 1 zero_lt_one] with n hn
  intro x
  rw [← Foundations.Tools.apply_torusRep (hp n) x]
  have hx := hn (torusRep l x)
    (mem_closedBall_zero_iff.mpr (Foundations.Tools.norm_torusRep_le hl hlt x))
  rw [Real.dist_eq] at hx
  have hb := (le_abs_self _).trans (hC (torusRep l x))
  linarith only [hb, (neg_le_abs _).trans_lt hx]

/-- The rescaled integral of the drift in Lemma 5.2 converges to the negative of the source
in (2.6). -/
public theorem integrated_drift_limit
    (η : Mollifier) {d v : ℝ} {l : ℝ≥0∞} (hd : 0 < d) (hv : 0 ≤ v)
    (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : NoiseSpace l → Ω → ℝ) (hξ : IsRegularWhiteNoise l ξ P)
    (h : Height) (hh : IsPeriodic l h) {s : ℝ} (hs : 0 < s)
    (a : Plane → ℝ) (ha : Continuous a) (hap : IsPeriodic l a) :
    let w := torusPotential η d v l
    let m T t ω := maximiser (s + T - t) (flow η d v ξ 0 t h ω) 0
    let g T t y := freeTransfer l s (s + T - t)
      (fun X : Fin 1 → Plane => a (X 0)) (fun _ => y)
    let m₀ := maximiser s h 0
    Tendsto (fun T : ℝ => T⁻¹ * ∫ t in (0 : ℝ)..T, ∫ ω,
      (∫ y, (pairing η d v l (m T t ω) (m T t ω) -
        (∫ z, w (y - z) ∂m T t ω)) * g T t y ∂m T t ω) ∂P)
      (𝓝[Set.Ioi 0] 0) (𝓝 (∫ y, (pairing η d v l m₀ m₀ -
        (∫ z, w (y - z) ∂m₀)) * a y ∂m₀)) := by
  let w := torusPotential η d v l
  let m T t ω := maximiser (s + T - t) (flow η d v ξ 0 t h ω) 0
  let g T t y := freeTransfer l s (s + T - t)
    (fun X : Fin 1 → Plane => a (X 0)) (fun _ => y)
  let D T t ω := driftReadout w (m T t ω) (g T t)
  let c := driftReadout w (maximiser s h 0) a
  change Tendsto (fun T : ℝ => T⁻¹ * ∫ t in (0 : ℝ)..T, ∫ ω, D T t ω ∂P)
    (𝓝[Set.Ioi 0] 0) (𝓝 c)
  have hl : 0 < l := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  obtain ⟨C, hC⟩ := Foundations.Tools.bounded_of_periodic (h := ⟨a, ha⟩) hl hlt hap
  let K := v * rescale d η.autocorr 0
  have hw : Continuous w := moments_continuous_periodized_pairPotential η hd hl
  have hK (y : Plane) : |w y| ≤ K := by
    obtain ⟨h₁, h₂⟩ := moments_periodized_pairPotential_bounds η hd hv hl hdl y
    exact (abs_of_nonneg h₁).trans_le h₂
  have hInd : Indep (MeasurableSpace.comap (fun _ : Ω => h) inferInstance)
      (noiseSigma ξ (Ici 0 ×ˢ univ)) P := by
    rw [MeasurableSpace.comap_const]
    exact indep_bot_left _
  obtain ⟨H, hH, hEq, _⟩ := Foundations.flowSolves.1 η d v l hd hv hdl hlt Ω P ξ hξ 0
    (fun _ => h) measurable_const (ae_of_all _ fun _ => hh) hInd
  apply tendsto_of_seq_tendsto
  intro δ hδ
  let T (n : ℕ) := if 0 < δ n then δ n else 1
  have hT (n : ℕ) : 0 < T n := by unfold T; split_ifs <;> positivity
  have hpos : ∀ᶠ n in atTop, 0 < δ n := hδ self_mem_nhdsWithin
  have hTeq : T =ᶠ[atTop] δ := hpos.mono fun _ hn => ite_eq_left hn
  have hTlim : Tendsto T atTop (𝓝 0) := (hδ.mono_right nhdsWithin_le_nhds).congr' hTeq.symm
  have hI (n : ℕ) : Integrable (fun p : ℝ × Ω => D (T n) p.1 p.2)
      ((volume.restrict (Icc 0 (T n))).prod P) :=
    (one_position_drift η hd hv hdl hlt P ξ hξ h hh hs (hT n).le a ha.measurable hap hC).2.1
  have hgb (n : ℕ) (t : ℝ) (y : Plane) : |g (T n) t y| ≤ C :=
    Trial.transfer_sup hl hlt hs (ha.measurable.comp (measurable_pi_apply 0))
      (fun X => hC (X 0)) (fun _ => y)
  have hprob {T t : ℝ} (ht : 0 ≤ t) (hr : 0 < s + T - t) :
      ∀ᵐ ω ∂P, IsProbabilityMeasure (m T t ω) := by
    filter_upwards [hEq t ht, hH.periodic] with ω ho hp
    change IsProbabilityMeasure (maximiser (s + T - t) (flow η d v ξ 0 t h ω) 0)
    rw [← ho]
    exact (Foundations.smoothedHeightCalculus (H t ω)
      (Foundations.Tools.bounded_of_periodic hl hlt (hp t ht)) _ hr).1 0
  have hb (u : ℝ) (hu : u ∈ Ioc (0 : ℝ) 1) (n : ℕ) :
      ∀ᵐ ω ∂P, ‖D (T n) (T n * u) ω‖ ≤ (K + K) * C := by
    have ht := mul_nonneg (hT n).le hu.1.le
    have htu : T n * u ≤ T n := mul_le_of_le_one_right (hT n).le hu.2
    filter_upwards [hprob (T := T n) ht (by linarith only [htu, hs])] with ω hp
    let : IsProbabilityMeasure (m (T n) (T n * u) ω) := hp
    exact drift_readout_bound w hK (hgb n _)
  have hc (u : ℝ) (hu : u ∈ Ioc (0 : ℝ) 1) :
      ∀ᵐ ω ∂P, Tendsto (fun n => D (T n) (T n * u) ω) atTop (𝓝 c) := by
    let t n := T n * u
    let r n := s + T n - t n
    have ht (n : ℕ) : 0 ≤ t n := mul_nonneg (hT n).le hu.1.le
    have htu (n : ℕ) : t n ≤ T n := mul_le_of_le_one_right (hT n).le hu.2
    have hr (n : ℕ) : 0 < r n := by dsimp only [r]; linarith only [htu n, hs]
    have htlim : Tendsto t atTop (𝓝 0) := by simpa only [zero_mul] using hTlim.mul_const u
    have htlim' : Tendsto t atTop (𝓝[Set.Ici 0] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨htlim, Eventually.of_forall ht⟩
    have hrlim : Tendsto r atTop (𝓝 s) := by
      simpa only [add_zero, sub_zero] using (tendsto_const_nhds.add hTlim).sub htlim
    have hgap : Tendsto (fun n => T n - t n) atTop (𝓝[Set.Ici 0] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨by simpa only [sub_zero] using hTlim.sub htlim,
        Eventually.of_forall fun n => sub_nonneg.mpr (htu n)⟩
    have hg (y : Plane) : Tendsto (fun n => g (T n) (t n) y) atTop (𝓝 (a y)) := by
      have hh := (one_position_transfer_tendsto hl hlt hs ha hap y).comp hgap
      simpa only [Function.comp_def, g, add_sub_assoc] using hh
    filter_upwards [hH.initial, hH.continuousOn, hH.periodic,
      ae_all_iff.2 (fun n => hEq (t n) (ht n))] with ω hinit hc hp heq
    have hconv : Tendsto (fun n => H (t n) ω) atTop (𝓝 h) := by
      rw [← hinit]
      exact (hc 0 (mem_Ici.mpr le_rfl)).tendsto.comp htlim'
    obtain ⟨B, hB, hhB⟩ := periodic_family_bound hl hlt hh (fun n => hp _ (ht n)) hconv
    have hprob' (n : ℕ) : IsProbabilityMeasure (maximiser (r n) (H (t n) ω) 0) :=
      (Foundations.smoothedHeightCalculus (H (t n) ω)
        (Foundations.Tools.bounded_of_periodic hl hlt (hp _ (ht n))) _ (hr n)).1 0
    have Hlim := drift_readout_tendsto hs hr hrlim hB hhB
      (fun y => (continuous_eval_const y).continuousAt.tendsto.comp hconv)
      hprob' hw hK (fun n => one_position_transfer_measurable ha.measurable)
      (fun n => hgb n (t n)) hg
    refine Hlim.congr' (Eventually.of_forall fun n => ?_)
    change driftReadout w (maximiser (r n) (H (t n) ω) 0) (g (T n) (t n)) =
      driftReadout w (maximiser (r n) (flow η d v ξ 0 (t n) h ω) 0) (g (T n) (t n))
    rw [heq n]
  exact (averaged_drift_tendsto hT (fun n => D (T n)) c ((K + K) * C) hI hb hc).congr'
    (hTeq.mono fun n hn => by simp only [Function.comp_apply, hn])

end KPZ.HelfferSjostrand.Source
