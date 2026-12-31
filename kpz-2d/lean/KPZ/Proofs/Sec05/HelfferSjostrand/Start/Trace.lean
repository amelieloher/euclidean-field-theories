module

public import KPZ.Defs.Flow
import KPZ.Proofs.Sec05.HelfferSjostrand.Start.Bounds
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean
import KPZ.Proofs.Closed.FoundationsFlowSolvesPartExistence
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.Topology.UniformSpace.CompactConvergence

/-!
# The initial trace in spatial supremum norm

Continuity of the solution of (2.2) gives convergence to the initial height uniformly on a
compact set of torus representatives. Uniform higher moments give convergence in every finite
moment.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology

namespace KPZ.Foundations.SmoothStart

variable {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ξ : NoiseSpace l → Ω → ℝ}

private theorem lintegral_zero_limit {F : ℕ → Ω → ℝ≥0∞} (hF : ∀ n, Measurable (F n))
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n => F n ω) atTop (𝓝 0)) {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hb : ∀ n, ∫⁻ ω, F n ω ^ 2 ∂P ≤ C) :
    Tendsto (fun n => ∫⁻ ω, F n ω ∂P) atTop (𝓝 0) := by
  apply tendsto_order.2
  refine ⟨fun _ h => (not_lt_zero h).elim, fun e he => ?_⟩
  have he' : min e 1 ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  let ε := (min e 1).toReal / 3
  have hε : 0 < ε := div_pos (ENNReal.toReal_pos (lt_min he zero_lt_one).ne' he') (by norm_num)
  have he₃ : ENNReal.ofReal ε + ENNReal.ofReal ε < e := by
    rw [← ENNReal.ofReal_add hε.le hε.le]
    refine lt_of_lt_of_le ?_ (min_le_left e 1)
    rw [← ENNReal.ofReal_toReal he']
    have hpos := ENNReal.toReal_pos (lt_min he zero_lt_one).ne' he'
    exact (ENNReal.ofReal_lt_ofReal_iff hpos).mpr (by dsimp only [ε]; linarith only [hpos])
  have ht : Tendsto (fun r : ℝ => ENNReal.ofReal r * C) (𝓝[>] 0) (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero, zero_mul] using
      ENNReal.Tendsto.mul_const
        ((ENNReal.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds) (Or.inr hC)
  obtain ⟨r, hr, hrC⟩ := (((eventually_mem_nhdsWithin : ∀ᶠ r : ℝ in 𝓝[>] 0, r ∈ Ioi 0)).and
    (ht.eventually_lt_const (ENNReal.ofReal_pos.mpr hε))).exists
  let R := (ENNReal.ofReal r)⁻¹
  have hR : R ≠ ∞ := ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hr).ne'
  let G (n : ℕ) (ω : Ω) := min (F n ω) R
  have hG (n : ℕ) : Measurable (G n) := (hF n).min measurable_const
  have hGlim : ∀ᵐ ω ∂P, Tendsto (fun n => G n ω) atTop (𝓝 0) := by
    filter_upwards [hlim] with ω hω
    have hRlim : Tendsto (fun _ : ℕ => R) atTop (𝓝 R) := tendsto_const_nhds
    simpa only [G, min_eq_left (zero_le : 0 ≤ R)] using hω.min hRlim
  have hconv := tendsto_lintegral_of_dominated_convergence (μ := P) (f := fun _ => 0)
    (fun _ => R) hG (fun _ => ae_of_all _ fun _ => min_le_right _ _) (by
      rwa [lintegral_const, measure_univ, mul_one]) hGlim
  rw [lintegral_zero] at hconv
  filter_upwards [hconv.eventually_lt_const (ENNReal.ofReal_pos.mpr hε)] with n hn
  refine lt_of_le_of_lt ?_ ((ENNReal.add_lt_add hn hrC).trans he₃)
  calc
    _ ≤ ∫⁻ ω, G n ω + ENNReal.ofReal r * (F n ω) ^ 2 ∂P := by
      apply lintegral_mono
      intro ω
      by_cases h : F n ω ≤ R
      · exact le_self_add.trans' (by dsimp only [G]; rw [min_eq_left h])
      · have hh : 1 ≤ ENNReal.ofReal r * F n ω :=
          (ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hr).ne'
            ENNReal.ofReal_ne_top).symm.le.trans (mul_le_mul' le_rfl (le_of_not_ge h))
        refine le_add_self.trans' ?_
        rw [sq, ← mul_assoc]
        exact le_trans (by rw [one_mul]) (mul_le_mul' hh le_rfl)
    _ ≤ _ := by
      rw [lintegral_add_left (hG n), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact add_le_add le_rfl (mul_le_mul' le_rfl (hb n))

/-- The spatial supremum of the height increment in (2.2) tends to zero in every finite moment. -/
public theorem height_trace (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hlt : l < ⊤) (hξ : IsRegularWhiteNoise l ξ P) {h : Height} (hh : IsPeriodic l h)
    (p : ℕ) (hp : p ≠ 0) :
    Tendsto (fun t : ℝ => ∫⁻ ω, (⨆ x, ‖flow η d v ξ 0 t h ω x - h x‖ₑ) ^ p ∂P)
      (𝓝[>] 0) (𝓝 0) := by
  have hl := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  obtain ⟨B, hB⟩ := Tools.bounded_of_periodic hl hlt hh
  obtain ⟨C, hC⟩ := height_moments (η := η) hd hv hdl hlt hξ hh (p * 2) 1
  obtain ⟨H, hH, he, _⟩ := flowSolves_partExistence η d v l hd hv hdl hlt Ω P ξ hξ 0
    (fun _ => h) measurable_const (ae_of_all _ fun _ => hh)
    (by rw [MeasurableSpace.comap_const]; exact ProbabilityTheory.indep_bot_left _)
  rw [tendsto_iff_seq_tendsto]
  intro u hu
  let t (n : ℕ) := max 0 (min (u n) 1)
  have ht (n : ℕ) : t n ∈ Icc (0 : ℝ) 1 :=
    ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  have hclose : u =ᶠ[atTop] t := by
    filter_upwards [hu.eventually_mem (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0),
      (hu.mono_right nhdsWithin_le_nhds).eventually_lt_const zero_lt_one] with n hn h₁
    change u n = max 0 (min (u n) 1)
    rw [min_eq_left h₁.le, max_eq_right hn.le]
  have htlim : Tendsto t atTop (𝓝 (0 : ℝ)) :=
    (hu.mono_right nhdsWithin_le_nhds).congr' hclose
  have htwithin : Tendsto t atTop (𝓝[Ici 0] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨htlim, Eventually.of_forall fun n => (ht n).1⟩
  let F (n : ℕ) (ω : Ω) := (⨆ x, ‖H (t n) ω x - h x‖ₑ) ^ p
  have hsup (n : ℕ) (ω : Ω) : (⨆ x, ‖H (t n) ω x - h x‖ₑ) =
      ⨆ k : ℕ, ‖H (t n) ω (denseSeq Plane k) - h (denseSeq Plane k)‖ₑ := by
    apply le_antisymm _ (iSup_le (fun k => le_iSup _ (denseSeq Plane k)))
    refine iSup_le (fun x => (denseRange_denseSeq Plane).induction_on x ?_ ?_)
    · exact isClosed_le (((H (t n) ω).continuous.sub h.continuous).enorm) continuous_const
    · exact fun k => le_iSup (fun k : ℕ =>
        ‖H (t n) ω (denseSeq Plane k) - h (denseSeq Plane k)‖ₑ) k
  have hF (n : ℕ) : Measurable (F n) := by
    simp_rw [F, hsup]
    exact (Measurable.iSup fun k => (((ContinuousMap.measurable_eval (denseSeq Plane k)).comp
      (hH.measurable _ (ht n).1)).sub_const _).enorm).pow_const _
  have hFzero : ∀ᵐ ω ∂P, Tendsto (fun n => F n ω) atTop (𝓝 0) := by
    filter_upwards [hH.initial, hH.periodic, hH.continuousOn] with ω hi hper hct
    have hc := (hct 0 (by exact le_rfl)).tendsto.comp htwithin
    rw [hi] at hc
    let K := Metric.closedBall (0 : Plane) l.toReal
    have hku := (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp hc)
      K (isCompact_closedBall _ _)
    have hzero : Tendsto (fun n => ⨆ x, ‖H (t n) ω x - h x‖ₑ) atTop (𝓝 0) := by
      apply tendsto_order.2
      refine ⟨fun _ h => (not_lt_zero h).elim, fun ε hε => ?_⟩
      let δ := (min ε 1).toReal / 2
      have hfin : min ε 1 ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
      have hd : 0 < δ := div_pos (ENNReal.toReal_pos (lt_min hε zero_lt_one).ne' hfin)
        (by norm_num)
      have hdε : ENNReal.ofReal δ < ε := by
        refine lt_of_lt_of_le (b := min ε 1) ?_ (min_le_left _ _)
        rw [← ENNReal.ofReal_toReal hfin]
        have hδ := ENNReal.toReal_pos (lt_min hε zero_lt_one).ne' hfin
        exact (ENNReal.ofReal_lt_ofReal_iff hδ).mpr (by dsimp only [δ]; linarith only [hδ])
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp hku δ hd] with n hn
      refine (iSup_le (fun x => ?_)).trans_lt hdε
      have hx : torusRep l x ∈ K :=
        mem_closedBall_zero_iff.mpr (Tools.norm_torusRep_le hl hlt x)
      rw [← Tools.apply_torusRep (hper _ (ht n).1), ← Tools.apply_torusRep hh, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (by
        have hdist := hn _ hx
        rw [dist_comm, dist_eq_norm] at hdist
        exact hdist.le)
    simpa only [F, zero_pow hp] using (ENNReal.Tendsto.pow (n := p) hzero)
  have hFeq (n : ℕ) : F n =ᵐ[P] fun ω =>
      (⨆ x, ‖flow η d v ξ 0 (t n) h ω x - h x‖ₑ) ^ p :=
    (he (t n) (ht n).1).mono fun _ h => by simp only [F, h]
  let D := 2 ^ (p * 2) * (ENNReal.ofReal C + ENNReal.ofReal B ^ (p * 2))
  have hD (n : ℕ) : ∫⁻ ω, F n ω ^ 2 ∂P ≤ D := by
    rw [lintegral_congr_ae ((hFeq n).mono fun _ h => congrArg (fun x : ℝ≥0∞ => x ^ 2) h)]
    simp_rw [← pow_mul]
    refine (lintegral_mono (g := fun ω =>
      ((⨆ x, ‖flow η d v ξ 0 (t n) h ω x‖ₑ) + ENNReal.ofReal B) ^ (p * 2)) ?_).trans ?_
    · intro ω
      refine pow_le_pow_left' (iSup_le fun x => ?_) _
      refine enorm_sub_le.trans (add_le_add
        (le_iSup (fun x => ‖flow η d v ξ 0 (t n) h ω x‖ₑ) x) ?_)
      rw [← ofReal_norm, Real.norm_eq_abs]
      exact ENNReal.ofReal_le_ofReal (hB x)
    · exact (moment_add_const _ _).trans (mul_le_mul' le_rfl
        (add_le_add (hC _ (ht n)) le_rfl))
  have hlim := lintegral_zero_limit hF hFzero (C := D) (by dsimp only [D]; finiteness) hD
  have hlim' := hlim.congr' (Eventually.of_forall fun n => lintegral_congr_ae (hFeq n))
  exact hlim'.congr' (hclose.symm.mono fun n he => by
    simp only [Function.comp_apply, he])

end KPZ.Foundations.SmoothStart
