module

public import KPZ.Defs.Flow
import KPZ.Proofs.Sec05.HelfferSjostrand.Start.Trace
import KPZ.Proofs.Sec05.HelfferSjostrand.Start.Bounds
import KPZ.Proofs.Sec05.HelfferSjostrand.Start.Interpolate
import KPZ.Proofs.Sec05.HelfferSjostrand.Start.Periodic
import KPZ.Proofs.Closed.FoundationsFlowSolvesPartExistence
import KPZ.Proofs.Closed.FoundationsFlowBasic
import KPZ.Proofs.Foundations.Flow.Existence.Data
import KPZ.Proofs.Foundations.Flow.Existence.Jets
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Initial traces of the spatial derivatives

Finite-increment interpolation and the uniform moments near time zero
upgrade the initial trace of (2.2) to every spatial order.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology

namespace KPZ.Foundations.SmoothStart

variable {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ξ : NoiseSpace l → Ω → ℝ}

private theorem supremum_eq_countable {j : ℕ} {u : Height}
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) :
    (⨆ x, ‖iteratedFDeriv ℝ j u x‖ₑ) = FlowExistence.jetSup j u := by
  apply le_antisymm
  · exact iSup_le (fun x => by
      rw [← FlowExistence.spatialJet_apply j hu x]
      exact FlowExistence.enorm_spatialJet_le j u x)
  · unfold FlowExistence.jetSup
    exact iSup_le (fun n => by
      rw [FlowExistence.spatialJet_apply j hu]
      exact le_iSup (fun x => ‖iteratedFDeriv ℝ j u x‖ₑ) (denseSeq Plane n))

/-- For smooth `h`, `E[sup_x ‖D^j(H_t - h)(x)‖^p] → 0` as `t ↓ 0`, for every `j` and every integer
`p ≥ 1`. -/
public theorem jet_trace (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hlt : l < ⊤) (hξ : IsRegularWhiteNoise l ξ P) {h : Height} (hh : IsPeriodic l h)
    (hs : ContDiff ℝ (⊤ : ℕ∞) h) (p : ℕ) (hp : 1 ≤ p) (j : ℕ) :
    Tendsto (fun t : ℝ => ∫⁻ ω,
      (⨆ x, ‖iteratedFDeriv ℝ j (fun y => flow η d v ξ 0 t h ω y - h y) x‖ₑ) ^ p ∂P)
      (𝓝[>] 0) (𝓝 0) := by
  have hp₀ : p ≠ 0 := Nat.ne_of_gt hp
  have hl := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  obtain ⟨H, _, hHe, hHs⟩ := flowSolves_partExistence η d v l hd hv hdl hlt Ω P ξ hξ 0
    (fun _ => h) measurable_const (ae_of_all _ fun _ => hh)
    (by rw [MeasurableSpace.comap_const]; exact ProbabilityTheory.indep_bot_left _)
  let f (t : ℝ) (ω : Ω) : Height := flow η d v ξ 0 t h ω - h
  let Z (j : ℕ) (t : ℝ) (ω : Ω) := ⨆ x, ‖iteratedFDeriv ℝ j (f t ω) x‖ₑ
  have hb (t : ℝ) (ht : 0 ≤ t) := flowBasic η d v l hd hv hdl hlt Ω P ξ hξ 0 t ht
  have hflow (t : ℝ) (ht : 0 < t) :
      ∀ᵐ ω ∂P, ContDiff ℝ (⊤ : ℕ∞) (flow η d v ξ 0 t h ω) := by
    filter_upwards [hHe t ht.le, hHs] with ω he hsm
    exact he ▸ hsm t ht
  have hf (t : ℝ) (ht : 0 < t) : ∀ᵐ ω ∂P, ContDiff ℝ (⊤ : ℕ∞) (f t ω) :=
    (hflow t ht).mono fun _ hsm => hsm.sub hs
  have hZm (j : ℕ) (t : ℝ) (ht : 0 < t) : AEMeasurable (Z j t) P := by
    have hm : Measurable (f t) :=
      (((hb t ht.le).1.comp (measurable_const.prodMk measurable_id)).sub_const h)
    exact ((FlowExistence.measurable_jetSup j).comp hm).aemeasurable.congr
      ((hf t ht).mono fun _ he => (supremum_eq_countable he).symm)
  have hfin (j : ℕ) (t : ℝ) (ht : 0 < t) : ∀ᵐ ω ∂P, Z j t ω ≠ ∞ := by
    filter_upwards [hf t ht, (hb t ht.le).2.2.1] with ω hfω hper
    have hper' : IsPeriodic l (f t ω) := fun a ha x => by
      change flow η d v ξ 0 t h ω (x + a) - h (x + a) = flow η d v ξ 0 t h ω x - h x
      rw [(hper h hh).1 a ha, hh a ha]
    obtain ⟨C, _, hC⟩ := exists_jet_bound hl hlt hper' hfω j
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (iSup_le fun x => by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hC x))
  have hMom (j : ℕ) : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ t ∈ Ioc (0 : ℝ) 1,
      (∫⁻ ω, Z j t ω ^ p ∂P) ≤ C := by
    obtain ⟨B, _, hB⟩ := exists_jet_bound hl hlt hh hs j
    obtain ⟨D, hD⟩ := jet_moments (η := η) hd hv hdl hlt hξ hh hs j p 1
    refine ⟨2 ^ p * (ENNReal.ofReal D + ENNReal.ofReal B ^ p), by finiteness, fun t ht => ?_⟩
    refine (lintegral_mono_ae (g := fun ω =>
      ((⨆ x, ‖iteratedFDeriv ℝ j (flow η d v ξ 0 t h ω) x‖ₑ) + ENNReal.ofReal B) ^ p)
      ?_).trans ((moment_add_const _ _).trans (mul_le_mul' le_rfl
        (add_le_add (hD t ⟨ht.1.le, ht.2⟩) le_rfl)))
    filter_upwards [hflow t ht.1] with ω hsm
    refine pow_le_pow_left' (iSup_le (fun x => ?_)) _
    change ‖iteratedFDeriv ℝ j ((flow η d v ξ 0 t h ω : Plane → ℝ) - (h : Plane → ℝ)) x‖ₑ ≤ _
    rw [iteratedFDeriv_sub_apply (i := j) (hsm.of_le (by simp)).contDiffAt
      (hs.of_le (by simp)).contDiffAt]
    refine enorm_sub_le.trans (add_le_add
      (le_iSup (fun x => ‖iteratedFDeriv ℝ j (flow η d v ξ 0 t h ω) x‖ₑ) x) ?_)
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hB x)
  change Tendsto (fun t => ∫⁻ ω, Z j t ω ^ p ∂P) (𝓝[>] 0) (𝓝 0)
  induction j with
  | zero =>
    simpa only [Z, f, ← ofReal_norm, norm_iteratedFDeriv_zero, ContinuousMap.sub_apply] using
      height_trace (η := η) hd hv hdl hlt hξ hh p hp₀
  | succ j ih =>
    obtain ⟨C, hC, hCmom⟩ := hMom (j + 2)
    have hest (r : ℝ) (hr : 0 < r) (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) :
        (∫⁻ ω, Z (j + 1) t ω ^ p ∂P) ≤
          2 ^ p * ENNReal.ofReal (2 / r) ^ p * (∫⁻ ω, Z j t ω ^ p ∂P) +
            2 ^ p * ENNReal.ofReal r ^ p * C := by
      refine (lintegral_mono_ae (g := fun ω =>
        (2 ^ p * ENNReal.ofReal (2 / r) ^ p) * Z j t ω ^ p +
          (2 ^ p * ENNReal.ofReal r ^ p) * Z (j + 2) t ω ^ p) ?_).trans ?_
      · filter_upwards [hf t ht.1, hfin j t ht.1, hfin (j + 2) t ht.1] with ω hfω hlo hhi
        refine ((pow_le_pow_left' (jet_interpolate hfω j hr hlo hhi) p).trans
          (add_pow_bound _ _ _)).trans_eq ?_
        rw [mul_pow, mul_pow, mul_add, mul_assoc (2 ^ p), mul_assoc (2 ^ p)]
      · rw [lintegral_add_left' ((hZm _ _ ht.1).pow_const _ |>.const_mul _),
          lintegral_const_mul' _ _ (by finiteness), lintegral_const_mul' _ _ (by finiteness)]
        exact add_le_add le_rfl (mul_le_mul' le_rfl (hCmom t ht))
    apply tendsto_order.2
    refine ⟨fun _ h => (not_lt_zero h).elim, fun e he => ?_⟩
    let ε := (min e 1).toReal / 3
    have hfinε : min e 1 ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
    have hε : 0 < ε := div_pos (ENNReal.toReal_pos (lt_min he zero_lt_one).ne' hfinε)
      (by norm_num)
    have he₃ : ENNReal.ofReal ε + ENNReal.ofReal ε < e := by
      rw [← ENNReal.ofReal_add hε.le hε.le]
      refine lt_of_lt_of_le (b := min e 1) ?_ (min_le_left _ _)
      rw [← ENNReal.ofReal_toReal hfinε]
      have hpos := ENNReal.toReal_pos (lt_min he zero_lt_one).ne' hfinε
      exact (ENNReal.ofReal_lt_ofReal_iff hpos).mpr (by dsimp only [ε]; linarith only [hpos])
    have ht : Tendsto (fun r : ℝ => 2 ^ p * ENNReal.ofReal r ^ p * C) (𝓝[>] 0) (𝓝 0) := by
      have h := ENNReal.Tendsto.pow (n := p) ((ENNReal.continuous_ofReal.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))))
      rw [ENNReal.ofReal_zero, zero_pow hp₀] at h
      have h' := ENNReal.Tendsto.const_mul h
        (Or.inr (show (2 : ℝ≥0∞) ^ p ≠ ∞ by finiteness))
      rw [mul_zero] at h'
      simpa only [zero_mul] using ENNReal.Tendsto.mul_const h' (Or.inr hC)
    obtain ⟨r, hr, hrC⟩ := ((eventually_mem_nhdsWithin (s := Ioi (0 : ℝ))).and
      (ht.eventually_lt_const (ENNReal.ofReal_pos.mpr hε))).exists
    have hil : Tendsto
        (fun t => 2 ^ p * ENNReal.ofReal (2 / r) ^ p * ∫⁻ ω, Z j t ω ^ p ∂P)
        (𝓝[>] 0) (𝓝 0) := by
      simpa only [mul_zero] using ENNReal.Tendsto.const_mul ih (Or.inr (by finiteness))
    have ht' : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)
    have ht₁ : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioc 0 1 :=
      ((eventually_mem_nhdsWithin (s := Ioi (0 : ℝ))).and ht').mono
        fun t ht => ⟨show 0 < t from ht.1, ht.2.le⟩
    filter_upwards [ht₁, hil.eventually_lt_const (ENNReal.ofReal_pos.mpr hε)] with t ht he'
    exact (hest r hr t ht).trans_lt ((ENNReal.add_lt_add he' hrC).trans he₃)

end KPZ.Foundations.SmoothStart
