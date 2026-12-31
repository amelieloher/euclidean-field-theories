module

public import KPZ.Statements.Foundations.Equation
public import KPZ.Statements.Foundations.Kernel
import KPZ.Proofs.Foundations.Flow.Existence.Version
import KPZ.Proofs.Foundations.Flow.Existence.InitialContinuity
import KPZ.Proofs.Foundations.Flow.Existence.InitialTrace
import KPZ.Proofs.Foundations.Flow.Primitive
import KPZ.Proofs.Foundations.Flow.Basic.Reconstruction
import Mathlib.Topology.Order.LeftRight

/-!
# Existence for the integrated KPZ equation

The equation is that of Section 2. At every prescribed time the
solution agrees with the bridge formula of Section 8.2.
The construction uses the tested equation at positive times, the
continuous noise primitive, and the short-time trace and comparison
for the initial value in Step 1 of the proof of Proposition 5.1.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Interval Laplacian Topology

namespace KPZ.Foundations

open FlowExistence

public theorem flowSolves_partExistence_of (h1 : FlowWeak.Stmt) (h2 : FlowSmoothing.Stmt)
    (h3 : FlowBasic.Stmt) : FlowSolves.partExistence.Stmt := by
  classical
  intro η d v l hd hv hdl hlt Ω _ P _ ξ hξ s h hh hper hind
  obtain ⟨W, hWm, _, hW, hWr⟩ := noisePrimitive η d v l hd hv hdl hlt Ω P ξ hξ
  obtain ⟨Y⟩ := exists_positiveSolution h1 h2 h3 hd hv hdl hlt hξ hh hper hind W hWm hW hWr
  let H (t : ℝ) (ω : Ω) : Height := if s < t then Y.height (t, ω) else h ω
  have hH (t : ℝ) (ht : s < t) (ω : Ω) : H t ω = Y.height (t, ω) := by
    simp only [H, ite_eq_left ht]
  have hi (ω : Ω) : H s ω = h ω := by simp only [H, lt_irrefl, ite_false]
  have hsm : ∀ᵐ ω ∂P, ∀ t, s < t → ContDiff ℝ (⊤ : ℕ∞) (H t ω) :=
    Eventually.of_forall fun ω t ht => by rw [hH t ht]; exact Y.smooth _
  refine ⟨H, ⟨?_, ?_, Eventually.of_forall hi, ?_, ?_, ?_, ?_⟩, ?_, hsm⟩
  · intro t _
    by_cases ht : s < t
    · have hHt : H t = fun ω => Y.height (t, ω) := funext (hH t ht)
      rw [hHt]
      exact Y.measurable_height.comp (measurable_const.prodMk measurable_id)
    · simpa only [H, ite_eq_right ht] using hh
  · filter_upwards [hper] with ω hw t ht
    rcases ht.eq_or_lt with rfl | ht
    · rw [hi]
      exact hw
    · rw [hH t ht]
      exact Y.periodic _
  · let τ (n : ℕ) := (1 / 4 : ℝ) ^ n
    let q (n : ℕ) := s + τ n
    have hq (n : ℕ) : s < q n := lt_add_of_pos_right _ (by dsimp [τ]; positivity)
    have hqt : Tendsto q atTop (𝓝 s) := by
      have hτ : Tendsto τ atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      simpa only [q, add_zero] using hτ.const_add s
    have htrace := ae_uniform_initial_trace (η := η) h3 hd hv hdl hlt hξ s h hper
    have hYeq := ae_all_iff.2 (fun n => Y.ae_eq (q n) (hq n))
    have hl := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
    filter_upwards [hper, htrace, hYeq, hWr, Y.equation] with ω hp ht he hwr hye
    have hy : Tendsto (fun t => Y.height (t, ω)) (𝓝[>] s) (𝓝 (h ω)) :=
      tendsto_initial_of_uniform_trace hl hlt hp (fun t _ => Y.periodic (t, ω))
        (fun t _ => Y.smooth (t, ω)) (Y.jets_continuous ω) hwr.1 hwr.2.1 hwr.2.2 hye
        hq hqt (fun ε hε => (ht ε hε).mono fun n hn x => by
          rw [he n]
          exact hn x)
    intro t hts
    rcases hts.eq_or_lt with rfl | hts
    · apply continuousWithinAt_Ioi_iff_Ici.mp
      rw [ContinuousWithinAt, hi]
      have hnear : ∀ᶠ t in 𝓝[>] s, t ∈ Ioi s := self_mem_nhdsWithin
      exact hy.congr' (hnear.mono fun t ht => (hH t ht ω).symm)
    · have hcont : ContinuousOn (fun t => Y.height (t, ω)) (Ioi s) :=
        ContinuousMap.continuousOn_of_continuousOn_uncurry _
          (continuousOn_height_eval (D := Ioi s) (Y := fun t => Y.height (t, ω))
            (Y.jets_continuous ω 0))
      refine ((hcont.continuousAt (Ioi_mem_nhds hts)).continuousWithinAt).congr_of_eventuallyEq ?_ (hH t hts ω)
      have hnear : ∀ᶠ u in 𝓝 t, u ∈ Ioi s := Ioi_mem_nhds hts
      exact (hnear.filter_mono nhdsWithin_le_nhds).mono fun u hu => hH u hu ω
  · exact hsm.mono fun _ hw t ht => (hw t ht).of_le (by simp)
  · exact Eventually.of_forall fun ω j _ => (Y.jets_continuous ω j).congr fun p hp => by
      rw [hH p.1 hp.1 ω]
  · intro r t hr hrt
    filter_upwards [Y.equation, hW r t hrt] with ω hEq hWω x
    rw [hH r hr ω, hH t (hr.trans_le hrt) ω, ← hWω x]
    have hInt : (∫ q in r..t, kpzDrift (pairPotential η d v 0) (H q ω) x) =
        ∫ q in r..t, kpzDrift (pairPotential η d v 0) (Y.height (q, ω)) x := by
      apply intervalIntegral.integral_congr
      intro q hq
      rw [uIcc_of_le hrt] at hq
      change kpzDrift (pairPotential η d v 0) (H q ω) x =
        kpzDrift (pairPotential η d v 0) (Y.height (q, ω)) x
      rw [hH q (hr.trans_le hq.1) ω]
    have Hq := hEq r t hr (hr.trans_le hrt) x
    rw [← hInt] at Hq
    exact Hq
  · intro t ht
    rcases ht.eq_or_lt with rfl | ht
    · exact Eventually.of_forall fun ω => (hi ω).trans (FlowProof.flow_diagonal ξ s (h ω) ω).symm
    · exact (Y.ae_eq t ht).mono fun ω he => (hH t ht ω).trans he

end KPZ.Foundations
