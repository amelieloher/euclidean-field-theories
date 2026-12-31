module

public import KPZ.Statements.Foundations.Stationary
public import KPZ.Statements.Foundations.Equation
public import KPZ.Statements.Foundations.FlowLaw
public import KPZ.Statements.Foundations.Kernel
import KPZ.Proofs.Closed.FoundationsFlowBasic
import KPZ.Proofs.Closed.FoundationsFlowLaw
import KPZ.Proofs.Foundations.Flow.Pullback.Laws
import KPZ.Proofs.Foundations.Flow.Tools
import KPZ.Proofs.Foundations.Flow.WholeLine.Solution
import KPZ.Proofs.Foundations.Flow.WholeLine.Uniqueness
import KPZ.Proofs.Foundations.StationaryShift.Geometry

/-!
# The stationary KPZ solution on the whole line

Starting with the centred pullback at each time `-n`, normalize the resulting
solutions at time zero. Uniqueness of the initial-value problem identifies
them on their overlaps. This constructs the whole-line solution on the given
noise, as required by the formulation of the stationary solution from
Section 7.1 and Step 1 of the proof of Theorem 11.1.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.Foundations

open Pullback WholeLine

private theorem pullback_stationary (h1 : StationaryPullback.Stmt)
    {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞} (hd : 0 < d) (hv : 0 ≤ v)
    (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤) :
    ∃ μ : Measure Height, IsStationaryLaw η d v l μ ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
    ∃ Z : ℝ → Ω → Height, (∀ t, Measurable (Z t)) ∧
      (∀ t, ∀ᵐ ω ∂P, IsPeriodic l (Z t ω) ∧ cellMean l (Z t ω) = 0) ∧
      (∀ t, P.map (Z t) = μ) ∧
      (∀ t, ∃ φ : Ω → Height,
        Measurable[noiseSigma ξ (Iic t ×ˢ univ)] φ ∧ Z t =ᵐ[P] φ) ∧
      ∀ s t, s < t → ∀ᵐ ω ∂P, Z t ω = center l (flow η d v ξ s t (Z s ω) ω) := by
  obtain ⟨μ, hμ, hpull⟩ := h1 η d v l hd hv hdl hlt
  refine ⟨μ, ⟨hμ, ?_, ?_⟩, hpull⟩
  · have hl := lt_of_lt_of_le (ENNReal.ofReal_pos.2 hd) hdl
    obtain ⟨Ω, mΩ, P, ξ, hP, hξ⟩ := regular_noise_exists l hl
    let := mΩ
    let := hP
    obtain ⟨Z, hZ, hp, hm, _, _⟩ := hpull Ω P ξ hξ
    rw [← hm 0]
    have hb := heightBasics l hl hlt
    exact (ae_map_iff (p := fun h : Height => IsPeriodic l h ∧ cellMean l h = 0)
      (hZ 0).aemeasurable (hb.2.2.2.1.inter (hb.1.measurable (measurableSet_singleton 0)))).2 (hp 0)
  · intro Ω mΩ P hP ξ hξ U hU hUmap hUi t ht
    obtain ⟨Z, hZ, hp, hm, hPast, hFlow⟩ := hpull Ω P ξ hξ
    have hc := centered_flow_law (η := η) flowBasic flowLaw hd hv hdl hlt hξ hξ ht.le
      (hZ 0) hU ((hm 0).trans hUmap.symm) ((hp 0).mono fun _ hz => hz.1)
      (past_indep hξ (hPast 0)) hUi
    simp only [zero_add] at hc
    exact hc.symm.trans ((Measure.map_congr (EventuallyEq.symm (hFlow 0 t ht))).trans (hm t))

private theorem glue {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : NoiseSpace l → Ω → ℝ} {Z : ℝ → Ω → Height} {U : ℕ → ℝ → Ω → Height}
    (h4 : FlowSolves.partUniqueness.Stmt) (hd : 0 < d) (hv : 0 ≤ v)
    (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤) (hξ : IsRegularWhiteNoise l ξ P)
    (hZper : ∀ t, ∀ᵐ ω ∂P, IsPeriodic l (Z t ω))
    (hZflow : ∀ s t, s < t → ∀ᵐ ω ∂P, Z t ω = center l (flow η d v ξ s t (Z s ω) ω))
    (hU : ∀ n : ℕ, IsKPZSolution η d v ξ P (-(n : ℝ)) (Z (-(n : ℝ))) (U n))
    (hUf : ∀ (n : ℕ) t, -(n : ℝ) ≤ t →
      ∀ᵐ ω ∂P, U n t ω = flow η d v ξ (-(n : ℝ)) t (Z (-(n : ℝ)) ω) ω) :
    ∃ H : ℝ → Ω → Height, (∀ t, Measurable (H t)) ∧
      (∀ n : ℕ, IsKPZSolution η d v ξ P (-(n : ℝ)) (H (-(n : ℝ))) H) ∧
      (∀ t, ∀ᵐ ω ∂P, center l (H t ω) = Z t ω) ∧
      (∀ s t, s < t → ∀ᵐ ω ∂P, H t ω = flow η d v ξ s t (H s ω) ω) ∧
      ∀ᵐ ω ∂P, cellMean l (H 0 ω) = 0 := by
  classical
  let a (n : ℕ) : ℝ := -(n : ℝ)
  have ha (n : ℕ) : a n ≤ 0 := neg_nonpos.mpr (Nat.cast_nonneg n)
  have hl := lt_of_lt_of_le (ENNReal.ofReal_pos.2 hd) hdl
  let c (n : ℕ) (ω : Ω) := -cellMean l (U n 0 ω)
  let V (n : ℕ) (t : ℝ) (ω : Ω) := U n t ω + ContinuousMap.const Plane (c n ω)
  have hVm (n : ℕ) (t : ℝ) (ht : a n ≤ t) : Measurable (V n t) :=
    ((hU n).measurable t ht).add ((ContinuousMap.continuous_const' (X := Plane)).measurable.comp
      (((heightBasics l hl hlt).1.measurable.comp ((hU n).measurable 0 (ha n))).neg))
  have hV0 (n : ℕ) (ω : Ω) : V n 0 ω = center l (U n 0 ω) := by
    ext x
    change U n 0 ω x + -cellMean l (U n 0 ω) = U n 0 ω x - cellMean l (U n 0 ω)
    rw [sub_eq_add_neg]
  have hcompat (n m : ℕ) (hnm : n ≤ m) : ∀ᵐ ω ∂P, ∀ t, a n ≤ t → V n t ω = V m t ω := by
    rcases hnm.eq_or_lt with rfl | hnm
    · exact ae_of_all _ fun _ _ _ => rfl
    have hanm : a m < a n := neg_lt_neg (Nat.cast_lt.mpr hnm)
    let W (t : ℝ) (ω : Ω) :=
      U m t ω + ContinuousMap.const Plane (-cellMean l (U m (a n) ω))
    have hWm (t : ℝ) (ht : a n ≤ t) : Measurable (W t) :=
      ((hU m).measurable t (hanm.le.trans ht)).add
        ((ContinuousMap.continuous_const' (X := Plane)).measurable.comp
          (((heightBasics l hl hlt).1.measurable.comp ((hU m).measurable _ hanm.le)).neg))
    have hW : IsKPZSolution η d v ξ P (a n) (Z (a n)) W := by
      have hw := solution_restrict_add (hU m) hanm.le hWm (ae_of_all _ fun _ _ _ => rfl)
      refine { hw with initial := ?_ }
      filter_upwards [hUf m (a n) hanm.le, hZflow (a m) (a n) hanm] with ω hf hz
      have he : W (a n) ω = center l (U m (a n) ω) := by
        ext x
        change U m (a n) ω x + -cellMean l (U m (a n) ω) = _
        rw [← sub_eq_add_neg]
        rfl
      rw [he, hf, ← hz]
    have he := h4 η d v l hd hv hdl hlt Ω P ξ (a n) (Z (a n)) (U n) W (hU n) hW
    filter_upwards [he] with ω heω t ht
    have he0 := heω 0 (ha n)
    have h0 := congrArg (center l) he0
    change center l (U n 0 ω) =
      center l (U m 0 ω + ContinuousMap.const Plane (-cellMean l (U m (a n) ω))) at h0
    rw [KPZ.Foundations.StationaryShift.center_add hl hlt] at h0
    have htx (r : ℝ) (hr : a n ≤ r) (x : Plane) :
        U n r ω x = U m r ω x - cellMean l (U m (a n) ω) := by
      simpa only [W, ContinuousMap.add_apply, ContinuousMap.const_apply, ← sub_eq_add_neg]
        using congrArg (fun f : Height => f x) (heω r hr)
    have hc := congrArg (fun f : Height => f (0 : Plane)) h0
    change U n 0 ω 0 - cellMean l (U n 0 ω) = U m 0 ω 0 - cellMean l (U m 0 ω) at hc
    ext x
    change U n t ω x + -cellMean l (U n 0 ω) = U m t ω x + -cellMean l (U m 0 ω)
    linarith only [htx t ht x, htx 0 (ha n) 0, hc]
  have hco : ∀ᵐ ω ∂P, ∀ n m : ℕ, n ≤ m → ∀ t, a n ≤ t → V n t ω = V m t ω :=
    ae_all_iff.mpr fun n => ae_all_iff.mpr fun m => by
      by_cases h : n ≤ m
      · exact (hcompat n m h).mono fun _ hw _ => hw
      · exact ae_of_all _ fun _ hn => (h hn).elim
  have hstart (t : ℝ) : ∃ n : ℕ, a n ≤ t :=
    let ⟨n, hn⟩ := exists_start_lt t
    ⟨n, hn.le⟩
  let N (t : ℝ) := (hstart t).choose
  have hN (t : ℝ) : a (N t) ≤ t := (hstart t).choose_spec
  let H (t : ℝ) := V (N t) t
  have hHm (t : ℝ) : Measurable (H t) := hVm (N t) t (hN t)
  have hHV (n : ℕ) : ∀ᵐ ω ∂P, ∀ t, a n ≤ t → H t ω = V n t ω := by
    filter_upwards [hco] with ω hc t ht
    rcases le_total (N t) n with hn | hn
    · exact hc _ _ hn t (hN t)
    · exact (hc _ _ hn t ht).symm
  refine ⟨H, hHm, ?_, ?_, ?_, ?_⟩
  · intro n
    exact solution_restrict_add (hU n) le_rfl (fun t _ => hHm t) (hHV n)
  · intro t
    obtain ⟨n, hn⟩ := exists_start_lt t
    filter_upwards [hHV n, hUf n t hn.le, hZflow (a n) t hn] with ω hH hf hz
    rw [hH t hn.le]
    change center l (U n t ω + ContinuousMap.const Plane (c n ω)) = Z t ω
    rw [KPZ.Foundations.StationaryShift.center_add hl hlt, hf, ← hz]
  · intro s t hst
    obtain ⟨n, hn⟩ := exists_start_lt s
    have hbasic := flowBasic η d v l hd hv hdl hlt Ω P ξ hξ (a n) s hn.le
    have hshift := (flowBasic η d v l hd hv hdl hlt Ω P ξ hξ s t hst.le).2.2.1
    filter_upwards [hHV n, hUf n s hn.le, hUf n t (hn.trans hst).le, hZper (a n),
      hbasic.2.2.1, hbasic.2.2.2.2.1 t hst.le, hshift] with ω hH hs ht hp hper hsem hc
    rw [hH s hn.le, hH t (hn.trans hst).le]
    change U n t ω + ContinuousMap.const Plane (c n ω) =
      flow η d v ξ s t (U n s ω + ContinuousMap.const Plane (c n ω)) ω
    have hps : IsPeriodic l (U n s ω) := hs ▸ (hper _ hp).1
    rw [(hc _ hps).2.1, hs, hsem _ hp, ← ht]
  · filter_upwards [hHV 0] with ω hH
    rw [hH 0 (ha 0), hV0, mean_center hl hlt]

public theorem stationarySolution_of (h1 : StationaryPullback.Stmt)
    (h3 : FlowSolves.partExistence.Stmt) (h4 : FlowSolves.partUniqueness.Stmt)
    (h5 : FlowSmoothing.Stmt) : StationarySolution.Stmt := by
  intro η d v l hd hv hdl hlt Ω mΩ P hP ξ hξ
  refine ⟨?_, fun H H' hH hH' => solution_unique h5 hd hv hdl hlt hξ hH hH'⟩
  obtain ⟨μ, hμ, hpull⟩ := pullback_stationary h1 (η := η) hd hv hdl hlt
  obtain ⟨Z, hZm, hZp, hZl, hZpast, hZflow⟩ := hpull Ω P ξ hξ
  have hstarts (n : ℕ) := h3 η d v l hd hv hdl hlt Ω P ξ hξ (-(n : ℝ)) (Z (-(n : ℝ)))
    (hZm _) ((hZp _).mono fun _ h => h.1) (past_indep hξ (hZpast _))
  choose U hU hUf _ using hstarts
  obtain ⟨H, hHm, hHs, hHz, hHf, hH0⟩ := glue h4 hd hv hdl hlt hξ
    (fun t => (hZp t).mono fun _ h => h.1) hZflow hU hUf
  refine ⟨H, ⟨hHm, hHs, ?_, ?_, hHf, hH0⟩⟩
  · intro t
    rw [(Measure.map_congr (hHz t)).trans (hZl t)]
    exact hμ
  · intro t
    obtain ⟨φ, hφ, hφe⟩ := hZpast t
    exact ⟨φ, hφ, EventuallyEq.trans (hHz t) hφe⟩

end KPZ.Foundations
