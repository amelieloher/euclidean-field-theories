module

public import SigmaModel.Statements.Cal.SmoothingSteps
public import SigmaModel.Proofs.Hist.Moments.Closed.HistoryMoments
public import SigmaModel.Proofs.Hist.ObservationKernel.Tools
public import SigmaModel.Proofs.Grad.HistoryCoupling.Undo
public import SigmaModel.Proofs.Hist.Normalisation.Proof

/-!
# Undoing the history moves a patch rarely, P2:L4915 (for `CalCancelLocalisation`)

The joint law of the residual field and the history has the residual field as its first
marginal, and the reverse history changes some spin of a finite set of sites with
probability at most the size of the set times `B exp(-c b)`.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.CalCancelLocalisation

open Compact Stiff Cal Hist

/-- The joint reverse law of one step of the finer chain, at strong coupling. -/
theorem history_patch (r : Rules) (hr : r.Valid) :
    ∃ B c b₀ : ℝ, 0 < B ∧ 0 < c ∧ 1 ≤ b₀ ∧
      ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs), r.ChainInput D →
      ∀ i : Fin s.J, b₀ ≤ D.b i.val →
      let _ := (D.steps true i).order
      let h := (D.steps true i).data.weights ∅
      ∀ V : Config (s.grid hs true i).Y s.n,
        IsProbabilityMeasure (Cal.residual D r i V) →
        (∀ᵐ q ∂Cal.residual D r i V, q ∈ chart r.t.τ) →
        let J := (s.grid hs true i).reverseJoint r.φ r.t (D.b i.val)
          ((D.laws true).U i.castSucc) ((D.laws true).centres i) h V
        IsProbabilityMeasure J ∧
          J.map (fun z : (Config (s.grid hs true i).X s.n × Config (s.grid hs true i).Y s.n) ×
            (D.steps true i).data.Collection => z.1.1) = Cal.residual D r i V ∧
          Measurable (fun z : (Config (s.grid hs true i).X s.n ×
            Config (s.grid hs true i).Y s.n) × (D.steps true i).data.Collection =>
              h.undo z.1 z.2) ∧
          ∀ Z : Finset (s.grid hs true i).X,
            J {z : (Config (s.grid hs true i).X s.n × Config (s.grid hs true i).Y s.n) ×
                (D.steps true i).data.Collection | ∃ x ∈ Z, h.undo z.1 z.2 x ≠ z.1.1 x} ≤
              ENNReal.ofReal (Z.card * (B * Real.exp (-c * D.b i.val))) := by
  obtain ⟨hn3, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hα, -, -, -, -, -, -, -, -,
    -, -, -, -, -, hCmove, hcDrop, hcPath, -⟩ := hr
  obtain ⟨B, c, b₀, hB, hc, hb₀, hmom⟩ := HistoryMoments.proof r.n hn3 r.α hα r.Cmove r.Pmove
    r.cDrop r.cPath r.s₀ hCmove hcDrop hcPath 1 le_rfl
  refine ⟨B, c, b₀, hB, hc, hb₀, ?_⟩
  intro s hs D hD i hb
  obtain ⟨hsn, -, -, -, -, -, hHE, -, hOB, -, -, -, radius, hHI⟩ := hD
  intro _ h V hν hchart J
  obtain ⟨rp, rs, hstep, -, hpb, hZ⟩ := (hHE true).2.2.1 i
  have hin := ((hHI true).2.1 i).incoming
  have hleg : (s.grid hs true i).Legal := (hOB true i).1
  have hR : 3 ≤ (s.grid hs true i).coarse := hleg.1
  have hn : 3 ≤ s.n := hsn ▸ hn3
  have hmom' := by
    rw [← hsn] at hmom
    exact hmom
  have hnormal := HistoryNormalisation.proof s.n hn r.Cmove r.Pmove r.cDrop r.cPath hCmove
    hcDrop hcPath _ hR _ _ _ (D.steps true i).data rp rs ∅ MeasurableSet.empty
  obtain ⟨hfin, -, hw, hu, -, hfib⟩ := hnormal
  have hdchart : ∀ q ∈ chart r.t.τ, (q, V) ∈ (D.steps true i).data.chart := fun q hq => by
    rw [hstep.2.2.2.1]
    exact hq
  have hjm : Measurable fun q => h.joint (q, V) :=
    (HistoryObservationKernel.measurable_joint h hw).comp measurable_prodMk_right
  obtain ⟨ν, eν⟩ : ∃ ν : Measure (Config (s.grid hs true i).X s.n), ν = Cal.residual D r i V :=
    ⟨_, rfl⟩
  have hν1 : IsProbabilityMeasure ν := eν ▸ hν
  have hchart1 : ∀ᵐ q ∂ν, q ∈ chart r.t.τ := by
    rw [eν]
    exact hchart
  have hJ : J = ν.bind fun q => h.joint (q, V) := by
    rw [eν]
    unfold Cal.residual
    rw [hZ]
    rfl
  have hfibre : ∀ q ∈ chart r.t.τ, IsProbabilityMeasure (h.law (q, V)) := fun q hq =>
    (hfib (q, V) (hdchart q hq)).2.2.1
  have hu' : Measurable fun z : (Config (s.grid hs true i).X s.n ×
      Config (s.grid hs true i).Y s.n) × (D.steps true i).data.Collection => h.undo z.1 z.2 := hu
  have hm : Measurable fun z : (Config (s.grid hs true i).X s.n ×
      Config (s.grid hs true i).Y s.n) × (D.steps true i).data.Collection => z.1.1 :=
    measurable_fst.comp measurable_fst
  have hmarg : J.map (fun z => z.1.1) = ν := by
    refine Measure.ext fun A hA => ?_
    rw [Measure.map_apply hm hA, hJ, Measure.bind_apply (hm hA) hjm.aemeasurable,
      ← lintegral_indicator_one hA]
    refine lintegral_congr_ae (hchart1.mono fun q hq => ?_)
    have h1 := HistoryObservationKernel.joint_preimage_fst h (q, V) (hfibre q hq)
      (B := Prod.fst ⁻¹' A) (measurable_fst hA)
    refine h1.trans ?_
    by_cases hqA : q ∈ A
    · exact (Set.indicator_of_mem (show (q, V) ∈ Prod.fst ⁻¹' A from hqA) 1).trans
        (Set.indicator_of_mem hqA 1).symm
    · exact (Set.indicator_of_notMem (show (q, V) ∉ Prod.fst ⁻¹' A from hqA) 1).trans
        (Set.indicator_of_notMem hqA 1).symm
  have hJprob : IsProbabilityMeasure J := by
    refine ⟨?_⟩
    have h1 : J.map (fun z => z.1.1) Set.univ = 1 := by
      rw [hmarg]
      exact measure_univ
    rwa [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ] at h1
  refine ⟨hJprob, hmarg.trans eν, hu', fun Z => ?_⟩
  have hbad : MeasurableSet {z : (Config (s.grid hs true i).X s.n ×
      Config (s.grid hs true i).Y s.n) × (D.steps true i).data.Collection |
      ∃ x ∈ Z, h.undo z.1 z.2 x ≠ z.1.1 x} := by
    have he : {z : (Config (s.grid hs true i).X s.n × Config (s.grid hs true i).Y s.n) ×
        (D.steps true i).data.Collection | ∃ x ∈ Z, h.undo z.1 z.2 x ≠ z.1.1 x} =
        ⋃ x ∈ Z, {z | h.undo z.1 z.2 x = z.1.1 x}ᶜ := by
      ext z
      simp
    rw [he]
    refine Finset.measurableSet_biUnion Z fun x _ => (measurableSet_eq_fun ?_ ?_).compl
    · exact (measurable_pi_apply x).comp hu'
    · exact (measurable_pi_apply x).comp hm
  rw [hJ, Measure.bind_apply hbad hjm.aemeasurable]
  refine (lintegral_mono_ae (g := fun _ => ENNReal.ofReal
    (Z.card * (B * Real.exp (-c * D.b i.val)))) (hchart1.mono fun q hq => ?_)).trans
    (by rw [lintegral_const, measure_univ, mul_one])
  have := hfibre q hq
  have hae := (hfib (q, V) (hdchart q hq)).2.2.2
  change (h.law (q, V)).map (fun γ => ((q, V), γ)) _ ≤ _
  rw [Measure.map_apply measurable_prodMk_left hbad]
  have hx : ∀ x, h.law (q, V) {γ | h.undo (q, V) γ x ≠ q x} ≤
      ENNReal.ofReal (B * Real.exp (-c * D.b i.val)) := by
    intro x
    have : IsProbabilityMeasure ((D.steps true i).data.π ∅ (q, V)) := hfibre q hq
    have hmove := GradHistoryCoupling.measure_moved_le rp (q, V) hae x
    have hbound := hmom' _ hR _ _ _ (D.steps true i).data (by rw [hpb]; exact hb) rp rs hin ∅
      MeasurableSet.empty (q, V) (hdchart q hq) ((D.steps true i).data.block x)
    rw [hpb] at hbound
    exact hmove.trans (ENNReal.ofReal_le_ofReal hbound)
  have hsub : Prod.mk (q, V) ⁻¹' {z : (Config (s.grid hs true i).X s.n ×
      Config (s.grid hs true i).Y s.n) × (D.steps true i).data.Collection |
      ∃ x ∈ Z, h.undo z.1 z.2 x ≠ z.1.1 x} = ⋃ x ∈ Z, {γ | h.undo (q, V) γ x ≠ q x} := by
    ext γ
    simp
  rw [hsub]
  refine (measure_biUnion_finset_le Z _).trans ?_
  refine (Finset.sum_le_sum fun x _ => hx x).trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_natCast]

end SigmaModel.CalCancelLocalisation
