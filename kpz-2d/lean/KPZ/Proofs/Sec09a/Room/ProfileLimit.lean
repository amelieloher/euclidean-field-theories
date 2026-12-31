module

public import KPZ.Proofs.Sec09a.Room.Median
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Passing the profile bound to the limit

The strict deviation event for the limiting profile is eventually contained
in the corresponding deviation events of the finite profiles
(Step 1 of the proof of Lemma 9.15).
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace KPZ.Room

/-- A uniform strict-deviation bound survives passage to an increasing supremum. -/
public theorem profile_tail_iSup {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {F : ℕ → Ω → ℝ} (hm : ∀ i, Measurable (F i))
    (hmono : ∀ ω, Monotone fun i => F i ω) (hb : ∀ ω, BddAbove (range fun i => F i ω))
    {u q : ℝ} (hq : 0 ≤ q)
    (ht : ∀ i, P.real {ω | u < |F i ω - lowerMedian P (F i)|} ≤ q) :
    let Y : Ω → ℝ := fun ω => ⨆ i, F i ω
    P.real {ω | u < |Y ω - lowerMedian P Y|} ≤ q := by
  let Y : Ω → ℝ := fun ω => ⨆ i, F i ω
  let E (i : ℕ) : Set Ω := {ω | u < |F i ω - lowerMedian P (F i)|}
  let G (N : ℕ) : Set Ω := ⋂ i : ℕ, ⋂ (_ : N ≤ i), E i
  have hG : Monotone G := by
    intro N N' hN ω hw
    simp only [G, mem_iInter] at hw ⊢
    exact fun i hi => hw i (hN.trans hi)
  have he : {ω | u < |Y ω - lowerMedian P Y|} ⊆ ⋃ N, G N := by
    intro ω hw
    have hlim := (tendsto_atTop_ciSup (hmono ω) (hb ω)).sub
      (lowerMedian_iSup_of_monotone P hm hmono hb)
    have hlim' := hlim.abs
    change u < |Y ω - lowerMedian P Y| at hw
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim'.eventually (Ioi_mem_nhds hw))
    exact mem_iUnion.mpr ⟨N, mem_iInter.mpr fun i => mem_iInter.mpr fun hi => hN i hi⟩
  have hbound (N : ℕ) : P (G N) ≤ ENNReal.ofReal q := by
    refine (measure_mono (show G N ⊆ E N from fun _ h => mem_iInter.mp
      (mem_iInter.mp h N) le_rfl)).trans ?_
    exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hq).mpr (ht N)
  have hmeasure : P {ω | u < |Y ω - lowerMedian P Y|} ≤ ENNReal.ofReal q :=
    (measure_mono he).trans (hG.measure_iUnion.trans_le (iSup_le hbound))
  exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top P _) hq).mp hmeasure

/-- The increasing maxima of finite initial segments exhaust a bounded sequence. -/
public theorem finite_profile_exhaustion {Ω : Type} {F : ℕ → Ω → ℝ}
    (hb : ∀ ω, BddAbove (range fun i => F i ω)) :
    let V (n : ℕ) (ω : Ω) : ℝ := ⨆ j : Fin (n + 1), F j ω
    (∀ ω, Monotone fun n => V n ω) ∧ (∀ ω, BddAbove (range fun n => V n ω)) ∧
    ∀ ω, (⨆ n, V n ω) = ⨆ j, F j ω := by
  let V (n : ℕ) (ω : Ω) : ℝ := ⨆ j : Fin (n + 1), F j ω
  have hle (ω : Ω) (n : ℕ) : V n ω ≤ ⨆ j, F j ω :=
    ciSup_le fun j => le_ciSup (hb ω) j
  have hbounded (ω : Ω) : BddAbove (range fun n => V n ω) :=
    ⟨_, forall_mem_range.mpr (hle ω)⟩
  refine ⟨fun ω n m hnm => ?_, hbounded, fun ω => ?_⟩
  · exact ciSup_le fun j =>
      le_ciSup (Finite.bddAbove_range (fun j : Fin (m + 1) => F j ω))
        (Fin.castLE (Nat.succ_le_succ hnm) j)
  · refine le_antisymm (ciSup_le (hle ω)) (ciSup_le fun j => ?_)
    exact (le_ciSup (Finite.bddAbove_range (fun i : Fin (j + 1) => F i ω))
      (Fin.last j)).trans (le_ciSup (hbounded ω) j)

end KPZ.Room
