module

import KPZ.Proofs.Sec09a.ForecastTwo.BoxEvent
public import KPZ.Proofs.Sec09b.Partition.Lattice
import KPZ.Proofs.Foundations.NoiseLaws.NoiseIndependence
import KPZ.Proofs.Sec09a.Box.Slabs
import KPZ.Proofs.Sec09a.Box.Select
import KPZ.Proofs.Foundations.Law.Invariance
import KPZ.Proofs.Foundations.Locality.Series
import KPZ.Proofs.Foundations.TwoEnded.Convex

/-!
# Marks on disjoint slabs

The box event and its time-shifted law in Step 1 of the proof of Lemma 9.19.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.Partition

/-- Measurable versions of the prescribed mark events, with a bound on the joint
probability of any list prescribing at most one mark per slab. -/
public theorem exists_partition_marks {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : NoiseSpace ⊤ → Ω → ℝ} (hξ : IsRegularWhiteNoise ⊤ ξ P)
    {η : Mollifier} {d v : ℝ} (hd : 0 < d) (hv : 0 ≤ v) {s r z C c : ℝ}
    (hs : 4 ≤ s) (hr : 0 ≤ r) (n : ℕ)
    (hbox : ∀ a b : ℤ × ℤ,
      P {ω | ∃ x ∈ closedSquare (boxCenter r a) r, ∃ y ∈ closedSquare (boxCenter r b) r,
        z < twoEndedHeight η d v ξ 0 s x y ω} ≤ ENNReal.ofReal (C * Real.exp (-c))) :
    ∃ E : Fin n → Option ((ℤ × ℤ) × (ℤ × ℤ)) → Set Ω,
      (∀ j, E j none = Set.univ) ∧ (∀ j a, MeasurableSet (E j a)) ∧
      (∀ᵐ ω ∂P, ∀ (j : Fin n) (a b : ℤ × ℤ), ∀ x ∈ closedSquare (boxCenter r a) r,
        ∀ y ∈ closedSquare (boxCenter r b) r,
          z < twoEndedHeight η d v ξ ((j : ℝ) * s) ((j + 1) * s) x y ω →
          ω ∈ E j (some (a,b))) ∧
      ∀ a : Fin n → Option ((ℤ × ℤ) × (ℤ × ℤ)), P (⋂ j, E j (a j)) ≤
        ∏ j : Fin n, (a j).elim 1 (fun _ => ENNReal.ofReal (C * Real.exp (-c))) := by
  let S (j : Fin n) := timeSlab ((j : ℝ) * s + 1) ((j : ℝ) * s + s - 1)
  have he (j : Fin n) : (j : ℝ) * s + s = ((j : ℝ) + 1) * s := by ring
  choose B hm hae hprob using fun (j : Fin n) (p : (ℤ × ℤ) × (ℤ × ℤ)) =>
    KPZ.forecastTwo_box_event (η := η) hξ hd hv (k := (j : ℝ) * s) (t := s) (by linarith)
      (boxCenter r p.1) (boxCenter r p.2) hr z
  let E (j : Fin n) (p : Option ((ℤ × ℤ) × (ℤ × ℤ))) := p.elim Set.univ (B j)
  have hEm (j) (a) : MeasurableSet[noiseSigma ξ (S j)] (E j a) := by
    cases a with
    | none => exact MeasurableSet.univ
    | some p => exact hm j p
  refine ⟨E, fun _ => rfl, fun j p => Foundations.Regional.noiseSigma_le hξ.toIsWhiteNoise _ (hEm j p), ?_, ?_⟩
  · filter_upwards [ae_all_iff.2 fun j => ae_all_iff.2 (hae j)] with ω hω
    intro j a b x hx y hy hz
    exact (hω j (a,b)).mp ⟨x, hx, y, hy, by rwa [he]⟩
  have hdis : Pairwise fun i j => spaceTimeMeasure ⊤ (S i ∩ S j) = 0 := by
    have H (i j : Fin n) (hij : i < j) : S i ∩ S j = ∅ := by
      have hh : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hij
      have hh' := mul_le_mul_of_nonneg_right hh (show 0 ≤ s by linarith)
      apply Set.eq_empty_iff_forall_notMem.2
      rintro p ⟨hi, hj⟩
      have hi' : p.1 ≤ (i : ℝ) * s + s - 1 := hi.1.2
      have hj' : (j : ℝ) * s + 1 ≤ p.1 := hj.1.1
      nlinarith only [hh', hi', hj']
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · rw [H i j h, measure_empty]
    · rw [Set.inter_comm, H j i h, measure_empty]
  have hi := Foundations.noiseIndependence ⊤ Ω P ξ hξ.toIsWhiteNoise S hdis
  intro a
  rw [hi.meas_iInter (fun j => hEm j (a j))]
  refine Finset.prod_le_prod fun j _ => ?_
  cases ha : a j with
  | none => simp [E]
  | some p =>
    change P (B j p) ≤ _
    rw [hprob]
    exact hbox p.1 p.2

end KPZ.Partition
