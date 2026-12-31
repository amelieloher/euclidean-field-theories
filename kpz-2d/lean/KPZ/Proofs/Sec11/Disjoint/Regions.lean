module

import KPZ.Proofs.Common.NoiseRegions
public import KPZ.Statements.Foundations.Regional
import KPZ.Proofs.Foundations.Independence
import KPZ.Proofs.Foundations.NoiseLaws.NoiseIndependence
import KPZ.Proofs.Foundations.Locality.Series
import KPZ.Proofs.Closed.FoundationsDisjointEventsSquare

/-! Disjoint occurrence for finitely many events supported on unions of noise regions. -/

public noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace KPZ.DisjointPaths

private def atom {J E : Type} (R : J → Set E) (B : Set J) : Set E :=
  {p | ∀ j, p ∈ R j ↔ j ∈ B}

private theorem atom_measurable {J E : Type} [Finite J] [MeasurableSpace E]
    {R : J → Set E} (hR : ∀ j, MeasurableSet (R j)) (B : Set J) :
    MeasurableSet (atom R B) := by
  classical
  have he : atom R B = ⋂ j, if j ∈ B then R j else (R j)ᶜ := by
    ext p
    simp only [atom, mem_ofPred_eq, mem_iInter]
    exact ⟨fun h j => by by_cases hj : j ∈ B <;> simpa [hj] using h j,
      fun h j => by by_cases hj : j ∈ B <;> simpa [hj] using h j⟩
  rw [he]
  exact MeasurableSet.iInter fun j => by
    split
    · exact hR j
    · exact (hR j).compl

/-- Two events supported on disjoint unions of regions satisfy the squared union bound. -/
theorem noise_disjoint_events {l : ℝ≥0∞} {Ω : Type} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ}
    (hξ : IsWhiteNoise l ξ P) {I J : Type} [Finite I] [Finite J]
    (R : I → Set (ℝ × Plane)) (hR : ∀ i, MeasurableSet (R i))
    (uses : J → Set I) (A : J → Set Ω)
    (hne : ∀ j, (⋃ i : uses j, R i).Nonempty)
    (hA : ∀ j, MeasurableSet[noiseSigma ξ (⋃ i : uses j, R i)] (A j)) :
    P {ω | ∃ j k, Disjoint (⋃ i : uses j, R i) (⋃ i : uses k, R i) ∧ ω ∈ A j ∧ ω ∈ A k} ≤
      (P (⋃ j, A j)) ^ (2 : ℕ) := by
  classical
  let ι := {B : Set I // (atom R B).Nonempty}
  let : Fintype ι := Fintype.ofFinite ι
  let S (j : J) : Finset ι := Finset.univ.filter fun B => ∃ i ∈ uses j, i ∈ B.1
  let D (B : ι) := atom R B.1
  have hD (B : ι) : MeasurableSet (D B) := atom_measurable hR _
  have hpart : Pairwise (fun i j : ι => Disjoint (D i) (D j)) := by
    intro i j hij
    refine disjoint_left.2 fun p hp hq => hij (Subtype.ext ?_)
    ext k
    exact (hp k).symm.trans (hq k)
  have he (j) : (⋃ i : uses j, R i) = ⋃ B : S j, D B := by
    ext p
    simp only [mem_iUnion]
    constructor
    · rintro ⟨i, hi⟩
      let B : ι := ⟨{k | p ∈ R k}, p, fun _ => Iff.rfl⟩
      have hB : B ∈ S j := Finset.mem_filter.2 ⟨Finset.mem_univ _, i, i.2, hi⟩
      exact ⟨⟨B, hB⟩, fun _ => Iff.rfl⟩
    · rintro ⟨⟨B, hB⟩, hp⟩
      obtain ⟨i, hi, hBi⟩ := (Finset.mem_filter.1 hB).2
      exact ⟨⟨i, hi⟩, (hp i).2 hBi⟩
  have hd {j k : J} (h : Disjoint (⋃ i : uses j, R i) (⋃ i : uses k, R i)) :
      Disjoint (S j) (S k) := by
    rw [Finset.disjoint_left]
    intro B hj hk
    obtain ⟨p, hp⟩ := B.2
    exact (disjoint_left.1 h) (by rw [he]; exact mem_iUnion.2 ⟨⟨B, hj⟩, hp⟩)
      (by rw [he]; exact mem_iUnion.2 ⟨⟨B, hk⟩, hp⟩)
  have hversion (j : J) : ∃ B, MeasurableSet[⨆ b : S j, noiseSigma ξ (D b)] B ∧ A j =ᵐ[P] B := by
    have hj := hA j
    rw [he] at hj
    obtain ⟨p, hp⟩ := hne j
    rw [he] at hp
    obtain ⟨b, _⟩ := mem_iUnion.1 hp
    let : Nonempty (S j) := ⟨b⟩
    exact KPZ.exists_event_of_noiseSigma_iUnion hξ (fun b : S j => D b) (fun b => hD b) _ hj
  choose B hB hEq using hversion
  have hind := Foundations.noiseIndependence l Ω P ξ hξ D
    (fun i j hij => by
      change spaceTimeMeasure l (D i ∩ D j) = 0
      rw [disjoint_iff_inter_eq_empty.1 (hpart hij), measure_empty])
  have hsq := Foundations.disjointEventsSquare Ω P ι J (fun i => noiseSigma ξ (D i))
    (fun _ => Foundations.Regional.noiseSigma_le hξ) hind S B hB
  have hlim : P {ω | ∃ j k, Disjoint (⋃ i : uses j, R i) (⋃ i : uses k, R i) ∧
        ω ∈ A j ∧ ω ∈ A k} ≤ P {ω | ∃ j k, Disjoint (S j) (S k) ∧ ω ∈ B j ∧ ω ∈ B k} := by
    apply measure_mono_ae
    filter_upwards [ae_all_iff.2 hEq] with ω hω
    rintro ⟨j, k, h, hj, hk⟩
    exact ⟨j, k, hd h, (hω j) ▸ hj, (hω k) ▸ hk⟩
  exact hlim.trans (hsq.trans_eq (congrArg (· ^ (2 : ℕ))
    (measure_congr (EventuallyEqSet.countable_iUnion hEq).symm)))

end KPZ.DisjointPaths
