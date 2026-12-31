module

public import KPZ.Proofs.Sec09a.Room.Neighbour
public import KPZ.Statements.Sec09a.Information
import KPZ.Proofs.Sec09a.Room.ObservedProfile
import KPZ.Proofs.Sec09a.Room.Fields
import KPZ.Proofs.Sec09a.Room.Regional
import KPZ.Proofs.Sec08.Rough.Ratio
import KPZ.Proofs.Foundations.Locality.Series
import KPZ.Proofs.Common.Independence

/-!
# The neighbour deviation under the sampled law

Use the actual exterior data and the independently redrawn neighbouring
slab as in Step 2 of the proof of Lemma 9.15.
-/

open Filter MeasureTheory ProbabilityTheory InformationTheory Set
open scoped ENNReal

namespace KPZ.Room

private theorem active_subset (a b : ℝ) :
    timeSlab (a + 1) (b - 1) ⊆ timeSlab a b := by
  rintro p ⟨hp, _⟩
  exact ⟨⟨by linarith [hp.1], by linarith [hp.2]⟩, mem_univ _⟩

/-- Deviation of the actual profile from its median when the neighbouring
noise is redrawn. -/
@[expose] public noncomputable def neighbourDeviation {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) (η : Mollifier) (d v : ℝ) (ξ : NoiseSpace ⊤ → Ω → ℝ)
    (cut : NeighbourCut) (test : ℕ → Plane × Plane) (c₁ c₂ : Plane) (ω : Ω) : ℝ :=
  let S := neighbourProfile η d v ξ cut test c₁ c₂ ω
  |S ω - lowerMedian P S|

/-- An integrable deviation estimate for given discrete data at a fixed
cut, from the deterministic-profile tail under redraw. -/
public theorem neighbour_deviation_bound {Ω X : Type} [MeasurableSpace Ω]
    [MeasurableSpace X] [Countable X] [MeasurableSingletonClass X]
    (P : Measure Ω) [IsProbabilityMeasure P] (μ : Measure (Ω × Path)) [IsProbabilityMeasure μ]
    (hμ : μ.map Prod.fst = P) (η : Mollifier) {d v : ℝ} (hd : 0 < d) (hv : 0 ≤ v)
    (ξ : NoiseSpace ⊤ → Ω → ℝ) (hξ : IsRegularWhiteNoise ⊤ ξ P)
    (cut : NeighbourCut) (ho : cut.outerStart + 2 ≤ cut.outerEnd)
    (hn : cut.start + 2 ≤ cut.stop)
    (hnull : spaceTimeMeasure ⊤ (timeSlab cut.outerStart cut.outerEnd ∩
      timeSlab cut.start cut.stop) = 0)
    {idx : Ω × Path → X} (hi : Measurable idx)
    (hinfo : condMutualInfo μ idx (pathNoiseSigma ξ (timeSlab cut.start cut.stop))
      (pathNoiseSigma ξ (timeSlab cut.outerStart cut.outerEnd)) ≠ ⊤)
    (test : ℕ → Plane × Plane) (c₁ c₂ : X → Plane) {b k δ : ℝ}
    (hb : 0 < b) (hk : 0 < k) (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (ht : ∀ i ω,
      let S := neighbourProfile η d v ξ cut test (c₁ i) (c₂ i) ω
      ∀ z : ℝ, 0 ≤ z →
        P.real {u | z * b < |S u - lowerMedian P S|} ≤
          2 * Real.exp (-(k * min (z ^ 2) z))) :
    let D (p : Ω × Path) :=
      neighbourDeviation P η d v ξ cut test (c₁ (idx p)) (c₂ (idx p)) p.1
    Integrable D μ ∧ (∫ p, D p ∂μ) ≤ b * (δ +
      ((condMutualInfo μ idx (pathNoiseSigma ξ (timeSlab cut.start cut.stop))
        (pathNoiseSigma ξ (timeSlab cut.outerStart cut.outerEnd))).toReal + Real.log 3) / (k / 2 * δ)) := by
  let R₀ := timeSlab cut.outerStart cut.outerEnd
  let R₁ := timeSlab cut.start cut.stop
  let regions := (noiseSigma ξ R₀, noiseSigma ξ R₁)
  obtain ⟨A, hA, hAe⟩ := regional_freeHeight (η := η) hξ hd hv ho
    (active_subset cut.outerStart cut.outerEnd)
  obtain ⟨B, hB, hBe⟩ := regional_freeHeight (η := η) hξ hd hv hn
    (active_subset cut.start cut.stop)
  let x (i : X) (j : ℕ) := (test j).1 + c₁ i
  let y (i : X) (j : ℕ) := (test j).2 + c₂ i
  let p (i : X) (j : ℕ) : Plane × Plane := if cut.reverse then (x i j, 0) else (0, x i j)
  let q (i : X) (j : ℕ) : Plane × Plane := if cut.reverse then (y i j, x i j) else (x i j, y i j)
  let O (ω : Ω) (i : X) (j : ℕ) :=
    orientedFree η d v ξ cut.reverse cut.outerStart cut.outerEnd 0 (x i j) ω
  let N (ω : Ω) (i : X) (j : ℕ) :=
    orientedFree η d v ξ cut.reverse cut.start cut.stop (x i j) (y i j) ω
  let O' (ω : RegionalSample Ω regions.1) (i : X) (j : ℕ) := A (p i j, ω.val)
  let N' (ω : RegionalSample Ω regions.2) (i : X) (j : ℕ) := B (q i j, ω.val)
  have hO' (i : X) (j : ℕ) : Measurable fun ω => O' ω i j :=
    (measurable_regional_eval hA).comp measurable_prodMk_left
  have hN' (i : X) (j : ℕ) : Measurable fun ω => N' ω i j :=
    (measurable_regional_eval hB).comp measurable_prodMk_left
  have hO : ∀ᵐ ω ∂P, ∀ i j, O' ⟨ω⟩ i j = O ω i j := by
    refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
    have he := hAe (p i j).1 (p i j).2
    filter_upwards [he] with ω hw
    cases hrev : cut.reverse <;>
      simpa only [O', O, p, orientedFree, hrev, Bool.false_eq_true, ite_false, ite_true] using hw
  have hN : ∀ᵐ ω ∂P, ∀ i j, N' ⟨ω⟩ i j = N ω i j := by
    refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
    have he := hBe (q i j).1 (q i j).2
    filter_upwards [he] with ω hw
    cases hrev : cut.reverse <;>
      simpa only [N', N, q, orientedFree, hrev, Bool.false_eq_true, ite_false, ite_true] using hw
  exact observed_profile_bound P μ hμ regions
    (Foundations.Regional.noiseSigma_le hξ.toIsWhiteNoise)
    (Foundations.Regional.noiseSigma_le hξ.toIsWhiteNoise)
    (KPZ.indep_noiseSigma hξ.toIsWhiteNoise hnull) hi hinfo O N O' N' hO' hN' hO hN hb hk hδ hδ₁ ht

end KPZ.Room
