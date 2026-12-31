module

public import KPZ.Proofs.Sec09a.Room.Ideal
public import KPZ.Proofs.Sec09a.Room.Attempts
import KPZ.Proofs.Sec09a.Room.Fields
import KPZ.Proofs.Sec09a.Room.SquareTests

/-!
# Exterior candidate scores

A candidate stores its auxiliary outer interface points as well as its
trial endpoints. This permits near-maximization on a countable set within
the error budget in Step 3 of the proof of Lemma 9.15.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.Room

/-- Auxiliary coarse squares and test indices on the two sides. -/
public abbrev CandidateEnds := SquareIndex × SquareIndex × ℕ × ℕ

/-- The selected points on the left and right, in each case ordered as
outer interface, then middle interface. -/
@[expose] public noncomputable def candidatePoints (i₁ i₂ : ℤ)
    (test : ℕ → Plane × Plane) (a : SquareIndex) (e : Plane) (q : CandidateEnds) :
    (Plane × Plane) × (Plane × Plane) :=
  (((test q.2.2.1).1 + dyadicCenter i₂ q.1,
     (test q.2.2.1).2 + (dyadicCenter i₁ a + e)),
    ((test q.2.2.2).1 + dyadicCenter i₂ q.2.1,
     (test q.2.2.2).2 + (dyadicCenter i₁ a + e)))

/-- The raw free score of one attempt, evaluated at all four chosen points. -/
@[expose] public noncomputable def candidateScore {Ω : Type} [MeasurableSpace Ω]
    (η : Mollifier) (d v : ℝ) (ξ : NoiseSpace ⊤ → Ω → ℝ)
    (l r : NeighbourCut) (p : (Plane × Plane) × (Plane × Plane)) (ω : Ω) : ℝ :=
  (orientedFree η d v ξ l.reverse l.outerStart l.outerEnd 0 p.1.1 ω +
    orientedFree η d v ξ l.reverse l.start l.stop p.1.1 p.1.2 ω) +
  (orientedFree η d v ξ r.reverse r.outerStart r.outerEnd 0 p.2.1 ω +
    orientedFree η d v ξ r.reverse r.start r.stop p.2.1 p.2.2 ω)

private theorem ciSup_add_le {F G : ℕ → ℝ} {U : ℝ} (h : ∀ i j, F i + G j ≤ U) : (⨆ i, F i) + (⨆ j, G j) ≤ U := by
  apply le_sub_iff_add_le.mp
  apply ciSup_le
  intro i
  apply le_sub_iff_add_le.mpr
  rw [add_comm]
  apply le_sub_iff_add_le.mp
  exact ciSup_le (fun j => by linarith only [h i j])

/-- The ideal exterior score is available in the candidate supremum,
using the two sampled coarse squares. -/
public theorem idealExterior_le_candidates {Ω : Type} [MeasurableSpace Ω]
    (η : Mollifier) (d v : ℝ) (ξ : NoiseSpace ⊤ → Ω → ℝ)
    (N k s t : ℕ) (i₁ i₂ : ℤ) (test : ℕ → Plane × Plane) (e : Plane) (p : Ω × Path)
    (hB : BddAbove (range fun q => candidateScore η d v ξ (leftNeighbour k t) (rightNeighbour N k s t)
      (candidatePoints i₁ i₂ test (leftIndices k t i₁ i₂ p).2 e q) p.1)) :
    idealExterior η d v ξ N k s t i₁ i₂ test e p ≤ ⨆ q : CandidateEnds,
      candidateScore η d v ξ (leftNeighbour k t) (rightNeighbour N k s t)
        (candidatePoints i₁ i₂ test (leftIndices k t i₁ i₂ p).2 e q) p.1 := by
  unfold idealExterior neighbourProfile
  apply ciSup_add_le
  intro i j
  exact le_ciSup hB ((leftIndices k t i₁ i₂ p).1.1, (rightIndices k s t i₁ i₂ p).1.1.2, i, j)

/-- Region-measurable version of an oriented free height. -/
private theorem regional_oriented {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {η : Mollifier} {d v : ℝ} {ξ : NoiseSpace ⊤ → Ω → ℝ}
    (hξ : IsRegularWhiteNoise ⊤ ξ P) (hd : 0 < d) (hv : 0 ≤ v) (rev : Bool)
    {a b : ℝ} (hab : a + 2 ≤ b) {S : Set (ℝ × Plane)} (hS : timeSlab (a + 1) (b - 1) ⊆ S) :
    ∃ G : (Plane × Plane) × Ω → ℝ,
      Measurable[(inferInstance : MeasurableSpace (Plane × Plane)).prod (noiseSigma ξ S)] G ∧
      ∀ x y, (fun ω => G ((x, y), ω)) =ᵐ[P] orientedFree η d v ξ rev a b x y := by
  obtain ⟨F, hF, he⟩ := regional_freeHeight (η := η) hξ hd hv hab hS
  cases rev
  · exact ⟨F, hF, he⟩
  · refine ⟨fun p => F (p.1.swap, p.2), ?_, fun x y => he y x⟩
    let : MeasurableSpace Ω := noiseSigma ξ S
    exact hF.comp ((measurable_swap.comp measurable_fst).prodMk measurable_snd)

/-- All deterministic candidate scores have a common version measurable
for the exterior noise. -/
public theorem regional_candidates {Ω B : Type} [MeasurableSpace Ω] [Countable B]
    {P : Measure Ω} [IsProbabilityMeasure P] {η : Mollifier} {d v : ℝ}
    {ξ : NoiseSpace ⊤ → Ω → ℝ} (hξ : IsRegularWhiteNoise ⊤ ξ P) (hd : 0 < d) (hv : 0 ≤ v)
    (l r : NeighbourCut) (hlo : l.outerStart + 2 ≤ l.outerEnd) (hln : l.start + 2 ≤ l.stop)
    (hro : r.outerStart + 2 ≤ r.outerEnd) (hrn : r.start + 2 ≤ r.stop)
    {S : Set (ℝ × Plane)}
    (hSlo : timeSlab (l.outerStart + 1) (l.outerEnd - 1) ⊆ S)
    (hSln : timeSlab (l.start + 1) (l.stop - 1) ⊆ S)
    (hSro : timeSlab (r.outerStart + 1) (r.outerEnd - 1) ⊆ S)
    (hSrn : timeSlab (r.start + 1) (r.stop - 1) ⊆ S)
    (points : B → (Plane × Plane) × (Plane × Plane)) :
    ∃ F : B → Ω → ℝ, (∀ a, Measurable[noiseSigma ξ S] (F a)) ∧
      ∀ᵐ ω ∂P, ∀ a, F a ω = candidateScore η d v ξ l r (points a) ω := by
  obtain ⟨A, hA, heA⟩ := regional_oriented (η := η) hξ hd hv l.reverse hlo hSlo
  obtain ⟨B', hB, heB⟩ := regional_oriented (η := η) hξ hd hv l.reverse hln hSln
  obtain ⟨C, hC, heC⟩ := regional_oriented (η := η) hξ hd hv r.reverse hro hSro
  obtain ⟨D, hD, heD⟩ := regional_oriented (η := η) hξ hd hv r.reverse hrn hSrn
  let F (a : B) (ω : Ω) :=
    (A ((0, (points a).1.1), ω) + B' ((points a).1, ω)) +
    (C ((0, (points a).2.1), ω) + D ((points a).2, ω))
  refine ⟨F, fun a => ?_, ae_all_iff.mpr fun a => ?_⟩
  · let : MeasurableSpace Ω := noiseSigma ξ S
    exact ((hA.comp measurable_prodMk_left).add (hB.comp measurable_prodMk_left)).add
      ((hC.comp measurable_prodMk_left).add (hD.comp measurable_prodMk_left))
  · filter_upwards [heA 0 (points a).1.1, heB (points a).1.1 (points a).1.2,
      heC 0 (points a).2.1, heD (points a).2.1 (points a).2.2] with ω ha hb hc hd
    exact congrArg₂ (· + ·) (congrArg₂ (· + ·) ha hb) (congrArg₂ (· + ·) hc hd)

end KPZ.Room
