module

public import KPZ.Proofs.Sec09a.Room.Exterior
import Mathlib.Data.Fintype.Order
import KPZ.Proofs.Foundations.Locality.Series

/-!
# Integrable exterior values at countably selected endpoints

The regional versions are evaluated at a countably valued selection,
and the vertex envelopes give a common upper bound (Step 3 of the proof of Lemma 9.15).
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.Room

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {η : Mollifier} {d v : ℝ} {ξ : NoiseSpace ⊤ → Ω → ℝ}

/-- The minimum of the two-side exterior score at selected endpoints is
measurable up to a null set. -/
public theorem selected_sides_measurable {K : Type} [Countable K] [MeasurableSpace K]
    [MeasurableSingletonClass K] {n : ℕ} (hξ : IsRegularWhiteNoise ⊤ ξ P)
    (hd : 0 < d) (hv : 0 ≤ v) {a b u w a' b' u' w' : ℝ}
    (hab : a + 2 ≤ b) (huw : u + 2 ≤ w) (hab' : a' + 2 ≤ b') (huw' : u' + 2 ≤ w')
    (hB₁ : ∀ᵐ ω ∂P, ∀ x, BddAbove (range fun z =>
      orientedFree η d v ξ false a b 0 z ω + orientedFree η d v ξ false u w z x ω))
    (hB₂ : ∀ᵐ ω ∂P, ∀ y, BddAbove (range fun z =>
      orientedFree η d v ξ true a' b' 0 z ω + orientedFree η d v ξ true u' w' z y ω))
    {I : Ω → K} (hI : Measurable I) (x y : K → Fin n → Plane) :
    AEStronglyMeasurable (fun ω => ⨅ j,
      sideScore η d v ξ false a b u w (x (I ω) j) ω +
        sideScore η d v ξ true a' b' u' w' (y (I ω) j) ω) P := by
  classical
  have hL (i : K) (j : Fin n) : ∃ f : Ω → ℝ, Measurable f ∧
      f =ᵐ[P] sideScore η d v ξ false a b u w (x i j) :=
    (regional_sideScore (η := η) hξ hd hv hab huw (R := univ) (subset_univ _) (subset_univ _)
      false (x i j) (hB₁.mono fun _ h => h _)).imp fun _ h =>
        ⟨h.1.mono (Foundations.Regional.noiseSigma_le hξ.toIsWhiteNoise) le_rfl, h.2⟩
  have hR (i : K) (j : Fin n) : ∃ f : Ω → ℝ, Measurable f ∧
      f =ᵐ[P] sideScore η d v ξ true a' b' u' w' (y i j) :=
    (regional_sideScore (η := η) hξ hd hv hab' huw' (R := univ) (subset_univ _) (subset_univ _)
      true (y i j) (hB₂.mono fun _ h => h _)).imp fun _ h =>
        ⟨h.1.mono (Foundations.Regional.noiseSigma_le hξ.toIsWhiteNoise) le_rfl, h.2⟩
  choose L hLm hLe using hL
  choose R hRm hRe using hR
  let V (j : Fin n) (ω : Ω) := L (I ω) j ω + R (I ω) j ω
  have hVm (j : Fin n) : Measurable (V j) := by
    let V₀ (p : Ω × K) := L p.2 j p.1 + R p.2 j p.1
    have hm : Measurable V₀ := measurable_from_prod_countable_left fun i => (hLm i j).add (hRm i j)
    exact hm.comp (measurable_id.prodMk hI)
  have heL : ∀ᵐ ω ∂P, ∀ i j, L i j ω = sideScore η d v ξ false a b u w (x i j) ω :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => hLe i j
  have heR : ∀ᵐ ω ∂P, ∀ i j, R i j ω = sideScore η d v ξ true a' b' u' w' (y i j) ω :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => hRe i j
  refine (Measurable.iInf hVm).aestronglyMeasurable.congr ?_
  filter_upwards [heL, heR] with ω hl hr
  exact congrArg iInf (funext fun j => congrArg₂ (· + ·) (hl (I ω) j) (hr (I ω) j))

/-- The selected exterior is bounded above by the sum of the two
envelopes and below by the raw score of the selected points. -/
public theorem selected_sides_bounds {n : ℕ} (hn : 0 < n)
    {a b u w a' b' u' w' : ℝ} (p : Fin n → (Plane × Plane) × (Plane × Plane)) (ω : Ω)
    {U₁ U₂ : ℝ}
    (h₁ : ∀ x z, orientedFree η d v ξ false a b 0 z ω + orientedFree η d v ξ false u w z x ω ≤ U₁)
    (h₂ : ∀ y z, orientedFree η d v ξ true a' b' 0 z ω + orientedFree η d v ξ true u' w' z y ω ≤ U₂) :
    let S (j : Fin n) :=
      sideScore η d v ξ false a b u w (p j).1.2 ω + sideScore η d v ξ true a' b' u' w' (p j).2.2 ω
    (⨅ j, (orientedFree η d v ξ false a b 0 (p j).1.1 ω +
        orientedFree η d v ξ false u w (p j).1.1 (p j).1.2 ω) +
      (orientedFree η d v ξ true a' b' 0 (p j).2.1 ω +
        orientedFree η d v ξ true u' w' (p j).2.1 (p j).2.2 ω)) ≤ (⨅ j, S j) ∧
    (⨅ j, S j) ≤ U₁ + U₂ := by
  intro S
  let : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hS (j : Fin n) : S j ≤ U₁ + U₂ := add_le_add (ciSup_le (h₁ _)) (ciSup_le (h₂ _))
  refine ⟨?_, (ciInf_le (Finite.bddBelow_range S) ⟨0, hn⟩).trans (hS _)⟩
  apply ciInf_mono (Finite.bddBelow_range _)
  intro j
  have hL : BddAbove (range fun z =>
      orientedFree η d v ξ false a b 0 z ω + orientedFree η d v ξ false u w z (p j).1.2 ω) :=
    ⟨U₁, forall_mem_range.mpr (h₁ _)⟩
  have hR : BddAbove (range fun z =>
      orientedFree η d v ξ true a' b' 0 z ω + orientedFree η d v ξ true u' w' z (p j).2.2 ω) :=
    ⟨U₂, forall_mem_range.mpr (h₂ _)⟩
  exact add_le_add (le_ciSup hL (p j).1.1) (le_ciSup hR (p j).2.1)

end KPZ.Room
