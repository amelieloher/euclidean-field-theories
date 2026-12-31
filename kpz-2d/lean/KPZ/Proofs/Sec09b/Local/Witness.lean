module

public import KPZ.Proofs.Sec09b.Local.Configuration
public import KPZ.Proofs.Sec09b.Local.Cells
public import KPZ.Proofs.Sec09b.Local.Selection
public import KPZ.Proofs.Sec09b.Local.Clip
import Mathlib.MeasureTheory.Constructions.Pi

/-! The configuration-space witnesses in Step 4 of the proof of Lemma 9.22, built
from exterior-measurable cell selection and one observable per disk. -/

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.IntervalLocal

variable {Ω : Type} {ξ : NoiseSpace ⊤ → Ω → ℝ} {a b : ℝ}

/-- Select a finite collection of cells on the exterior coordinates. -/
public theorem select_config {w : CellIndex → Ω → ℝ≥0∞}
    (hw : ∀ i, Measurable[offSlabSigma ξ a b] (w i))
    {τ cap : ℝ≥0∞} {k : ℕ} (hcap : 0 < cap) (hcapfin : cap ≠ ⊤) (hk : τ ≤ k * cap) :
    ∃ S : RegionalConfig ((timeSlab a b)ᶜ) → Finset CellIndex, @Measurable _ _ _ ⊤ S ∧
      (∀ ω, (S (regionalConfig _ (noiseConfig ξ ω)) : Set CellIndex) =
        Retained τ cap (fun i => w i ω)) ∧ ∀ ζ, (S ζ).card ≤ k := by
  choose v hv he using fun i => factor_region (hw i)
  obtain ⟨S, hS, hEq, hcard⟩ :=
    measurable_selection hcap hcapfin hk (w := fun ζ i => v i ζ) hv
  refine ⟨S, hS, fun ω => (hEq _).trans ?_, hcard⟩
  congr 1
  funext i
  exact congrFun (he i).symm ω

/-- Assemble the measurable local function by reading the confined mass
for each retained cell, and clip its logarithm as in Step 4. -/
public theorem local_witness {k : ℕ} {R B γ r : ℝ}
    (S : RegionalConfig ((timeSlab a b)ᶜ) → Finset CellIndex)
    (hS : @Measurable _ _ _ ⊤ S) (hcard : ∀ ζ, (S ζ).card ≤ k)
    (U : CellIndex → Set (ℝ × Plane))
    (hU : ∀ i, U i ⊆ Icc a b ×ˢ Metric.closedBall (squareCentre r i) R)
    (D : CellIndex → Ω → ℝ≥0∞)
    (hD : ∀ i, Measurable[offSlabSigma ξ a b ⊔ noiseSigma ξ (U i)] (D i)) :
    ∃ c : (NoiseSpace ⊤ → ℝ) → Fin k → Plane, ∃ g : (NoiseSpace ⊤ → ℝ) → ℝ,
      Measurable c ∧ Measurable g ∧ DependsOnlyOffSlab a b c ∧ DependsLocallyOnSlab a b R c g ∧
      ∀ ω, g (noiseConfig ξ ω) = clippedLog B γ
        (∑ i ∈ S (regionalConfig _ (noiseConfig ξ ω)), D i ω) := by
  classical
  let Off := (timeSlab a b)ᶜ
  let _ : MeasurableSpace (Finset CellIndex) := ⊤
  obtain ⟨c₀, hc₀⟩ := exists_centres (k := k) (squareCentre r)
  choose D₀ hD₀ hEq using fun i => factor_two_regions (hD i)
  let c ζ : Fin k → Plane := c₀ (S (regionalConfig Off ζ))
  let mass₀ (q : (NoiseSpace ⊤ → ℝ) × Finset CellIndex) :=
    ∑ i ∈ q.2, D₀ i (regionalConfig Off q.1, regionalConfig (U i) q.1)
  let g ζ := clippedLog B γ (mass₀ (ζ, S (regionalConfig Off ζ)))
  have hSm := hS.comp (measurable_regionalConfig Off)
  have hc : Measurable c := (measurable_of_countable c₀).comp hSm
  have hm : Measurable mass₀ := measurable_from_prod_countable_left fun T =>
    Finset.measurable_sum _ fun i _ =>
      (hD₀ i).comp ((measurable_regionalConfig Off).prodMk (measurable_regionalConfig (U i)))
  have hg : Measurable g :=
    (measurable_clippedLog B γ).comp (hm.comp (measurable_id.prodMk hSm))
  refine ⟨c, g, hc, hg, ?_, ?_, fun ω => ?_⟩
  · intro ζ ζ' h
    have he : regionalConfig Off ζ = regionalConfig Off ζ' := funext fun i => by
      rw [regionalConfig, regionalConfig]
      exact h i.1 i.2
    exact congrArg (c₀ ∘ S) he
  · intro ζ ζ' h
    have he : regionalConfig Off ζ = regionalConfig Off ζ' :=
      funext fun i => by
        rw [regionalConfig, regionalConfig]
        exact h i.1 (Or.inl i.2)
    change clippedLog B γ (∑ i ∈ S (regionalConfig Off ζ),
        D₀ i (regionalConfig Off ζ, regionalConfig (U i) ζ)) =
      clippedLog B γ (∑ i ∈ S (regionalConfig Off ζ'),
        D₀ i (regionalConfig Off ζ', regionalConfig (U i) ζ'))
    rw [← he]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hcentre := hc₀ _ (hcard _) i hi
    have hsub : U i ⊆ Icc a b ×ˢ ⋃ j, Metric.closedBall (c ζ j) R := by
      obtain ⟨j, hj⟩ := hcentre
      exact (hU i).trans fun p hp => ⟨hp.1, mem_iUnion.2 ⟨j, by simpa only [c, hj] using hp.2⟩⟩
    have hdisk : regionalConfig (U i) ζ = regionalConfig (U i) ζ' := by
      funext h'
      rw [regionalConfig, regionalConfig]
      apply h h'.1 ∘ Or.inr
      filter_upwards [h'.2] with p hp hnot
      exact hp (fun hin => hnot (hsub hin))
    rw [hdisk]
  · change clippedLog B γ (∑ i ∈ S (regionalConfig Off (noiseConfig ξ ω)),
        D₀ i (regionalConfig Off (noiseConfig ξ ω), regionalConfig (U i) (noiseConfig ξ ω))) = _
    congr 1
    exact Finset.sum_congr rfl fun i _ => (hEq i ω).symm

end KPZ.IntervalLocal
