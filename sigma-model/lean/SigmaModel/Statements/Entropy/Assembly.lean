module

public import SigmaModel.Statements.Entropy.Windows

/-!
# Assembly of the conditional window error
Nodes b.tilt.productKL and b.tilt.pinsker, P2:L5346–5351 and L5763–5766.
The conditional product inequality and
conditional Pinsker combine by summation and the Mathlib chain rule.
The geometry and the spin-kernel comparison are outside this part.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace SigmaModel

universe u v w

theorem entropyWindowSquare_of_product
    (hProduct : EntropyConditionalProduct.Stmt.{u, v, w})
    (hPinsker : EntropyKernelPinsker.Stmt.{u, w}) : EntropyWindowSquare.Stmt.{u, v, w} := by
  intro W I _ _ X _ _ μ ν _ _ κ η _ _ π _ hπ
  have hsum := hProduct W I X μ κ π η hπ
  have hterm (i : I) :
      2 * (∫⁻ w, Bg.tv ((κ.map (fun x => x i)) w) (π i w) ^ 2 ∂μ) ≤
        klDiv (μ ⊗ₘ κ.map (fun x => x i)) (μ ⊗ₘ π i) := by
    let : IsMarkovKernel (κ.map (fun x => x i)) :=
      Kernel.IsMarkovKernel.map κ (measurable_pi_apply i)
    exact (hPinsker W (X i) μ (κ.map (fun x => x i)) (π i)).2
  calc
    _ = ∑ i, 2 * (∫⁻ w, Bg.tv ((κ.map (fun x => x i)) w) (π i w) ^ 2 ∂μ) := by
      rw [Finset.mul_sum]
    _ ≤ ∑ i, klDiv (μ ⊗ₘ κ.map (fun x => x i)) (μ ⊗ₘ π i) :=
      Finset.sum_le_sum (fun i _ => hterm i)
    _ ≤ klDiv (μ ⊗ₘ κ) (μ ⊗ₘ η) := hsum
    _ ≤ klDiv (μ ⊗ₘ κ) (ν ⊗ₘ η) := by
      rw [klDiv_compProd_eq_add μ ν κ η]
      exact le_add_self

/-- P2:L5346–5350: product comparison followed by conditional marginalization. -/
theorem entropyRectangleSum_of_product
    (hProduct : EntropyConditionalProduct.Stmt.{u, v, w})
    (hChange : EntropyReferenceChange.Stmt.{max u v w})
    (W : Type u) (I : Type v) [MeasurableSpace W] [Fintype I]
    (X : I → Type w) [∀ i, MeasurableSpace (X i)]
    (μ ν : Measure W) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (κ η ρ : Kernel W (∀ i, X i)) [IsMarkovKernel κ] [IsMarkovKernel η]
    [IsMarkovKernel ρ]
    (π : ∀ i, Kernel W (X i)) [∀ i, IsMarkovKernel (π i)]
    (hπ : ∀ z, ρ z = Measure.pi (fun i => π i z))
    (a : ℝ) (ha : 0 ≤ a)
    (hRatio : ν ⊗ₘ η ≤ ENNReal.ofReal (Real.exp a) • (ν ⊗ₘ ρ)) :
    (∑ i, klDiv (μ ⊗ₘ κ.map (fun x => x i)) (μ ⊗ₘ π i)) ≤
      klDiv (μ ⊗ₘ κ) (ν ⊗ₘ η) + ENNReal.ofReal a := by
  calc
    _ ≤ klDiv (μ ⊗ₘ κ) (μ ⊗ₘ ρ) := hProduct W I X μ κ π ρ hπ
    _ ≤ klDiv (μ ⊗ₘ κ) (ν ⊗ₘ ρ) := by
      rw [klDiv_compProd_eq_add μ ν κ ρ]
      exact le_add_self
    _ ≤ _ := hChange _ _ _ _ a ha hRatio

/-- P2:L5763–5766, the contribution of one colour to the mean restoration error. -/
theorem entropyOneColourMean_of_product
    (hProduct : EntropyConditionalProduct.Stmt.{u, v, w})
    (hPinsker : EntropyKernelPinsker.Stmt.{u, w})
    (hMean : EntropyMeanWindowBound.Stmt.{u, v})
    (hTV : Bg.TotalVariation.Stmt.{w, w})
    (W : Type u) (I : Type v) [MeasurableSpace W] [Fintype I]
    (X : I → Type w) [∀ i, MeasurableSpace (X i)]
    [∀ i, MeasurableSpace.CountablyGenerated (X i)]
    (μ ν : Measure W) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (κ η : Kernel W (∀ i, X i)) [IsMarkovKernel κ] [IsMarkovKernel η]
    (π : ∀ i, Kernel W (X i)) [∀ i, IsMarkovKernel (π i)]
    (hπ : ∀ z, η z = Measure.pi (fun i => π i z))
    (h : ℕ) (hh : 0 < h) (hcard : (Fintype.card I : ℝ≥0∞) ≤ (h : ℝ≥0∞) ^ 2)
    (hfin : klDiv (μ ⊗ₘ κ) (ν ⊗ₘ η) < ∞) :
    (∑ i, ∫⁻ z, Bg.tv ((κ.map (fun x => x i)) z) (π i z) ∂μ) / (h : ℝ≥0∞) ^ 2 ≤
      (klDiv (μ ⊗ₘ κ) (ν ⊗ₘ η) / 2) ^ (1 / 2 : ℝ) / (h : ℝ≥0∞) := by
  let d := fun (i : I) z => Bg.tv ((κ.map (fun x => x i)) z) (π i z)
  have hmeas (i : I) : Measurable (d i) := by
    let : IsMarkovKernel (κ.map (fun x => x i)) :=
      Kernel.IsMarkovKernel.map κ (measurable_pi_apply i)
    exact (hPinsker W (X i) μ (κ.map (fun x => x i)) (π i)).1
  have hone (i : I) (z : W) : d i z ≤ 1 := by
    let : IsMarkovKernel (κ.map (fun x => x i)) :=
      Kernel.IsMarkovKernel.map κ (measurable_pi_apply i)
    let α : ProbabilityMeasure (X i) := ⟨(κ.map (fun x => x i)) z, inferInstance⟩
    let β : ProbabilityMeasure (X i) := ⟨π i z, inferInstance⟩
    exact (hTV (X i) (X i) α β β α β).1
  have hsq := entropyWindowSquare_of_product hProduct hPinsker W I X μ ν κ η π hπ
  simpa [d] using hMean W I μ d h 1 (klDiv (μ ⊗ₘ κ) (ν ⊗ₘ η))
    hh hcard (by simp) hfin hmeas hone (by simpa [d] using hsq)

end SigmaModel
