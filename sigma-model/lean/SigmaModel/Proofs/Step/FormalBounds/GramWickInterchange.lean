module

public import SigmaModel.Proofs.Step.FormalBounds.GramWick

/-! Interchange of absolutely convergent Wick sums (L1943, L1960). -/

public section

namespace SigmaModel.FormalBoundsEstimates

open StepEvaluation

variable {X X' : Type}

private theorem scalar_interchange {ι κ : Type*} (a : ι → κ → ℝ) (b : κ → ℝ)
    (hs : Summable (fun p : ι × κ => a p.1 p.2 * b p.2)) :
    (∑' m, (∑' i, a i m) * b m) = ∑' i, ∑' m, a i m * b m := by
  calc
    _ = ∑' m, ∑' i, a i m * b m := tsum_congr fun m => tsum_mul_right.symm
    _ = _ := hs.tsum_comm

/-- Interchange of a bounded-degree Wick map and an absolutely bounded sum. -/
theorem gramMean_gramSum {ι : Type*} {ω : Leg X X' → ℝ} (hω : ∀ a, 1 ≤ ω a)
    {C : X → X → ℝ} {B : ℝ} (hB : 0 ≤ B) (hC : ∀ x y, |C x y| ≤ B)
    (n D : ℕ) {F : ι → Gram X X'} {b : ι → ℝ}
    (hF : ∀ i, (F i).NormLe ω (b i)) (hb : Summable b) (hd : ∀ i, LetterDegree D (F i)) :
    gramMean n C (gramSum F) = gramSum (fun i => gramMean n C (F i)) := by
  apply MvPowerSeries.ext
  intro k
  have hprod := mean_joint (ω := ω) (C := C) (F := F) (b := b) hω hB hC n D hF hb hd k
  let a : ι → Monomial X X' → ℝ := fun i m => MvPowerSeries.coeff m (F i)
  let b : Monomial X X' → ℝ := fun m =>
    MvPowerSeries.coeff k (polyMean n C (MvPolynomial.monomial m 1) : Gram X X')
  calc
    _ = ∑' m, MvPowerSeries.coeff m (gramSum F) * b m :=
      coeff_gramMean_formula n C (gramSum F) k
    _ = ∑' m, (∑' i, a i m) * b m :=
      tsum_congr fun m => congrArg (fun z => z * b m) (coeff_gramSum_formula F m)
    _ = ∑' i, ∑' m, a i m * b m := scalar_interchange a b hprod
    _ = ∑' i, MvPowerSeries.coeff k (gramMean n C (F i)) :=
      tsum_congr fun i => (coeff_gramMean_formula n C (F i) k).symm
    _ = _ := (coeff_gramSum_formula (fun i => gramMean n C (F i)) k).symm


end SigmaModel.FormalBoundsEstimates
