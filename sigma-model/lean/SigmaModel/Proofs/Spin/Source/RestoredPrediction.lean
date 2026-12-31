module

public import SigmaModel.Proofs.Spin.Source.ShiftedPrediction
public import SigmaModel.Proofs.Spin.Source.RowComparison
public import SigmaModel.Proofs.Spin.Source.SharpIdentity
public import SigmaModel.Proofs.Lift.Gluing.PeriodGeometry

/-!
# Quantitative comparison of the selected prediction rows
L3491–L3493. The restored input row composed with the folded predictor
and the restored output row agree up to the exponential tails of both
rows and of the lifted output field.
-/

public section

namespace SigmaModel.SpinSource

open ObsTorus ObsFold FarResidual
open scoped Matrix

/-- The comparison allows a general bounded vector-valued field. -/
theorem restored_prediction_match {X Y E : Type} [AddCommGroup X] [AddCommGroup Y]
    [Fintype Y] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {g : StepGrid} (P : Periods X) (Q : Periods Y) (hPQ : P.IsCoarse g Q)
    (K : Lattice → Lattice → ℝ) (hK : AbsBound K)
    (R : ℝ) (hR : 0 ≤ R) (hrow : ∀ i, ∑' j, |K i j| ≤ R)
    (ht : ∀ x Y Z, K (x + g.mat *ᵥ Z) (Y + Z) = K x Y)
    {r r' : ℕ} (o O : Lattice) (x : spinWindow o r) (Y₀ : spinWindow O r')
    (hx : x.1 = o) (hY : Y₀.1 = O)
    (p p' : Lattice → ℝ) (c C : ℝ) (hc : 0 < c)
    (hp : StarLe c o p C) (hp' : StarLe c O p' C)
    (hcomp : ∀ j, p' j = ∑' i, p i * K i j)
    (w : Y → E) (w' : Lattice → E) (B : ℝ) (hB : 0 ≤ B)
    (hw : ∀ y, ‖w y‖ ≤ B) (hw' : ∀ y, ‖w' y‖ ≤ B)
    (T : Finset Lattice) (ρ : ℝ) (hT : ∀ y ∉ T, ρ ≤ euclNorm (y - O))
    (hEq : ∀ y ∈ T, w (Q.proj (y - O)) = w' y) :
    let u := fun z : Lattice => ∑ y, foldKernel P.lift Q.proj K
      (P.proj (z - g.mat *ᵥ O)) y • w y
    ‖(∑ z : spinWindow o r, spinSharp x r p z • u z.1) -
      (∑ z : spinWindow O r', spinSharp Y₀ r' p' z • w' z.1)‖ ≤
      2 * (R * B) * (C * Real.exp (-c * (r / 10))) +
        2 * B * (C * Real.exp (-c * ρ)) +
        2 * B * (C * Real.exp (-c * (r' / 10))) := by
  classical
  intro u
  let S := (spinWindow o r).filter fun z => euclNorm (z - x.1) ≤ (r : ℝ) / 10
  let S' := (spinWindow O r').filter fun z => euclNorm (z - Y₀.1) ≤ (r' : ℝ) / 10
  obtain ⟨hpa, hptail⟩ := star_tail hc o p hp S (sharp_omitted_distance x hx)
  obtain ⟨hpa', hptail'⟩ := star_tail hc O p' hp' S' (sharp_omitted_distance Y₀ hY)
  have hTtail := (star_tail hc O p' hp' T hT).2
  let F := fun y => w (Q.proj (y - O))
  have hu (z : Lattice) : u z = rowAction K F z :=
    shifted_folded_prediction P Q hPQ K hK.row ht w B hw z O
  have H := composed_restored_row K hK R hR hrow p p' hpa hpa' hcomp F w' B hB
    (fun y => hw _) hw' T hEq S S' o O
  rw [sharp_sum_restored x r p u, sharp_sum_restored Y₀ r' p' w', hx, hY]
  simp only [hu]
  have hS : ((spinWindow o r).filter fun y => euclNorm (y - o) ≤ (r : ℝ) / 10) = S := by
    simp only [S, hx]
  have hS' : ((spinWindow O r').filter fun y => euclNorm (y - O) ≤ (r' : ℝ) / 10) = S' := by
    simp only [S', hY]
  rw [hS, hS']
  change ‖((∑ i ∈ S, p i • rowAction K F i) +
      ((∑' i, p i) - ∑ i ∈ S, p i) • rowAction K F o) -
    ((∑ j ∈ S', p' j • w' j) + ((∑' j, p' j) - ∑ j ∈ S', p' j) • w' O)‖ ≤ _
  exact H.trans (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left hptail (by positivity))
    (mul_le_mul_of_nonneg_left hTtail (by positivity)))
    (mul_le_mul_of_nonneg_left hptail' (by positivity)))

end SigmaModel.SpinSource
