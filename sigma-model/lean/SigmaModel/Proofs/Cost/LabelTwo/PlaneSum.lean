module

public import SigmaModel.Proofs.Cost.LabelTwo.HatField
public import SigmaModel.Proofs.Cost.LabelTwo.HistoryData

/-! Sum over the two coordinate planes and the half weight on ordered labels,
L4874 and L4896–L4898. -/

public section

open MeasureTheory
open scoped ENNReal Matrix

namespace SigmaModel.CostLabelTwo

open FormCalc

variable {n J k : ℕ} {t : ℕ → ℕ} [∀ i, NeZero (t i)]
local notation "X" => rectChain t t
local notation "G" => Site (t 0) (t 0)
local notation "Λ" => LiftLabel (Site (t (0 + k)) (t (0 + k))) n
local notation "Ω" => Config G n

/-- Forward means of half-weighted coefficients give the actual two-label field. -/
theorem forward_copy_plane_sum (hn : 3 ≤ n) (g : ℕ → StepGrid) (A : ℕ → ℝ)
    (b : ℕ → ℝ) (β : ℝ) (hr : ∀ j < J, (g j).IsRegular A ∧ 0 < b j)
    (F : Λ → Λ → (X).LocHistory J n → ℝ)
    (hF : ∀ α α', Integrable (F α α') ((X).locHistoryLaw g b β J)) :
    (fun η I => (X).liftHat g b
      (fun ω => costTwoAction ((X).liftCopy g 0 k)
        (Matrix.of fun α α' => F α α' ω) (ω 0) I) η) =ᵐ[torusLaw β (t 0) (t 0) n]
      fun η I => ∑ z : Bg.RotPlane n × Bg.RotPlane n,
        orderedPairField (planeGen z.1.1.1 z.1.1.2) (planeGen z.2.1.1 z.2.1.2)
          (fun x y => (X).liftHat g b
            (fun ω => F ((X).liftAncestor g 0 k x, z.1)
              ((X).liftAncestor g 0 k y, z.2) ω / 2)) η I := by
  classical
  filter_upwards [hat_copyAction_ae hn g A b β hr F hF] with η hη
  funext I
  rw [congrFun hη I]
  unfold TorusChain.liftCopy
  rw [copyAction_eq ((X).liftAncestor g 0 k)]
  rw [Fintype.sum_prod_type (f := fun z : Bg.RotPlane n × Bg.RotPlane n =>
    orderedPairField (planeGen z.1.1.1 z.1.1.2) (planeGen z.2.1.1 z.2.1.2)
      (fun x y => (X).liftHat g b (fun ω => F ((X).liftAncestor g 0 k x, z.1)
        ((X).liftAncestor g 0 k y, z.2) ω / 2)) η I)]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro τ _
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro σ _
  have he (α α' : Λ) :
      (X).liftHat g b (fun ω => F α α' ω / 2) η =
        (X).liftHat g b (F α α') η / 2 := by
    unfold TorusChain.liftHat
    exact integral_div _ _
  simp only [orderedPairField, he]
  ring

/-- The norm of the coefficients with a fixed pair of planes is bounded by
the full ordered-label pair norm, up to its factor of sqrt two. -/
theorem plane_majorant_le (μ : Measure ((X).LocHistory J n)) (q : ℝ)
    (F : Λ → Λ → (X).LocHistory J n → ℝ) (τ σ : Bg.RotPlane n)
    (w : Site (t (0 + k)) (t (0 + k)) → Site (t (0 + k)) (t (0 + k)) → ℝ)
    (hw : ∀ a b, 0 ≤ w a b ∧ w a b ≤ lpNorm (F (a, τ) (b, σ)) (ENNReal.ofReal q) μ) :
    Real.sqrt (∑ z : (X).Grp (0 + k) × (X).Grp (0 + k), w z.1 z.2 ^ 2) ≤
      2 * pairNorm μ q F := by
  classical
  let e : (X).Grp (0 + k) × (X).Grp (0 + k) ↪ Λ × Λ :=
    ⟨fun z => ((z.1, τ), (z.2, σ)), by
      intro a b h
      exact Prod.ext (congrArg (fun z : Λ × Λ => z.1.1) h)
        (congrArg (fun z : Λ × Λ => z.2.1) h)⟩
  have hs :
      (∑ z : (X).Grp (0 + k) × (X).Grp (0 + k),
        lpNorm (F (z.1, τ) (z.2, σ)) (ENNReal.ofReal q) μ ^ 2) ≤
        ∑ z : Λ × Λ, lpNorm (F z.1 z.2) (ENNReal.ofReal q) μ ^ 2 := by
    calc
      _ = ∑ z ∈ Finset.univ.map e, lpNorm (F z.1 z.2) (ENNReal.ofReal q) μ ^ 2 :=
        (Finset.sum_map _ e _).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => sq_nonneg _)
  have h := Real.sqrt_le_sqrt
    ((Finset.sum_le_sum fun z (_ : z ∈ Finset.univ) =>
      pow_le_pow_left₀ (hw z.1 z.2).1 (hw z.1 z.2).2 2).trans hs)
  unfold pairNorm Bg.MixedNorm.squareNorm
  have h2 : 0 < Real.sqrt 2 := by positivity
  refine h.trans ?_
  rw [← mul_div_assoc]
  apply (le_div_iff₀ h2).2
  have ht : Real.sqrt 2 ≤ 2 := by norm_num
  exact (mul_le_mul_of_nonneg_left ht (Real.sqrt_nonneg _)).trans_eq (mul_comm _ _)

end SigmaModel.CostLabelTwo
