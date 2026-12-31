module

public import SigmaModel.Proofs.Cost.LabelTwo.Averages
public import SigmaModel.Proofs.Cost.LabelTwo.CopyField
public import SigmaModel.Proofs.Loc.Reflection.Density
public import SigmaModel.Proofs.Cost.LabelTwo.Pairing

/-! Forward integration commutes with the rotation action for a copy, L4878. -/

public section

open MeasureTheory
open scoped Matrix ENNReal InnerProductSpace

namespace SigmaModel.CostLabelTwo

open FormCalc

variable {n J k : ℕ} {t : ℕ → ℕ} [∀ i, NeZero (t i)]
local notation "X" => rectChain t t
local notation "G" => Site (t 0) (t 0)
local notation "Ω" => Config G n
local notation "Λ" => LiftLabel (Site (t (0 + k)) (t (0 + k))) n

theorem hat_copyAction_ae (hn : 3 ≤ n) (g : ℕ → StepGrid) (A : ℕ → ℝ)
    (b : ℕ → ℝ) (β : ℝ) (hr : ∀ j < J, (g j).IsRegular A ∧ 0 < b j)
    (F : Λ → Λ → (X).LocHistory J n → ℝ)
    (hF : ∀ α α', Integrable (F α α') ((X).locHistoryLaw g b β J)) :
    (fun η I => (X).liftHat g b
      (fun ω => costTwoAction ((X).liftCopy g 0 k)
        (Matrix.of fun α α' => F α α' ω) (ω 0) I) η) =ᵐ[torusLaw β (t 0) (t 0) n]
      fun η I => costTwoAction ((X).liftCopy g 0 k)
        (Matrix.of fun α α' => (X).liftHat g b (F α α') η) η I := by
  classical
  have h (α α' : Λ) := (Tools.liftHat_integrable (n := n) (J := J) (rectChain t t) g b
    A (show 2 ≤ n by omega) β hr (F α α') (hF α α')).1
  have he := LocReflectionProof.rectangular_marginal_zero (n := n) t t g b β (by omega)
  simp only [he] at h
  filter_upwards [ae_all_iff.2 (fun α => ae_all_iff.2 (h α))] with η hη
  funext I
  let H (α α' : Λ) := wedgeArr
    (fun xi => liftGenerator ((X).liftCopy g 0 k *ᵥ
      @Pi.single Λ (fun _ => ℝ) _ (Classical.decEq _) α 1) xi.1 (η xi.1) xi.2)
    (fun xi => liftGenerator ((X).liftCopy g 0 k *ᵥ
      @Pi.single Λ (fun _ => ℝ) _ (Classical.decEq _) α' 1) xi.1 (η xi.1) xi.2) I
  let κ := (X).liftFutureLaw (n := n) (J := J) g b η
  let f (α α' : Λ) (V : ∀ j : Fin J, Config ((X).Grp (j.val + 1)) n) :=
    F α α' (Fin.cases η V)
  change (∫ V, (∑ α : Λ, ∑ α' : Λ, f α α' V * H α α') / 2 ∂κ) =
    (∑ α : Λ, ∑ α' : Λ, ((∫ V, f α α' V ∂κ)) * H α α') / 2
  have hi (α α' : Λ) : Integrable (fun V => f α α' V * H α α') κ :=
    (hη α α').mul_const _
  rw [integral_div, integral_finsetSum _ (fun α _ =>
    integrable_finsetSum _ (fun α' _ => hi α α'))]
  congr 1
  apply Finset.sum_congr rfl
  intro α _
  rw [integral_finsetSum _ (fun α' _ => hi α α')]
  exact Finset.sum_congr rfl fun α' _ => integral_mul_const _ _

/-- Changing the microscopic field on a null set leaves the conditional pairing unchanged. -/
theorem pairing_congr_ae {R : ℕ} [NeZero R] {β : ℝ}
    {Q : Finset (Site R R)} {v : Config (Site R R) n → ℝ}
    {U U' V : Config (Site R R) n → Idx (Site R R) n 2 → ℝ}
    (hn : 0 < n) (h : U =ᵐ[torusLaw β R R n] U') :
    costBoxPairing β Q v U V = costBoxPairing β Q v U' V := by
  unfold costBoxPairing
  apply integral_congr_ae
  filter_upwards [CostBudget.ae_glue (Q := Q) hn h] with η hη
  have he : boxCls β Q U η = boxCls β Q U' η := by
    apply CostBudget.cls_congr_ae
    filter_upwards [hη] with q hq
    unfold boxArr
    rw [hq]
  rw [he]

end SigmaModel.CostLabelTwo
