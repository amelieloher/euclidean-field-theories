module

public import SigmaModel.Proofs.Cost.LabelOne.Fields

/-! Pulling out microscopic factors in the forward history integral, L4878. -/

public section

open MeasureTheory

namespace SigmaModel.CostLabelOne

/-- Finite sums of integrable history coefficients can be averaged term by term
against factors which depend on the microscopic spin configuration alone. -/
theorem liftHat_sum_mul {n J : ℕ} {X : TorusChain} {I : Type} [Fintype I]
    (g : ℕ → StepGrid) (b A : ℕ → ℝ) (β : ℝ) (hn : 2 ≤ n)
    (hreg : ∀ i < J, (g i).IsRegular A ∧ 0 < b i)
    (f : I → X.LocHistory J n → ℝ) (a : I → Config (X.Grp 0) n → ℝ)
    (hf : ∀ i, Integrable (f i) (X.locHistoryLaw g b β J)) :
    ∀ᵐ η ∂X.locMarginal g b β 0,
      X.liftHat g b (fun ω => ∑ i, f i ω * a i (ω 0)) η =
        ∑ i, X.liftHat g b (f i) η * a i η := by
  have hfi (i : I) := (Tools.liftHat_integrable X g b A hn β hreg (f i) (hf i)).1
  filter_upwards [ae_all_iff.2 hfi] with η hη
  let F (i : I) (V : ∀ j : Fin J, Config (X.Grp (j.val + 1)) n) :=
    f i (Fin.cases η V)
  let μ := X.liftFutureLaw (J := J) g b η
  change (∫ V, ∑ i, F i V * a i η ∂μ) = ∑ i, (∫ V, F i V ∂μ) * a i η
  rw [integral_finsetSum _ (fun i _ => (hη i).mul_const _)]
  simp only [integral_mul_const]
  rfl

open FormCalc in
/-- The hat of a copied action is the sum of plane actions of the averaged coefficients. -/
theorem hat_copy {n J : ℕ} {t : ℕ → ℕ} [∀ j, NeZero (t j)]
    (g : ℕ → StepGrid) (b : ℕ → ℝ) (β : ℝ) (A : ℕ → ℝ)
    (hn : 2 ≤ n) (hreg : ∀ i < J, (g i).IsRegular A ∧ 0 < b i)
    (k : ℕ) (F : LiftLabel ((rectChain t t).Grp (0 + k)) n →
      (rectChain t t).LocHistory J n → ℝ)
    (hF : ∀ α, Integrable (F α) ((rectChain t t).locHistoryLaw g b β J)) :
    (fun η I => (rectChain t t).liftHat g b
      (fun ω => costOneAction ((rectChain t t).liftCopy g 0 k)
        (fun α => F α ω) (ω 0) I) η) =ᵐ[(rectChain t t).locMarginal g b β 0]
    (fun η I => ∑ τ : Bg.RotPlane n, planeField τ (fun x q =>
      -(rectChain t t).liftHat g b (F ((rectChain t t).liftAncestor g 0 k x, τ)) q) η I) := by
  classical
  let X := rectChain t t
  let μ₀ := X.locMarginal (n := n) g b β 0
  let a (I : Idx (Site (t 0) (t 0)) n 1) (τ : Bg.RotPlane n) (η : Config (X.Grp 0) n) :=
    rotField (planeGen τ.1.1 τ.1.2) η (I 0).1 (I 0).2
  let f (I : Idx (Site (t 0) (t 0)) n 1) (τ : Bg.RotPlane n) :=
    -(F (X.liftAncestor g 0 k (I 0).1, τ))
  have h (I : Idx (Site (t 0) (t 0)) n 1) :
      ∀ᵐ η ∂μ₀, X.liftHat g b (fun ω => ∑ τ, f I τ ω * a I τ (ω 0)) η =
        ∑ τ, X.liftHat g b (f I τ) η * a I τ η :=
    liftHat_sum_mul g b A β hn hreg (f I) (a I) (fun τ => (hF _).neg)
  filter_upwards [ae_all_iff.2 h] with η hη
  funext I
  have hf : (fun ω => costOneAction (X.liftCopy g 0 k) (fun α => F α ω) (ω 0) I) =
      fun ω => ∑ τ, f I τ ω * a I τ (ω 0) := by
    funext ω
    exact copy_action g k (fun α => F α ω) (ω 0) I
  rw [hf, hη I]
  apply Finset.sum_congr rfl
  intro τ _
  rw [planeField_apply]
  simp only [f, a, TorusChain.liftHat, Pi.neg_apply, integral_neg]
  rfl

end SigmaModel.CostLabelOne
