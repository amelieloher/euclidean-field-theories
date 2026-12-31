module

public import YMFlow.M3.Proofs.Annulus.GNorm
public import YMFlow.Lib.Ward.RV9

/-!
# l.annulus, helper: the loop function in coefficients (B:982)

`tT` of `¼Σ_{γε}F_{γε}Tr(ad_γ A₂ ad_ε A₁)` is `loopT` of the coefficient matrices (`tT_loop`), and the
coefficients of a product of matrix functions are the product of the coefficient matrices (`tM_mul`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Annulus

open YMFlow YMFlow.Lib.SUChart
open YMFlow.Lib.Ward (T3 tT tT_mul tT_sum)

variable {N : ℕ}

/-- The coefficient matrix of a matrix function of `t`. -/
def tM (f : ℝ → LieEnd N) : TM N := fun a b => tT (fun t => f t a b)

lemma tM_mul {E F : ℝ → LieEnd N} (hE : Lib.Taylor.SmoothM E) (hF : Lib.Taylor.SmoothM F) : tM (fun t => E t * F t) = mmul (tM E) (tM F) := by
  funext a b
  simp only [tM, mmul, Matrix.mul_apply]
  rw [YMFlow.M3.Proofs.Annulus.tT_fsum fun c => (hE a c).mul (hF c b)]
  exact Finset.sum_congr rfl fun c _ => tT_mul (hE a c).contDiffAt (hF c b).contDiffAt

lemma sum_rev3 {α : Type} [Fintype α] (f : α → α → α → ℝ) :
    ∑ x, ∑ y, ∑ z, f x y z = ∑ z, ∑ y, ∑ x, f x y z :=
  calc _ = ∑ x, ∑ z, ∑ y, f x y z := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ z, ∑ x, ∑ y, f x y z := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

lemma trace_expand (γ ε : LieIdx N) (A₂ A₁ : LieEnd N) :
    Matrix.trace (Cm N γ * A₂ * Cm N ε * A₁) =
      ∑ β₁, ∑ α₂, ∑ β₂, ∑ α₁, (Cm N γ β₁ α₂ * Cm N ε β₂ α₁) * (A₂ α₂ β₂ * A₁ α₁ β₁) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun β₁ _ => ?_
  rw [sum_rev3]
  refine Finset.sum_congr rfl fun α₂ _ => Finset.sum_congr rfl fun β₂ _ => Finset.sum_congr rfl fun α₁ _ => ?_
  ring

/-- **The loop in coefficients.** -/
lemma tT_loop {F A₂ A₁ : ℝ → LieEnd N} (hF : Lib.Taylor.SmoothM F) (h₂ : Lib.Taylor.SmoothM A₂) (h₁ : Lib.Taylor.SmoothM A₁) :
    tT (fun t => (1 / 4 : ℝ) * ∑ γ, ∑ ε, F t γ ε * Matrix.trace (Cm N γ * A₂ t * Cm N ε * A₁ t)) =
      loopT (tM F) (tM A₂) (tM A₁) := by
  simp only [trace_expand]
  have cd4 : ∀ γ ε β₁ α₂ β₂ α₁, ContDiff ℝ 2 (fun t => (Cm N γ β₁ α₂ * Cm N ε β₂ α₁) * (A₂ t α₂ β₂ * A₁ t α₁ β₁)) :=
    fun γ ε β₁ α₂ β₂ α₁ => contDiff_const.mul ((h₂ α₂ β₂).mul (h₁ α₁ β₁))
  have cdT : ∀ γ ε, ContDiff ℝ 2 (fun t => ∑ β₁, ∑ α₂, ∑ β₂, ∑ α₁,
      (Cm N γ β₁ α₂ * Cm N ε β₂ α₁) * (A₂ t α₂ β₂ * A₁ t α₁ β₁)) := fun γ ε =>
    ContDiff.sum fun β₁ _ => ContDiff.sum fun α₂ _ => ContDiff.sum fun β₂ _ => ContDiff.sum fun α₁ _ =>
      cd4 γ ε β₁ α₂ β₂ α₁
  rw [YMFlow.Lib.Ward.tT_const_mul, ← tT_dsum (F := fun γ ε t => F t γ ε * _) fun γ ε => (hF γ ε).mul (cdT γ ε)]
  unfold loopT trT
  congr 1
  refine Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun ε _ => ?_
  rw [tT_mul (hF γ ε).contDiffAt (cdT γ ε).contDiffAt]
  congr 1
  rw [tT_fsum fun β₁ => ContDiff.sum fun α₂ _ => ContDiff.sum fun β₂ _ => ContDiff.sum fun α₁ _ =>
    cd4 γ ε β₁ α₂ β₂ α₁]
  refine Finset.sum_congr rfl fun β₁ _ => ?_
  rw [tT_fsum fun α₂ => ContDiff.sum fun β₂ _ => ContDiff.sum fun α₁ _ => cd4 γ ε β₁ α₂ β₂ α₁]
  refine Finset.sum_congr rfl fun α₂ _ => ?_
  rw [tT_fsum fun β₂ => ContDiff.sum fun α₁ _ => cd4 γ ε β₁ α₂ β₂ α₁]
  refine Finset.sum_congr rfl fun β₂ _ => ?_
  rw [tT_fsum fun α₁ => cd4 γ ε β₁ α₂ β₂ α₁]
  refine Finset.sum_congr rfl fun α₁ _ => ?_
  rw [YMFlow.Lib.Ward.tT_const_mul, tT_mul (h₂ α₂ β₂).contDiffAt (h₁ α₁ β₁).contDiffAt]
  rfl

end YMFlow.M3.Proofs.Annulus
