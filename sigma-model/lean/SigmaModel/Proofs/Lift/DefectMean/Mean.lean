module

public import SigmaModel.Proofs.Lift.Twisted.Normalization
public import SigmaModel.Statements.Lift.Error

/-! Conditional mean of the input divergence and output score, L3856–L3862.
The differentiated normalization at L4111–L4117 also supplies the total defect mean. -/

public section

open MeasureTheory
open scoped Matrix
namespace SigmaModel
open Bg Tools LiftTwisted

private theorem basis_const {G : Type} [Fintype G] {n : ℕ}
    (α : LiftLabel G n) (q : Config G n) :
    liftBasisDeriv α (fun _ => (1 : ℝ)) q = 0 := by
  rw [show (fun _ : Config G n => (1 : ℝ)) =
    (fun v => (fun _ : G → Amb n => (1 : ℝ)) (ambientConfig v)) from rfl,
    liftBasisDeriv_eq_rotDeriv α (differentiable_const 1)]
  simp [rotDeriv]

private theorem input_mean {n : ℕ} (hn : 2 ≤ n) (X : TorusChain)
    (g : ℕ → StepGrid) (A : ℕ → ℝ) (b : ℕ → ℝ) (β : ℝ) (i : ℕ)
    (hr : ∀ k < i + 1, (g k).IsRegular A ∧ 0 < b k)
    (U : LiftKernel (X.Grp i) (X.Grp (i + 1)) n) (hU : LiftSmoothKernel U)
    (V : Config (X.Grp (i + 1)) n) (a : LiftLabel (X.Grp (i + 1)) n → ℝ) :
    let π := X.locBelow g b β i V
    let input := fun q => liftDiv (fun p => X.liftReverseAction g b β i p V)
      (fun p => U p V *ᵥ a) q
    Integrable input π ∧ (∫ q, input q ∂π) = 0 := by
  classical
  intro π input
  let term (α : LiftLabel (X.Grp i) n) q :=
    (U q V *ᵥ a) α * liftBasisDeriv α (fun p => X.liftReverseAction g b β i p V) q -
      liftBasisDeriv α (fun p => (U p V *ᵥ a) α) q
  have hterm (α) : Integrable (term α) π ∧ (∫ q, term α q ∂π) = 0 := by
    obtain ⟨c, hc, ec⟩ := coeff_smooth hU a α
    have he := reverse_integral_by_parts hn X g A b β i hr V α.1
      (planeGenerator α.2) (LocFreeMoment.spinGenerator_skew _ _)
      (fun _ => 1) (fun q => (U q V *ᵥ a) α)
      ⟨fun _ => 1, contDiff_const, fun _ => rfl⟩
      ⟨fun p => c (p, ambientConfig V),
        (hc.comp (contDiff_id.prodMk contDiff_const)).of_le (by simp), fun q => ec q V⟩ 1
    have hz (q : Config (X.Grp i) n) :
        locWordDeriv [(α.1, planeGenerator α.2)] (fun _ => 1) q = 0 := basis_const α q
    simp only [hz, one_mul, mul_one, mul_zero, integral_zero] at he
    exact ⟨he.2.1, he.2.2.symm⟩
  change Integrable (fun q => ∑ α, term α q) π ∧
    (∫ q, (∑ α, term α q) ∂π) = 0
  refine ⟨integrable_finsetSum _ (fun α _ => (hterm α).1), ?_⟩
  rw [integral_finsetSum _ (fun α _ => (hterm α).1)]
  simp only [fun α => (hterm α).2, Finset.sum_const_zero]

theorem LiftDefectMeanZero.proof : LiftDefectMeanZero.Stmt := by
  classical
  intro n hn g A b β J X hcompat hr i hi U hU V a π D input output
  have hr' : ∀ k < i + 1, (g k).IsRegular A ∧ 0 < b k :=
    fun k hk => hr k (by omega)
  obtain ⟨hiL, hi0⟩ := input_mean (by omega) X g A b β i hr' U hU V a
  have h := LiftTwistedNormalization.proof n hn g A b β J X hcompat hr i hi U hU a V 0
  have he : (fun q => (liftAlong U a (fun _ _ => 1) q V -
      X.liftError g b β i U a q V * 1)) = fun q => -(input q + output q) := by
    funext q
    simp [liftAlong, basis_const, TorusChain.liftError, liftJointDiv, input, output, D]
  change Integrable (fun q => _) π ∧ (∫ q, _ ∂π) = 0 at h
  simp only [Nat.zero_add, Function.iterate_one] at h
  rw [he] at h
  have hs : Integrable (fun q => input q + output q) π := by
    have hh := h.1.neg
    change Integrable (fun q => -(-(input q + output q))) π at hh
    simpa only [neg_neg] using hh
  change Integrable input π at hiL
  change (∫ q, input q ∂π) = 0 at hi0
  have ho : Integrable output π := by
    have hh := hs.sub hiL
    change Integrable (fun q => input q + output q - input q) π at hh
    simpa only [add_sub_cancel_left] using hh
  have hzero : (∫ q, -(input q + output q) ∂π) = 0 := h.2
  rw [integral_neg, integral_add hiL ho, hi0, zero_add, neg_eq_zero] at hzero
  exact ⟨hiL, ho, hi0, hzero⟩

end SigmaModel
