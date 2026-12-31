module

public import SigmaModel.Proofs.Lift.OffsetZeros.Common
public import SigmaModel.Proofs.Lift.OffsetZeros.Action

/-! LiftOffsetZeros, L4086–L4094. Common rotations, and cancellation in every tensor slot. -/

public section

open scoped Matrix
namespace SigmaModel.LiftOffset

open Bg Tools LiftTwisted
open Classical
noncomputable section

variable {G H : Type} [Fintype G] [Fintype H] {n : ℕ}

/-- Iterate the same-plane fields in the order of the offset tensor. -/
private def iter (U : LiftKernel G H n) (τ : RotPlane n) {h : ℕ} (Z : Fin h → H)
    (F : Config G n → Config H n → ℝ) : Config G n → Config H n → ℝ :=
  liftAlongWord U (List.ofFn (fun j => (Z j,τ))).reverse F

private theorem iter_zero (U : LiftKernel G H n) (τ : RotPlane n)
    (Z : Fin 0 → H) (F : Config G n → Config H n → ℝ) :
    iter U τ Z F = F := by simp [iter, liftAlongWord]

private theorem iter_succ (U : LiftKernel G H n) (τ : RotPlane n)
    {h : ℕ} (Z : Fin (h+1) → H) (F : Config G n → Config H n → ℝ) :
    iter U τ Z F =
      liftAlong U (Pi.single (Z (Fin.last h),τ) 1) (iter U τ (fun j => Z j.castSucc) F) := by
  simp only [iter, List.ofFn_succ', List.concat_eq_append, List.reverse_concat, liftAlongWord]

private theorem iter_smooth {U : LiftKernel G H n} (hU : LiftSmoothKernel U)
    (τ : RotPlane n) {h : ℕ} (Z : Fin h → H)
    {F : Config G n → Config H n → ℝ} (hs : Smooth F) : Smooth (iter U τ Z F) := by
  induction h with
  | zero => rw [iter_zero]; exact hs
  | succ h ih =>
    rw [iter_succ]
    exact liftAlong_smooth hU _ (ih _)

private theorem iter_invariant {U : LiftKernel G H n} (hU : LiftSmoothKernel U)
    (τ : RotPlane n)
    (he : ∀ q V (r : Amb n ≃ₗᵢ[ℝ] Amb n) (A : LiftLabel H n → ℝ),
      U (rotConfig r q) (rotConfig r V) *ᵥ liftConj r A = liftConj r (U q V *ᵥ A))
    {h : ℕ} (Z : Fin h → H) {F : Config G n → Config H n → ℝ} (hs : Smooth F)
    (hInv : ∀ t q V, F (rotConfig (planeFlow τ t) q) (rotConfig (planeFlow τ t) V) = F q V)
    (t : ℝ) (q : Config G n) (V : Config H n) :
    iter U τ Z F (rotConfig (planeFlow τ t) q) (rotConfig (planeFlow τ t) V) =
      iter U τ Z F q V := by
  induction h generalizing q V with
  | zero => rw [iter_zero]; exact hInv _ _ _
  | succ h ih =>
    rw [iter_succ]
    exact along_rotate _ _ (single_conj_fixed _ τ (flow_conj_fixed τ t) _)
      (fun p v => he p v _ _) (iter_smooth hU τ _ hs) (ih _) q V

private theorem iter_sum_source {U : LiftKernel G H n} (hU : LiftSmoothKernel U)
    (τ : RotPlane n) {h : ℕ} (Z : Fin h → H)
    (F : H → Config G n → Config H n → ℝ) (hs : ∀ y, Smooth (F y))
    (hz : ∀ q V, ∑ y, F y q V = 0) (q : Config G n) (V : Config H n) :
    ∑ y, iter U τ Z (F y) q V = 0 := by
  induction h generalizing q V with
  | zero => simp only [iter_zero]; exact hz _ _
  | succ h ih =>
    simp only [iter_succ]
    rw [← along_sum _ _ (fun y => iter_smooth hU τ _ (hs y))]
    have he : (fun p v => ∑ y, iter U τ (fun j : Fin h => Z j.castSucc) (F y) p v) =
        fun _ _ => 0 := funext fun p => funext fun v => ih _ p v
    rw [he, along_zero]

omit [Fintype H] in
private theorem update_last_tail {h : ℕ} (Z : Fin (h+1) → H) (y : H) :
    (fun j : Fin h => Function.update Z (Fin.last h) y j.castSucc) =
      fun j => Z j.castSucc := by
  funext j
  exact Function.update_of_ne (Fin.castSucc_ne_last j) _ _

omit [Fintype H] in
private theorem update_cast_tail {h : ℕ} (Z : Fin (h+1) → H) (j : Fin h) (y : H) :
    (fun k : Fin h => Function.update Z j.castSucc y k.castSucc) =
      Function.update (fun k : Fin h => Z k.castSucc) j y := by
  funext k
  by_cases hk : k = j
  · subst k
    simp
  · rw [Function.update_of_ne (fun h => hk (Fin.castSucc_inj.mp h)),
      Function.update_of_ne hk]

private theorem iter_sum_slot {U : LiftKernel G H n} (hU : LiftSmoothKernel U)
    (τ : RotPlane n)
    (he : ∀ q V (r : Amb n ≃ₗᵢ[ℝ] Amb n) (A : LiftLabel H n → ℝ),
      U (rotConfig r q) (rotConfig r V) *ᵥ liftConj r A = liftConj r (U q V *ᵥ A))
    (hRow : ∀ q V (a : RotPlane n → ℝ) x, (U q V *ᵥ fun Y => a Y.2) x = a x.2)
    {h : ℕ} (Z : Fin h → H) (j : Fin h) {F : Config G n → Config H n → ℝ}
    (hs : Smooth F)
    (hInv : ∀ t q V, F (rotConfig (planeFlow τ t) q) (rotConfig (planeFlow τ t) V) = F q V)
    (q : Config G n) (V : Config H n) :
    ∑ y, iter U τ (Function.update Z j y) F q V = 0 := by
  induction h generalizing q V with
  | zero => exact j.elim0
  | succ h ih =>
    refine Fin.lastCases ?_ (fun k => ?_) j
    · simp only [iter_succ, Function.update_self, update_last_tail]
      rw [← common_along_sum]
      exact common_along_zero hRow τ (iter_smooth hU τ _ hs)
        (fun t p v => iter_invariant hU τ he _ hs hInv t p v) q V
    · simp only [iter_succ, Function.update_of_ne (Fin.castSucc_ne_last k).symm,
        update_cast_tail]
      rw [← along_sum _ _ (fun y => iter_smooth hU τ _ hs)]
      have he' : (fun p v => ∑ y, iter U τ
          (Function.update (fun l : Fin h => Z l.castSucc) k y) F p v) =
          fun _ _ => 0 := funext fun p => funext fun v => ih _ k p v
      rw [he', along_zero]

end
end SigmaModel.LiftOffset

namespace SigmaModel

open Bg Tools LiftTwisted LiftOffset
open Classical

theorem LiftOffsetZeros.proof : LiftOffsetZeros.Stmt := by
  intro n hn g A b β J X hX hr i hi U hU hRow he
  let S := X.liftReverseAction (n := n) g b β i
  have hS : Smooth S := reverse_smooth (by omega) X g A b β i
    (fun k hk => hr k (by omega))
  have hSI (r : Amb n ≃ₗᵢ[ℝ] Amb n) (q : Config (X.Grp i) n)
      (V : Config (X.Grp (i+1)) n) :
      S (rotConfig r q) (rotConfig r V) = S q V :=
    X.liftReverseAction_rotate g b β i r q V
  intro h τ q V
  let F := fun y => liftJointDiv S U (Pi.single (y,τ) 1)
  have hs (y : X.Grp (i+1)) : Smooth (F y) := jointDiv_smooth hU _ hS
  have hz (p : Config (X.Grp i) n) (v : Config (X.Grp (i+1)) n) :
      ∑ y, F y p v = 0 := by
    change ∑ y, liftJointDiv S U (Pi.single (y,τ) 1) p v = 0
    rw [← common_div_sum hU, common_div_along hRow]
    exact common_along_zero hRow τ hS (fun t p v => hSI (planeFlow τ t) p v) p v
  have hInv (y : X.Grp (i+1)) (t : ℝ) (p : Config (X.Grp i) n)
      (v : Config (X.Grp (i+1)) n) :
      F y (rotConfig (planeFlow τ t) p) (rotConfig (planeFlow τ t) v) = F y p v :=
    jointDiv_rotate hU _ _ (single_conj_fixed _ τ (flow_conj_fixed τ t) y)
      (fun p v => he p v _ _) hS (hSI _) p v
  constructor
  · intro Z
    exact iter_sum_source hU τ Z F hs hz q V
  · intro y Z j
    exact iter_sum_slot hU τ he hRow Z j (hs y) (hInv y) q V

end SigmaModel
