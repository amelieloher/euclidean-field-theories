module

public import SigmaModel.Proofs.Pin.Patch.Coherent
public import SigmaModel.Proofs.Pin.Patch.Cutoff

/-! PinPatchTensor, L4517–L4526: the source range after period folding. -/

public section

namespace SigmaModel.PinPatch

open LiftOneProof

noncomputable section

variable {n L : ℕ} [NeZero L] {D : LiftStepData n L} {X : TorusChain} {i : ℕ}

local notation "s" => Real.log D.strength
local notation "A" => liftAux L D.strength

theorem source_range_single (H : Geometry D X i) (order : ℕ)
    (x y : LiftLabel (X.Grp i) n) (a : LiftLabel (X.Grp (i + 1)) n)
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n)
    (hfar : s ^ 22 < X.liftParentDist D.grid i x.1 a.1)
    (hzero : ∀ (S' : PinSource (AuxCoarse D) n),
      s ^ 13 < D.pinDiameter S' (auxAnchor D X i x.1) (secondSite D X i x.1 y.1) →
      D.pinUncutTensor order (completeQ D X i x.1 y.1 q V)
        (completeV D X i x.1 y.1 V) S'
        (auxAnchor D X i x.1, x.2) (secondSite D X i x.1 y.1, y.2) = 0) :
    D.pinLocalTensor order X i q V (.inl a) x y = 0 := by
  classical
  rw [entry]
  split_ifs with hd
  · rfl
  apply mul_eq_zero_of_right
  unfold foldSource

  apply Finset.sum_eq_zero
  intro j _
  split_ifs with hj
  · apply hzero
    by_contra! hh
    have hj' := congrArg Prod.fst hj
    have hnear : (A).liftParentDist D.grid 0 (auxAnchor D X i x.1) j.1 ≤ s ^ 13 :=
      (le_max_left _ _).trans ((le_max_right _ _).trans hh)
    have h := pulled_label_near H x.1 j.1 hnear
    change pull D X i x.1 j.1 = a.1 at hj'
    rw [hj'] at h
    exact (not_lt_of_ge h) hfar
  · rfl

theorem source_range_pair (H : Geometry D X i) (order : ℕ)
    (x y : LiftLabel (X.Grp i) n) (a b : LiftLabel (X.Grp (i + 1)) n)
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n)
    (hfar : s ^ 22 <
      max (X.liftParentDist D.grid i x.1 a.1) (X.liftParentDist D.grid i x.1 b.1))
    (hzero : ∀ (S' : PinSource (AuxCoarse D) n),
      s ^ 13 < D.pinDiameter S' (auxAnchor D X i x.1) (secondSite D X i x.1 y.1) →
      D.pinUncutTensor order (completeQ D X i x.1 y.1 q V)
        (completeV D X i x.1 y.1 V) S'
        (auxAnchor D X i x.1, x.2) (secondSite D X i x.1 y.1, y.2) = 0) :
    D.pinLocalTensor order X i q V (.inr (a,b)) x y = 0 := by
  classical
  rw [entry]
  split_ifs with hd
  · rfl
  apply mul_eq_zero_of_right
  unfold foldSource
  apply Finset.sum_eq_zero
  intro j _
  apply Finset.sum_eq_zero
  intro k _
  split_ifs with hj
  · apply hzero
    by_contra! hh
    have hj' := congrArg Prod.fst hj.1
    have hk' := congrArg Prod.fst hj.2
    have hnearj : (A).liftParentDist D.grid 0 (auxAnchor D X i x.1) j.1 ≤ s ^ 13 :=
      (le_max_left _ _).trans ((le_max_left _ _).trans
        ((le_max_right _ _).trans ((le_max_left _ _).trans hh)))
    have hneark : (A).liftParentDist D.grid 0 (auxAnchor D X i x.1) k.1 ≤ s ^ 13 :=
      (le_max_left _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_left _ _).trans hh)))
    have h := pulled_label_near H x.1 j.1 hnearj
    have hk := pulled_label_near H x.1 k.1 hneark
    change pull D X i x.1 j.1 = a.1 at hj'
    change pull D X i x.1 k.1 = b.1 at hk'
    rw [hj'] at h
    rw [hk'] at hk
    exact (not_lt_of_ge (max_le h hk)) hfar
  · rfl

end

end SigmaModel.PinPatch
