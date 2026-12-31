module

public import SigmaModel.Statements.Pin.Local
public import SigmaModel.Proofs.Lift.Equivariance.Completion

/-! PinPatchTensor, L4517–L4526: formula on a common two-site completion. -/

@[expose] public section

namespace SigmaModel.PinPatch

open scoped Matrix
open LiftOneProof

noncomputable section

variable {n L : ℕ} [NeZero L] (D : LiftStepData n L) (X : TorusChain) (i : ℕ)

local notation "s" => Real.log D.strength

def blocks (x y : X.Grp i) : Finset (X.Grp (i + 1)) :=
  open Classical in
  X.liftBlocks D.grid i x (s ^ 20) ∪ X.liftBlocks D.grid i y (s ^ 20)

def completeV (x y : X.Grp i) (V : Config (X.Grp (i + 1)) n) : Config (AuxCoarse D) n :=
  open Classical in
  fun j => if pull D X i x j ∈ blocks D X i x y then V (pull D X i x j)
    else V ((X.per (i + 1)).proj (anchor D X i x))

def completeQ (x y : X.Grp i) (q : Config (X.Grp i) n)
    (V : Config (X.Grp (i + 1)) n) : Config (AuxFine D) n :=
  open Classical in
  fun j => if (X.per i).blockOf D.grid (X.per (i + 1)) (pullFine D X i x j) ∈
      blocks D X i x y then q (pullFine D X i x j)
    else completeV D X i x y V (D.chart.parent j)

def displacement (x y : X.Grp i) : Lattice :=
  open Classical in
  ∑ z ∈ spinWindow 0 ⌈s ^ 13⌉₊,
    if (X.per i).proj z = y - x ∧ euclNorm z ≤ s ^ 13 then z else 0

def secondSite (x y : X.Grp i) : AuxFine D :=
  ((liftAux L D.strength).per 0).proj
    ((X.per i).lift x - D.grid.mat *ᵥ anchor D X i x + displacement D X i x y)

def foldSource (x : X.Grp i) (K : PinSource (AuxCoarse D) n → ℝ)
    (S : PinSource (X.Grp (i + 1)) n) : ℝ :=
  open Classical in
  let out := fun (j : LiftLabel (AuxCoarse D) n) => (pull D X i x j.1, j.2)
  match S with
  | .inl a => ∑ j, if out j = a then K (.inl j) else 0
  | .inr (a, b) => ∑ j, ∑ k, if out j = a ∧ out k = b then K (.inr (j, k)) else 0

theorem entry (order : ℕ) (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n)
    (S : PinSource (X.Grp (i + 1)) n) (x y : LiftLabel (X.Grp i) n) :
    D.pinLocalTensor order X i q V S x y =
      if s ^ 13 < (X.per i).dist x.1 y.1 then 0 else
        D.pinCutoff X i x.1 y.1 (s ^ 20) s (2 * s) q V *
          foldSource D X i x.1
            (fun S' => D.pinUncutTensor order (completeQ D X i x.1 y.1 q V)
              (completeV D X i x.1 y.1 V) S'
              (auxAnchor D X i x.1, x.2) (secondSite D X i x.1 y.1, y.2)) S := by
  classical
  unfold LiftStepData.pinLocalTensor
  simp only [Matrix.of_apply]
  by_cases hd : s ^ 13 < (X.per i).dist x.1 y.1
  · simp only [hd, true_or, ite_true]
  · by_cases hc : D.pinCutoff X i x.1 y.1 (s ^ 20) s (2 * s) q V = 0
    · simp only [hd, hc, false_or, ite_true, ite_false, zero_mul]
    · simp only [hd, hc, false_or, ite_false]
      rfl

omit [NeZero L] in
theorem cutoff_symm (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n)
    (x y : X.Grp i) :
    D.pinCutoff X i x y (s ^ 20) s (2 * s) q V =
      D.pinCutoff X i y x (s ^ 20) s (2 * s) q V := by
  classical
  unfold LiftStepData.pinCutoff
  rw [Finset.union_comm]

end

end SigmaModel.PinPatch
