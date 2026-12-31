module

public import SigmaModel.Defs.Drift.Map

/-!
# p.drift.map, L2350–2373

The constant-argument identity uses a derivative in m-1 independent labels.
The sites where the square root can be differentiated form a finite set.
-/

@[expose] public section

open scoped Matrix

namespace SigmaModel

noncomputable section

/-- The `(m-1)`-st derivative of the lower-arity part of the infinitesimal
common rotation. The argument `x` is retained by the lower tensor. -/
def driftWardRemainder {d k : ℕ} {X : Type} [DecidableEq X]
    (T : DriftTensors d X) (I : Fin k → X) (u : Fin k → Amb d) (w : Amb d) : ℝ :=
  iteratedFDeriv ℝ k (fun z : Fin k → ℝ =>
    ∑ x ∈ Finset.univ.image I,
      let v := ∑ i, if I i = x then z i • u i else 0
      (Real.sqrt (1 - ‖v‖ ^ 2) - 1) *
        ∑ l ∈ ({1, 3} : Finset ℕ).filter (fun l => l < k),
          (∑ J : Fin l → Fin k,
            (∏ i, z (J i)) *
              T.entry (l + 1) (Fin.cons x (fun i => I (J i)))
                (Fin.cons w (fun i => u (J i)))) / (l.factorial : ℝ)) 0
    (fun i => Pi.single i 1)

/-- L2352–2355, with the top-order constant argument written as a sum.
This formulation works for the plane and for finite quotients. -/
def HasDriftWardAt {d : ℕ} {X : Type} [DecidableEq X] (T : DriftTensors d X)
    (k : ℕ) : Prop :=
  ∀ (I : Fin k → X) (u : Fin k → Amb d) (w : Amb d),
    let f := fun x => T.entry (k + 1) (Fin.cons x I) (Fin.cons w u)
    HasSum f (-driftWardRemainder T I u w)

/-- The two constant-argument identities at leading order. -/
def HasDriftWard {d : ℕ} {X : Type} [DecidableEq X] (T : DriftTensors d X) : Prop :=
  HasDriftWardAt T 3 ∧ HasDriftWardAt T 5

/-- Pull back each argument by the prediction. It is interpreted only when
the signed sum is absolutely convergent. -/
def driftTensorPrediction {d m : ℕ} {X Y : Type} (P : X → Y → ℝ)
    (T : DriftTensor d X m) : DriftTensor d Y m :=
  fun I w => ∑' J : Fin m → X, (∏ a, P (J a) (I a)) * T J w

end

end SigmaModel
