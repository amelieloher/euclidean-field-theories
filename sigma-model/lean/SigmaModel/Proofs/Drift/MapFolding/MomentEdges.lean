module

public import SigmaModel.Proofs.Drift.MapFolding.NormalizeDiagram
public import SigmaModel.Proofs.Drift.MapFolding.VertexProjection
public import SigmaModel.Proofs.Drift.MapFolding.SlotGaussian

/-!
# Edge values in projected vertex derivatives

L2435. The fine component of a slot chooses one matrix entry;
the outer component chooses one projected coordinate.
-/

public section

open scoped Matrix

namespace SigmaModel.DriftMapFold

@[expose] def slotCoordinate {d : ℕ} : DriftVertexSlot d → Fin d := Sum.elim Prod.snd Prod.snd

@[expose] def slotEndpoint {d : ℕ} (second : Bool) (u : DriftVertexSlot d) : DiagramEndpoint :=
  ⟨driftVertexOffset u, second⟩

@[expose] noncomputable def slotExternal {d : ℕ} (second : Bool) (u : DriftVertexSlot d)
    (w : Amb d) : DiagramExternalEndpoint :=
  ⟨slotEndpoint second u, u.isLeft, w (slotCoordinate u)⟩

theorem projected_mean_edge {d n : ℕ} {X Y : Type} [Fintype Y] [DecidableEq Y]
    [AddCommGroup X] [AddCommGroup Y] (g : StepGrid) (P : Periods X) (Q : Periods Y)
    (K : X → Y → ℝ) (a t : Y) (second : Bool)
    (J : Fin n → DriftVertexSlot d) (i : Fin n) (y : Y) (w : Amb d) :
    let A : ActionMonomial d X Y :=
      ⟨n, projectedSlot g P Q (diagramVertexPosition second a t) ∘ J, 1⟩
    A.meanSlot K i (Pi.single y w) =
      finiteExternalEdge g P Q K a t y (slotExternal second (J i) w) := by
  intro A
  rw [ActionMonomial.meanSlot_single]
  cases h : J i <;>
    simp [A, projectedSlot, Function.comp_apply, finiteExternalEdge, slotExternal, slotEndpoint,
      slotCoordinate, driftVertexOffset, h, eq_comm]
  split_ifs <;> simp_all

theorem projected_noise_edge {d n : ℕ} {X Y : Type} [Fintype Y]
    [AddCommGroup X] [AddCommGroup Y] (g : StepGrid) (P : Periods X) (Q : Periods Y)
    (C : X → X → ℝ) (a t : Y) (second : Bool)
    (J : Fin n → DriftVertexSlot d) (i j : Fin n) (h₁ : (J i).isLeft)
    (h₂ : (J j).isLeft) (fallback : X × Fin d) :
    let A : ActionMonomial d X Y :=
      ⟨n, projectedSlot g P Q (diagramVertexPosition second a t) ∘ J, 1⟩
    let S : Matrix (X × Fin d) (X × Fin d) ℝ :=
      fun x y => if x.2 = y.2 then C x.1 y.1 else 0
    S (A.noiseCoord fallback i) (A.noiseCoord fallback j) =
      (if slotCoordinate (J i) = slotCoordinate (J j) then 1 else 0) *
        finiteCovarianceEdge g P Q C a t (slotEndpoint second (J i))
          (slotEndpoint second (J j)) := by
  intro A S
  cases hi : J i <;> cases hj : J j <;>
    simp_all [A, S, projectedSlot, Function.comp_apply, ActionMonomial.noiseCoord,
      finiteCovarianceEdge, slotEndpoint, slotCoordinate, driftVertexOffset]
  by_cases he : slotCoordinate (J i) = slotCoordinate (J j) <;>
    simp_all [slotCoordinate]

end SigmaModel.DriftMapFold

