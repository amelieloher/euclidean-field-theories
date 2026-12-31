module

public import SigmaModel.Proofs.Obs.EdgeMap.InputAlgebra
public import SigmaModel.Proofs.Obs.EdgeMap.Data
public import SigmaModel.Proofs.Step.Array.Polynomial

/-! Block translations of prediction, residual, and stream function (L984, L6740). -/

public section

open scoped Matrix

namespace SigmaModel.ObsEdgeMap

/-- Products inherit a common reindexing covariance. -/
theorem kerMul_covariant {X Y Z : Type} (K : X → Y → ℝ) (J : Y → Z → ℝ)
    (ex : X → X) (ey : Y ≃ Y) (ez : Z → Z)
    (hK : ∀ x y, K (ex x) (ey y) = K x y)
    (hJ : ∀ y z, J (ey y) (ez z) = J y z) (x : X) (z : Z) :
    kerMul K J (ex x) (ez z) = kerMul K J x z := by
  unfold kerMul
  rw [← ey.tsum_eq]
  simp only [hK,hJ]

/-- Simultaneously translating sites and edge bases preserves gradients. -/
theorem grad_translate (t : Lattice) (e : EdgeOf Lattice) (x : Lattice) :
    gradKer unitStep (e.1+t,e.2) (x+t) = gradKer unitStep e x := by
  classical
  have he : e.1 + t + unitStep e.2 = e.1 + unitStep e.2 + t := by abel
  simp only [gradKer, he, add_left_inj]
  split_ifs <;> rfl

/-- Translation of the base point of an edge. -/
@[expose] def edgeShift (t : Lattice) : EdgeOf Lattice ≃ EdgeOf Lattice :=
  (Equiv.addRight t).prodCongr (Equiv.refl (Fin 2))

@[simp] theorem edgeShift_apply (t : Lattice) (e : EdgeOf Lattice) :
    edgeShift t e = (e.1+t,e.2) := rfl

theorem edgeKer_translate (β : EdgeCoef) (t : Lattice) (e f : EdgeOf Lattice) :
    edgeKer β (edgeShift t e) (edgeShift t f) = edgeKer β e f := by
  simp only [edgeShift_apply, edgeKer, add_sub_add_right_eq_sub]

variable {A : ℕ → ℝ} {F : FormClass} {c B : ℝ}

theorem Input.pred_translate (H : Input A F c B) (x Y Z : Lattice) :
    H.g.pred H.C (x + H.g.mat *ᵥ Z) (Y+Z) = H.g.pred H.C x Y :=
  DriftSchur.prediction_translate H.grid.lawful (ObsFold.precision_abs H.grid H.form) H.cov Z x Y

theorem Input.fine_translate (H : Input A F c B) (e : EdgeOf Lattice) (Y Z : Lattice) :
    H.fine (edgeShift (H.g.mat *ᵥ Z) e) (Y+Z) = H.fine e Y := by
  let t := H.g.mat *ᵥ Z
  have hD (f : EdgeOf Lattice) (x : Lattice) :
      gradKer unitStep (edgeShift t f) (Equiv.addRight t x) = gradKer unitStep f x :=
    grad_translate t f x
  have hP (x Y : Lattice) :
      H.g.pred H.C (Equiv.addRight t x) (Equiv.addRight Z Y) = H.g.pred H.C x Y :=
    H.pred_translate x Y Z
  have hDP := kerMul_covariant (gradKer unitStep) (H.g.pred H.C)
    (edgeShift t) (Equiv.addRight t) (Equiv.addRight Z) hD hP
  exact kerMul_covariant (edgeKer H.β) (kerMul (gradKer unitStep) (H.g.pred H.C))
    (edgeShift t) (edgeShift t) (Equiv.addRight Z) (edgeKer_translate H.β t) hDP e Y

theorem Input.coarse_translate (H : Input A F c B) (e : EdgeOf Lattice) (Y Z : Lattice) :
    H.coarse (edgeShift Z e) (Y+Z) = H.coarse e Y :=
  kerMul_covariant (edgeKer H.β') (gradKer unitStep) (edgeShift Z) (edgeShift Z)
    (Equiv.addRight Z) (edgeKer_translate H.β' Z) (fun f y => grad_translate Z f y) e Y

theorem Input.residual_translate (H : Input A F c B) (e : EdgeOf Lattice) (Y Z : Lattice) :
    H.residual (edgeShift (H.g.mat *ᵥ Z) e) (Y+Z) = H.residual e Y := by
  have h := kerMul_covariant (preMap H.g) H.coarse
    (edgeShift (H.g.mat *ᵥ Z)) (edgeShift Z) (Equiv.addRight Z)
    (fun e f => preMap_translate H.g e f Z) (fun f y => H.coarse_translate f y Z) e Y
  unfold Input.residual
  rw [H.fine_translate, show Y+Z = Equiv.addRight Z Y from rfl, h]

theorem Input.stream_translate (H : Input A F c B) (x Y Z : Lattice) :
    H.Γ (x+H.g.mat *ᵥ Z) (Y+Z) = H.Γ x Y := by
  unfold Input.Γ stream
  apply tsum_congr
  intro n
  rw [show x + H.g.mat *ᵥ Z + Pi.single 0 ((n : ℤ)+1) =
    x + Pi.single 0 ((n : ℤ)+1) + H.g.mat *ᵥ Z by abel]
  let z : Lattice := x + Pi.single 0 ((n : ℤ)+1)
  change H.residual (z + H.g.mat *ᵥ Z,1) (Y+Z) = H.residual (z,1) Y
  have h := H.residual_translate (z,1) Y Z
  rw [edgeShift_apply] at h
  exact h

end SigmaModel.ObsEdgeMap
