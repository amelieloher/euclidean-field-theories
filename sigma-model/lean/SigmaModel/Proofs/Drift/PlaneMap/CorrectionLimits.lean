module

public import SigmaModel.Statements.Drift.MapRegularity
public import SigmaModel.Proofs.Drift.PlaneMap.TensorLimit
import SigmaModel.Proofs.Drift.PlaneMap.FiniteSymmetry
import SigmaModel.Proofs.Drift.PlaneMap.FoldTensor
import SigmaModel.Proofs.Drift.PlaneMap.Grid
import SigmaModel.Proofs.Obs.Fold.SquareAverage

/-! The Wick correction limits in `DriftPlaneMap` preserve the tensor structure (L2302). -/

public section

open Filter
open scoped Matrix Topology

namespace SigmaModel.DriftPlaneMap

theorem correction_limit_multilinear {d m : ℕ} {φ : ℝ → ℝ} {L : ℕ} [NeZero L]
    {T : DriftTensors d Lattice} {D : Fin 2 → DriftTensor d Lattice m}
    (hD : IsDriftPlaneCorrections φ L T m D) (p : Fin 2) (I : Fin m → Lattice) :
    ∃ A : ContinuousMultilinearMap ℝ (fun _ : Fin m => Amb d) ℝ,
      ∀ w, D p I w = A w := by
  classical
  have h (s : ℕ) :
      let P := Periods.square (L * (s + 3)) (L * (s + 3))
      let P' := Periods.square (s + 3) (s + 3)
      let Q := driftAverageMatrix (ordinaryGrid φ L) P P'
      let D' := driftFiniteCorrections Q (T.fold P) m
      ∃ A : ContinuousMultilinearMap ℝ (fun _ : Fin m => Amb d) ℝ, ∀ w,
        (if p = 0 then D'.1 else D'.2) (fun a => P'.proj (I a)) w = A w := by
    dsimp only [driftFiniteCorrections]
    split_ifs <;> exact derivative_multilinear _ _
  choose A hA using h
  refine multilinear_limit A (D p I) fun w => ?_
  exact (hD p I w).congr fun s => hA s w

private theorem convolution_fold_translate {X : Type} [AddCommGroup X] (P : Periods X)
    (κ : Lattice → ℝ) (a x y : X) :
    foldKernel P.lift P.proj (convKer κ) (a + x) (a + y) =
      foldKernel P.lift P.proj (convKer κ) x y := by
  let b := P.lift (a + x) - P.lift x
  have hb : P.proj b = a := by simp [b, P.proj_lift]
  let e : {z : Lattice // P.proj z = y} ≃ {z : Lattice // P.proj z = a + y} :=
    { toFun := fun z => ⟨b + z.val, by rw [map_add, hb, z.property]⟩
      invFun := fun z => ⟨z.val - b, by simp [map_sub, z.property, hb, add_comm a]⟩
      left_inv := fun z => Subtype.ext (add_sub_cancel_left _ _)
      right_inv := fun z => Subtype.ext (add_sub_cancel _ _) }
  unfold foldKernel
  rw [← e.tsum_eq]
  refine tsum_congr fun z => congrArg κ ?_
  change b + z.val - P.lift (a + x) = z.val - P.lift x
  dsimp only [b]
  abel

theorem correction_limit_isotropic {d m : ℕ} {φ : ℝ → ℝ} {L : ℕ} [NeZero L]
    {T : DriftTensors d Lattice} {D : Fin 2 → DriftTensor d Lattice m}
    (hD : IsDriftPlaneCorrections φ L T m D)
    (hF : IsDriftIsotropic T.F) (hG : IsDriftIsotropic T.G) (p : Fin 2) :
    IsDriftIsotropic (D p) := by
  intro R I w
  refine tendsto_nhds_unique (hD p I fun a => R (w a)) ((hD p I w).congr fun s => ?_)
  let P := Periods.square (L * (s + 3)) (L * (s + 3))
  let P' := Periods.square (s + 3) (s + 3)
  exact (finite_corrections_relabel_rotate (driftAverageMatrix (ordinaryGrid φ L) P P')
    (T.fold P) (Equiv.refl _) (Equiv.refl _) R (fun _ _ => rfl) (fun _ _ => rfl)
    (fold_tensor_isotropic P hF R) (fold_tensor_isotropic P hG R)
    p (fun a => P'.proj (I a)) w).symm

theorem correction_limit_translate {d m : ℕ} {φ : ℝ → ℝ} {L : ℕ} [NeZero L]
    {T : DriftTensors d Lattice} {D : Fin 2 → DriftTensor d Lattice m}
    {κ : Lattice → ℝ} (hK : T.K = convKer κ)
    (hF : ∀ z I w, T.F (fun a => z + I a) w = T.F I w)
    (hG : ∀ z I w, T.G (fun a => z + I a) w = T.G I w)
    (hD : IsDriftPlaneCorrections φ L T m D) (p : Fin 2)
    (z : Lattice) (I : Fin m → Lattice) (w : Fin m → Amb d) :
    D p (fun a => z + I a) w = D p I w := by
  refine tendsto_nhds_unique (hD p (fun a => z + I a) w)
    ((hD p I w).congr fun s => ?_)
  let P := Periods.square (L * (s + 3)) (L * (s + 3))
  let P' := Periods.square (s + 3) (s + 3)
  let g := ordinaryGrid φ L
  let Q := driftAverageMatrix g P P'
  let a := P.proj (g.mat *ᵥ z)
  let b := P'.proj z
  let eX : Equiv.Perm (Site (L * (s + 3)) (L * (s + 3))) := Equiv.addLeft a
  let eY : Equiv.Perm (Site (s + 3) (s + 3)) := Equiv.addLeft b
  have hQ (Y x) : Q (eY Y) (eX x) = Q Y x := by
    change Q (b + Y) (a + x) = _
    rw [add_comm b, add_comm a]
    exact average_matrix_translate P P' (ObsFold.square_coarse φ L (s + 3)) z Y x
  have hK' (x y) : (T.fold P).K (eX x) (eX y) = (T.fold P).K x y := by
    change foldKernel P.lift P.proj T.K (a + x) (a + y) = foldKernel P.lift P.proj T.K x y
    rw [hK]
    exact convolution_fold_translate P κ a x y
  have h := finite_corrections_relabel_rotate Q (T.fold P) eX eY
    (LinearIsometryEquiv.refl ℝ (Amb d)) hQ hK'
    (fun J v => (fold_tensor_translate P hF a J v).symm)
    (fun J v => (fold_tensor_translate P hG a J v).symm)
    p (fun i => P'.proj (z + I i)) w
  have hJ (i : Fin m) : eY.symm (P'.proj (z + I i)) = P'.proj (I i) := by
    rw [map_add]
    exact eY.symm_apply_apply (P'.proj (I i))
  have hw : (fun a => LinearIsometryEquiv.refl ℝ (Amb d) (w a)) = w := rfl
  simp only [hJ, hw] at h
  exact h

end SigmaModel.DriftPlaneMap
