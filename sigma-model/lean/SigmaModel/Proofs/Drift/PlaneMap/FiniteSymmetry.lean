module

public import SigmaModel.Proofs.Drift.PlaneMap.GaussianSymmetry
public import SigmaModel.Proofs.Drift.PlaneMap.Symmetry
import SigmaModel.Proofs.Drift.PlaneMap.DerivativeSymmetry

/-! Finite Gaussian corrections for `DriftPlaneMap` respect the symmetries of L2257–2263. -/

public section

open MeasureTheory
open scoped Matrix

namespace SigmaModel.DriftPlaneMap

theorem gaussian_terms_relabel_rotate {d : ℕ} {X Y : Type} [Fintype X] [DecidableEq X]
    [Fintype Y] (Q : Matrix Y X ℝ) (T : DriftTensors d X) (C : Matrix X X ℝ)
    (eX : Equiv.Perm X) (eY : Equiv.Perm Y) (R : Amb d ≃ₗᵢ[ℝ] Amb d)
    (hQ : ∀ y x, Q (eY y) (eX x) = Q y x)
    (hC : ∀ x y, C (eX x) (eX y) = C x y)
    (hF : ∀ I w, T.F I (fun a => R (w a)) = T.F (fun a => eX (I a)) w)
    (hG : ∀ I w, T.G I (fun a => R (w a)) = T.G (fun a => eX (I a)) w)
    (v : Y → Amb d) :
    driftGaussianTerms Q T C (fun y => R (v (eY y))) = driftGaussianTerms Q T C v := by
  let P := C * Qᵀ
  let S : Matrix (X × Fin d) (X × Fin d) ℝ :=
    fun x y => if x.2 = y.2 then C x.1 y.1 else 0
  let μ := Bg.gaussianCoords 0 S
  let V (y : Y) := R (v (eY y))
  let τ (z : X × Fin d → ℝ) (p : X × Fin d) :=
    R (WithLp.toLp 2 fun i => z (eX p.1, i)) p.2
  let u (v : Y → Amb d) (z : X × Fin d → ℝ) (x : X) :=
    (∑ y, P x y • v y) + (WithLp.toLp 2 fun i => z (x, i))
  let A (v : Y → Amb d) (z : X × Fin d → ℝ) := driftActionTerms Q T (u v z) v
  have hpred (x y) : P (eX x) (eY y) = P x y := by
    simp only [P, Matrix.mul_apply, Matrix.transpose_apply]
    symm
    exact Fintype.sum_equiv eX _ _ fun i => by rw [hC, hQ]
  have hmean (x : X) : (∑ y, P x y • V y) =
      R (∑ y, P (eX x) y • v y) := by
    rw [map_sum]
    exact Fintype.sum_equiv eY _ _ fun y => by rw [map_smul, hpred]
  have hact (z : X × Fin d → ℝ) : A V (τ z) = A v z := by
    have hu : u V (τ z) = fun x => R (u v z (eX x)) := by
      funext x
      simp only [u, map_add, hmean]
      rfl
    dsimp only [A]
    rw [hu]
    exact action_terms_relabel_rotate Q T eX eY R hQ hF hG (u v z) v
  have hchange (f : ℝ × ℝ → ℝ) :
      (∫ z, f (A V z) ∂μ) = ∫ z, f (A v z) ∂μ := by
    have hμ : (∫ z, f (A V (τ z)) ∂μ) = ∫ z, f (A V z) ∂μ :=
      gaussian_integral_site_rotation C eX R hC (fun z => f (A V z))
    rw [← hμ]
    exact integral_congr_ae (Filter.Eventually.of_forall fun z => congrArg f (hact z))
  let a := ∫ z, (A v z).1 ∂μ
  change ((∫ z, (A V z).1 ∂μ),
      (∫ z, (A V z).2 ∂μ) - (∫ z, ((A V z).1 - (∫ z, (A V z).1 ∂μ)) ^ 2 ∂μ) / 2) =
    (a, (∫ z, (A v z).2 ∂μ) - (∫ z, ((A v z).1 - a) ^ 2 ∂μ) / 2)
  rw [hchange Prod.fst, hchange Prod.snd]
  change (a, (∫ z, (A v z).2 ∂μ) - (∫ z, ((A V z).1 - a) ^ 2 ∂μ) / 2) = _
  rw [hchange (fun p => (p.1 - a) ^ 2)]

private theorem inverse_precision_relabel {X Y : Type} [Fintype X] [DecidableEq X]
    [Fintype Y] (Q : Matrix Y X ℝ) (K : Matrix X X ℝ)
    (eX : Equiv.Perm X) (eY : Equiv.Perm Y)
    (hQ : ∀ y x, Q (eY y) (eX x) = Q y x) (hK : ∀ x y, K (eX x) (eX y) = K x y) :
    let H := K + Qᵀ * Q
    ∀ x y, H⁻¹ (eX x) (eX y) = H⁻¹ x y := by
  let H := K + Qᵀ * Q
  have he : H.submatrix eX eX = H := by
    apply Matrix.ext
    intro x y
    simp only [H, Matrix.submatrix_apply, Matrix.add_apply, Matrix.mul_apply,
      Matrix.transpose_apply, hK]
    congr 1
    symm
    exact Fintype.sum_equiv eY _ _ fun i => by rw [hQ, hQ]
  have hi := Matrix.inv_submatrix_equiv H eX eX
  rw [he] at hi
  exact fun x y => congrFun (congrFun hi.symm x) y

theorem finite_corrections_relabel_rotate {d m : ℕ} {X Y : Type} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] (Q : Matrix Y X ℝ) (T : DriftTensors d X)
    (eX : Equiv.Perm X) (eY : Equiv.Perm Y) (R : Amb d ≃ₗᵢ[ℝ] Amb d)
    (hQ : ∀ y x, Q (eY y) (eX x) = Q y x)
    (hK : ∀ x y, T.K (eX x) (eX y) = T.K x y)
    (hF : ∀ I w, T.F I (fun a => R (w a)) = T.F (fun a => eX (I a)) w)
    (hG : ∀ I w, T.G I (fun a => R (w a)) = T.G (fun a => eX (I a)) w)
    (p : Fin 2) (I : Fin m → Y) (w : Fin m → Amb d) :
    let D := driftFiniteCorrections Q T m
    let f := if p = 0 then D.1 else D.2
    f (fun a => eY.symm (I a)) (fun a => R (w a)) = f I w := by
  let C := (Matrix.of T.K + Qᵀ * Q)⁻¹
  have hC : ∀ x y, C (eX x) (eX y) = C x y :=
    inverse_precision_relabel Q (Matrix.of T.K) eX eY hQ hK
  have h (v : Y → Amb d) : driftGaussianTerms Q T C (fun y => R (v (eY y))) =
      driftGaussianTerms Q T C v := gaussian_terms_relabel_rotate Q T C eX eY R hQ hC hF hG v
  dsimp only [driftFiniteCorrections]
  split_ifs
  · exact derivative_relabel_rotate _ eY R (fun v => congrArg Prod.fst (h v)) I w
  · exact derivative_relabel_rotate _ eY R (fun v => congrArg Prod.snd (h v)) I w

end SigmaModel.DriftPlaneMap
