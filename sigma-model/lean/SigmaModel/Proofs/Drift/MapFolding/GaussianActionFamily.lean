module

public import SigmaModel.Proofs.Drift.MapFolding.SlotPair
import SigmaModel.Proofs.Drift.MapFolding.Pairings

/-!
# Derivatives of the finite action-family Gaussian corrections

L2262–L2271 and L2435. The first moment is linear in the action vertex
coefficients. The centered term is quadratic, with one covariance of two
vertices for each term of the product.
-/

public section

open Finset MeasureTheory
open scoped Matrix

namespace SigmaModel.DriftMapFold

open Bg

theorem gaussian_terms_of_action_family {d : ℕ} {X Y A B : Type}
    [Fintype X] [Fintype Y] [DecidableEq X] [Fintype A] [Fintype B]
    (Q : Matrix Y X ℝ) (T : DriftTensors d X) (C : Matrix X X ℝ)
    (V : A → ActionMonomial d X Y) (W : B → ActionMonomial d X Y)
    (hT : ∀ u v, driftActionTerms Q T u v =
      (∑ a, (V a).eval u v, ∑ b, (W b).eval u v))
    (fallback : X × Fin d) (v : Y → Amb d) :
    let P : X → Y → ℝ := C * Qᵀ
    let S : Matrix (X × Fin d) (X × Fin d) ℝ :=
      fun x y => if x.2 = y.2 then C x.1 y.1 else 0
    let μ := gaussianCoords 0 S
    let U := ActionMonomial.gaussianField P
    driftGaussianTerms Q T C v =
      (∑ a, ∫ z, (V a).eval (U z v) v ∂μ,
        (∑ b, ∫ z, (W b).eval (U z v) v ∂μ) -
          (∑ a, ∑ b, (V a).gaussianPairCovariance (V b) P S v) / 2) := by
  classical
  intro P S μ U
  have hfirst (a : A) : Integrable (fun z => (V a).eval (U z v) v) μ :=
    ActionMonomial.integrable_gaussian_eval P fallback v S
  have hsecond (b : B) : Integrable (fun z => (W b).eval (U z v) v) μ :=
    ActionMonomial.integrable_gaussian_eval P fallback v S
  have hpair (a b : A) := ActionMonomial.integrable_centered_gaussian_pair
    (V a) (V b) P fallback v S
  unfold driftGaussianTerms
  change (∫ z, (driftActionTerms Q T (U z v) v).1 ∂μ,
    (∫ z, (driftActionTerms Q T (U z v) v).2 ∂μ) -
      (∫ z, ((driftActionTerms Q T (U z v) v).1 -
        ∫ x, (driftActionTerms Q T (U x v) v).1 ∂μ) ^ 2 ∂μ) / 2) = _
  simp_rw [hT]
  simp only [integral_finsetSum _ (fun a _ => hfirst a),
    integral_finsetSum _ (fun b _ => hsecond b)]
  have hvar := variance_sum μ (fun _ : A => 1) (fun a z => (V a).eval (U z v) v) hfirst hpair
  simp only [one_mul, integral_finsetSum _ (fun a _ => hfirst a)] at hvar
  rw [hvar]
  rfl

theorem finite_corrections_of_action_family {d m : ℕ} {X Y A B : Type}
    [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype A] [Fintype B]
    (Q : Matrix Y X ℝ) (T : DriftTensors d X)
    (V : A → ActionMonomial d X Y) (W : B → ActionMonomial d X Y)
    (hT : ∀ u v, driftActionTerms Q T u v =
      (∑ a, (V a).eval u v, ∑ b, (W b).eval u v))
    (fallback : X × Fin d) (I : Fin m → Y) (w : Fin m → Amb d)
    (hS : let C := (Matrix.of T.K + Qᵀ * Q)⁻¹
      (Matrix.of (fun x y : X × Fin d => if x.2 = y.2 then C x.1 y.1 else 0)).PosSemidef) :
    let C := (Matrix.of T.K + Qᵀ * Q)⁻¹
    let P : X → Y → ℝ := C * Qᵀ
    let S : Matrix (X × Fin d) (X × Fin d) ℝ :=
      fun x y => if x.2 = y.2 then C x.1 y.1 else 0
    let μ := gaussianCoords 0 S
    let U := ActionMonomial.gaussianField P
    let D := driftFiniteCorrections Q T m
    (D.1 I w, D.2 I w) =
      (∑ a, driftDerivative (fun v => ∫ z, (V a).eval (U z v) v ∂μ) I w,
        (∑ b, driftDerivative (fun v => ∫ z, (W b).eval (U z v) v ∂μ) I w) -
          (∑ a, ∑ b, driftDerivative ((V a).gaussianPairCovariance (V b) P S) I w) / 2) := by
  classical
  intro C P S μ U D
  have hs : S.PosSemidef := hS
  let p (a : A) (v : Y → Amb d) := ∫ z, (V a).eval (U z v) v ∂μ
  let q (b : B) (v : Y → Amb d) := ∫ z, (W b).eval (U z v) v ∂μ
  let r (a b : A) := (V a).gaussianPairCovariance (V b) P S
  have hp (a : A) : ContDiffAt ℝ m (p a) 0 :=
    (ActionMonomial.gaussian_mean_slot_smooth (V a) P fallback S hs m).contDiffAt
  have hq (b : B) : ContDiffAt ℝ m (q b) 0 :=
    (ActionMonomial.gaussian_mean_slot_smooth (W b) P fallback S hs m).contDiffAt
  have hr (a b : A) : ContDiffAt ℝ m (r a b) 0 :=
    (ActionMonomial.gaussianPairCovariance_smooth (V a) (V b) P S hs fallback m).contDiffAt
  have h₁ : (fun v => (driftGaussianTerms Q T C v).1) = fun v => ∑ a, p a v :=
    funext fun v => congrArg Prod.fst (gaussian_terms_of_action_family Q T C V W hT fallback v)
  have h₂ : (fun v => (driftGaussianTerms Q T C v).2) =
      (fun v => ∑ b, q b v) - (fun v => (2 : ℝ)⁻¹ • ∑ a, ∑ b, r a b v) := by
    funext v
    have hv := congrArg Prod.snd (gaussian_terms_of_action_family Q T C V W hT fallback v)
    simp only [Pi.sub_apply, smul_eq_mul, div_eq_inv_mul] at hv ⊢
    exact hv
  have hsum : ContDiffAt ℝ m (fun v => ∑ a, ∑ b, r a b v) 0 :=
    ContDiffAt.sum fun a _ => ContDiffAt.sum fun b _ => hr a b
  apply Prod.ext
  · change driftDerivative (fun v => (driftGaussianTerms Q T C v).1) I w = _
    rw [h₁]
    unfold driftDerivative
    rw [iteratedFDeriv_fun_sum_apply (fun a _ => hp a), _root_.sum_apply]
  · change driftDerivative (fun v => (driftGaussianTerms Q T C v).2) I w = _
    rw [h₂]
    unfold driftDerivative
    rw [iteratedFDeriv_sub_apply (ContDiffAt.sum fun b _ => hq b) (hsum.const_smul _),
      iteratedFDeriv_const_smul_apply' hsum,
      iteratedFDeriv_fun_sum_apply (fun b _ => hq b),
      iteratedFDeriv_fun_sum_apply (fun a _ => ContDiffAt.sum fun b _ => hr a b)]
    simp only [sub_apply, smul_apply, smul_eq_mul, _root_.sum_apply]
    rw [div_eq_inv_mul]
    congr 1
    apply congrArg (fun z : ℝ => 2⁻¹ * z)
    refine Finset.sum_congr rfl fun a _ => ?_
    change iteratedFDeriv ℝ m (fun v => ∑ b, r a b v) 0
      (fun i => Pi.single (I i) (w i)) = _
    rw [iteratedFDeriv_fun_sum_apply (fun b _ => hr a b), _root_.sum_apply]

end SigmaModel.DriftMapFold
