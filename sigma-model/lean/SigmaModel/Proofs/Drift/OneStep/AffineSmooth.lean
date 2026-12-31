module

public import SigmaModel.Proofs.Drift.OneStep.AffineAction
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Joint finite correction derivatives

L2341–L2348. Wick polynomials give smoothness in finitely many affine
coordinates, as required by the polarization of the line bounds.

The polynomial jet argument is adapted from sigma-model,
`SigmaModel/Proofs/Drift/MapRegularity/GaussianCorrection.lean`.

-/

public section

open Filter Finset MvPolynomial
open scoped Matrix Matrix.Norms.Operator Topology

namespace SigmaModel.DriftMapOneStepBounds

noncomputable section



private theorem polynomial_joint_jet_smooth {ι κ E V : Type*} [Fintype ι] [Fintype κ]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {n : WithTop ℕ∞} {m : ℕ}
    (p : MvPolynomial (ι ⊕ κ) ℝ) (g : V → ι → ℝ) (f : E → κ → ℝ)
    (u : V) (v : E) (w : Fin m → E)
    (hg : ∀ i, ContDiffAt ℝ n (fun t => g t i) u)
    (hf : ∀ i, ContDiffAt ℝ m (fun v' => f v' i) v) :
    ContDiffAt ℝ n
      (fun t => iteratedFDeriv ℝ m (fun v' => p.eval (Sum.elim (g t) (f v'))) v w) u := by
  classical
  let A (e : (ι ⊕ κ) →₀ ℕ) (t : V) := p.coeff e * ∏ i : ι, g t i ^ e (.inl i)
  let B (e : (ι ⊕ κ) →₀ ℕ) (v' : E) := ∏ i : κ, f v' i ^ e (.inr i)
  have hA (e : (ι ⊕ κ) →₀ ℕ) : ContDiffAt ℝ n (A e) u := by
    apply contDiffAt_const.mul
    exact contDiffAt_prod fun i _ => (hg i).pow _
  have hB (e : (ι ⊕ κ) →₀ ℕ) : ContDiffAt ℝ m (B e) v :=
    contDiffAt_prod fun i _ => (hf i).pow _
  have he (t : V) (v' : E) : p.eval (Sum.elim (g t) (f v')) =
      ∑ e ∈ p.support, A e t * B e v' := by
    conv_lhs => rw [p.as_sum]
    simp only [eval_sum, eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, A, B, mul_assoc]
  have hjet (t : V) :
      iteratedFDeriv ℝ m (fun v' => p.eval (Sum.elim (g t) (f v'))) v w =
        ∑ e ∈ p.support, A e t * iteratedFDeriv ℝ m (B e) v w := by
    rw [funext (he t), iteratedFDeriv_fun_sum_apply
      (fun e _ => (contDiffAt_const (c := A e t)).mul (hB e)), _root_.sum_apply]
    apply sum_congr rfl
    intro e he
    rw [show (fun v' => A e t * B e v') = (fun v' => A e t • B e v') from rfl,
      iteratedFDeriv_const_smul_apply' (a := A e t) (hB e)]
    rfl
  rw [funext hjet]
  apply ContDiffAt.sum
  intro e _
  exact (hA e).mul contDiffAt_const

private theorem affineNoiseCov_nonneg {d : ℕ} {X : Type} [Fintype X]
    {C : Matrix X X ℝ} (hC : C.PosSemidef) : (affineNoiseCov (d := d) C).PosSemidef := by
  have he : affineNoiseCov (d := d) C = Matrix.kronecker C (1 : Matrix (Fin d) (Fin d) ℝ) := by
    ext x y
    by_cases h : x.2 = y.2 <;> simp [affineNoiseCov, Matrix.one_apply, h]
  rw [he]
  exact hC.kronecker Matrix.PosSemidef.one

/-- Smoothness of the scalar precision and its inverse in arbitrary smooth
affine coordinates. -/
theorem affine_inverse_smooth {d : ℕ} {J X Y E : Type} [Fintype J] [Fintype X]
    [Fintype Y] [DecidableEq X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Q : Matrix Y X ℝ) (T : J → DriftTensors d X) (a : E → J → ℝ) (u : E)
    {n : WithTop ℕ∞} (ha : ∀ j, ContDiffAt ℝ n (fun v => a v j) u)
    (hUnit : IsUnit (Matrix.of (tensorAffine T (a u)).K + Qᵀ * Q)) :
    ContDiffAt ℝ n (fun v => (Matrix.of (tensorAffine T (a v)).K + Qᵀ * Q)⁻¹) u := by
  let H (v : E) : Matrix X X ℝ := (∑ j, a v j • Matrix.of (T j).K) + Qᵀ * Q
  have hH (v : E) : H v = Matrix.of (tensorAffine T (a v)).K + Qᵀ * Q := by
    ext x y
    simp [H, tensorAffine, Matrix.sum_apply]
  have hS : ContDiffAt ℝ n H u :=
    (ContDiffAt.sum fun j _ => (ha j).smul contDiffAt_const).add contDiffAt_const
  have hu : IsUnit (H u) := hH u ▸ hUnit
  obtain ⟨U, hU⟩ := hu
  have hInv : ContDiffAt ℝ n (Ring.inverse : Matrix X X ℝ → Matrix X X ℝ) (H u) :=
    hU ▸ contDiffAt_ringInverse ℝ U
  have he : (fun v => (Matrix.of (tensorAffine T (a v)).K + Qᵀ * Q)⁻¹) =
      Ring.inverse ∘ H := by
    funext v
    rw [Function.comp_apply, Matrix.nonsing_inv_eq_ringInverse, hH]
  rw [he]
  exact hInv.comp u hS

/-- The first and second finite corrections are jointly smooth wherever
the input family has positive covariance. -/
theorem affine_corrections_smooth {d m : ℕ} {J B X Y E : Type}
    [Fintype J] [Fintype B] [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (weight : B → ℝ) (hw : ∑ k, weight k = 1) (site : Y → B → X)
    (T : J → DriftTensors d X) (a : E → J → ℝ) (u : E) {n : WithTop ℕ∞}
    (ha : ∀ j, ContDiffAt ℝ n (fun v => a v j) u)
    (hF : ∀ j I, ∃ A : (Amb d) [×4]→L[ℝ] ℝ, ∀ w, (T j).F I w = A w)
    (hG : ∀ j I, ∃ A : (Amb d) [×6]→L[ℝ] ℝ, ∀ w, (T j).G I w = A w)
    (p : Fin 2) (I : Fin m → Y) (w : Fin m → Amb d)
    (Q : Matrix Y X ℝ)
    (hUnit : IsUnit (Matrix.of (tensorAffine T (a u)).K + Qᵀ * Q))
    (hCov : ∀ᶠ t in 𝓝 u, (∑ j, a t j = 1) ∧
      ((Matrix.of (tensorAffine T (a t)).K + Qᵀ * Q)⁻¹ : Matrix X X ℝ).PosSemidef)
    (hQ : Q = (fun y x => ∑ k, if site y k = x then weight k else 0)) :
    ContDiffAt ℝ n (fun t =>
      let D := driftFiniteCorrections Q (tensorAffine T (a t)) m
      if p = 0 then D.1 I w else D.2 I w) u := by
  classical
  obtain ⟨p₁, q₁, hpol⟩ := gaussian_terms_affine_polynomial weight hw site T hF hG
  have hpol' (t : J → ℝ) (ht : ∑ j, t j = 1) (v : Y → Amb d)
      (C : Matrix X X ℝ) (hS : (affineNoiseCov (d := d) C).PosSemidef) :
      let b := Sum.elim (Sum.elim (parameters t (C * Qᵀ)) (fun yi : Y × Fin d => v yi.1 yi.2))
        (fun ij => affineNoiseCov (d := d) C ij.1 ij.2)
      driftGaussianTerms Q (tensorAffine T t) C v = (p₁.eval b, q₁.eval b) :=
    hQ.symm ▸ hpol t ht v C hS
  let C (t : E) := (Matrix.of (tensorAffine T (a t)).K + Qᵀ * Q)⁻¹
  let P (t : E) : Matrix X Y ℝ := C t * Qᵀ
  let b (t : E) : Params J X Y ⊕ (Noise d X × Noise d X) → ℝ :=
    Sum.elim (parameters (a t) (P t)) (fun ij => affineNoiseCov (C t) ij.1 ij.2)
  let f (v : Y → Amb d) (i : Y × Fin d) := v i.1 i.2
  let reindex : (Params J X Y ⊕ (Y × Fin d)) ⊕ (Noise d X × Noise d X) →
      (Params J X Y ⊕ (Noise d X × Noise d X)) ⊕ (Y × Fin d)
    | .inl (.inl i) => .inl (.inl i)
    | .inl (.inr i) => .inr i
    | .inr i => .inl (.inr i)
  let r := if p = 0 then p₁ else q₁
  have hC : ContDiffAt ℝ n C u := affine_inverse_smooth Q T a u ha hUnit
  have hentry (x y : X) : ContDiffAt ℝ n (fun t => C t x y) u :=
    (Matrix.entryLinearMap ℝ ℝ x y).toContinuousLinearMap.contDiff.contDiffAt.comp u hC
  have hPred (xy : X × Y) : ContDiffAt ℝ n (fun t => P t xy.1 xy.2) u := by
    change ContDiffAt ℝ n (fun t => ∑ x, C t xy.1 x * Q xy.2 x) u
    exact ContDiffAt.sum fun x _ => (hentry xy.1 x).mul contDiffAt_const
  have hb (i : Params J X Y ⊕ (Noise d X × Noise d X)) : ContDiffAt ℝ n (fun t => b t i) u := by
    rcases i with (i | i) | ⟨i, j⟩
    · exact ha i
    · exact hPred i
    · by_cases he : i.2 = j.2
      · simpa only [b, Sum.elim_inr, affineNoiseCov, he, ite_true] using hentry i.1 j.1
      · simp only [b, Sum.elim_inr, affineNoiseCov, he, ite_false]
        exact contDiffAt_const
  have hf (i : Y × Fin d) : ContDiffAt ℝ m (fun v => f v i) 0 := by
    let e : (Y → Amb d) →L[ℝ] ℝ :=
      (EuclideanSpace.proj i.2).comp (ContinuousLinearMap.proj i.1)
    exact e.contDiff.contDiffAt
  have h := polynomial_joint_jet_smooth (rename reindex r) b f u 0
    (fun i => Pi.single (I i) (w i)) hb hf
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [hCov] with t ht
  have hEval (v : Y → Amb d) :
      (rename reindex r).eval (Sum.elim (b t) (f v)) =
        (if p = 0 then (driftGaussianTerms Q (tensorAffine T (a t)) (C t) v).1
          else (driftGaussianTerms Q (tensorAffine T (a t)) (C t) v).2) := by
    have he : Sum.elim (b t) (f v) ∘ reindex =
        (Sum.elim (Sum.elim (parameters (a t) (P t)) (f v))
          (fun ij => affineNoiseCov (C t) ij.1 ij.2)) := by
      funext i
      rcases i with (i | i) | i <;> rfl
    rw [eval_rename, he, hpol' (a t) ht.1 v (C t) (affineNoiseCov_nonneg ht.2)]
    by_cases hp : p = 0 <;> simp only [r, hp, ite_true, ite_false] <;> rfl
  have he := congrArg (fun F => driftDerivative F I w) (funext hEval)
  by_cases hp : p = 0 <;>
    simpa only [driftFiniteCorrections, driftDerivative, C, hp, ite_true, ite_false] using he.symm

end

end SigmaModel.DriftMapOneStepBounds
