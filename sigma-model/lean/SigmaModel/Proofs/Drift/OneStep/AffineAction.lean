module

public import SigmaModel.Proofs.Drift.MapRegularity.ActionPolynomial
public import SigmaModel.Proofs.Drift.MapRegularity.GaussianCorrection
public import Mathlib.Analysis.Matrix.Order

/-!
# Smooth finite Gaussian terms in several tensor directions

L2341–L2348. The observation and area terms are fixed in affine coordinates
on the tensor input. Wick integration leaves a joint polynomial in the
affine coordinates, prediction entries, covariance entries, and external field.

The polynomial constructions are adapted from sigma-model,
`SigmaModel/Proofs/Drift/MapRegularity/FiniteSmoothness.lean` and
`SigmaModel/Proofs/Drift/MapRegularity/GaussianCorrection.lean`.

-/

public section

open Finset MvPolynomial
open scoped Matrix

namespace SigmaModel.DriftMapOneStepBounds

open DriftMapRegularity

noncomputable section

/-- The three tensors in finitely many affine coordinates. -/
@[expose] def tensorAffine {d : ℕ} {X J : Type} [Fintype J] (T : J → DriftTensors d X)
    (u : J → ℝ) : DriftTensors d X :=
  ⟨fun x y => ∑ j, u j * (T j).K x y,
    fun I w => ∑ j, u j * (T j).F I w,
    fun I w => ∑ j, u j * (T j).G I w⟩

private theorem affine_diag {d m : ℕ} {J X : Type} [Fintype J] [Fintype X]
    (F : J → DriftTensor d X m) (u : J → ℝ) (v : X → Amb d) :
    DriftTensor.diag (fun I w => ∑ j, u j * F j I w) v =
      ∑ j, u j * (F j).diag v := by
  simp only [DriftTensor.diag, Finset.mul_sum]
  exact Finset.sum_comm

private theorem affine_action_component {J : Type} [Fintype J]
    (u D : J → ℝ) (hu : ∑ j, u j = 1) (a b c : ℝ) :
    (∑ j, u j * D j) / a + b - c = ∑ j, u j * (D j / a + b - c) := by
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul, ← mul_div_assoc, hu, one_mul, Finset.sum_div]

private theorem action_affine {d : ℕ} {J X Y : Type} [Fintype J] [Fintype X] [Fintype Y]
    (Q : Matrix Y X ℝ) (T : J → DriftTensors d X) (u : J → ℝ) (hu : ∑ j, u j = 1)
    (v : X → Amb d) (w : Y → Amb d) :
    driftActionTerms Q (tensorAffine T u) v w =
      (∑ j, u j * (driftActionTerms Q (T j) v w).1,
       ∑ j, u j * (driftActionTerms Q (T j) v w).2) := by
  unfold driftActionTerms
  simp only [tensorAffine, affine_diag]
  exact Prod.ext (affine_action_component u _ hu _ _ _) (affine_action_component u _ hu _ _ _)

abbrev Noise (d : ℕ) (X : Type) := X × Fin d
abbrev Params (J X Y : Type) := J ⊕ (X × Y)

private def meanSubstitution {d : ℕ} {J X Y : Type} [Fintype Y] :
    ((X ⊕ Y) × Fin d) →
      MvPolynomial (((Params J X Y) ⊕ (Y × Fin d)) ⊕ Noise d X) ℝ
  | (.inl x, i) => (∑ y : Y, MvPolynomial.X (.inl (.inl (.inr (x, y)))) *
        MvPolynomial.X (.inl (.inr (y, i)))) + MvPolynomial.X (.inr (x, i))
  | (.inr y, i) => MvPolynomial.X (.inl (.inr (y, i)))

@[expose] def parameters {J X Y : Type} (t : J → ℝ) (P : Matrix X Y ℝ) : Params J X Y → ℝ :=
  Sum.elim t (fun xy => P xy.1 xy.2)

/-- The covariance of the noise indexed by the coordinate as well as the site. -/
@[expose] def affineNoiseCov {d : ℕ} {X : Type} (C : Matrix X X ℝ) :
    Matrix (Noise d X) (Noise d X) ℝ :=
  fun x y => if x.2 = y.2 then C x.1 y.1 else 0

private theorem eval_substitution {d : ℕ} {J X Y : Type} [Fintype Y]
    (P : Matrix X Y ℝ) (v : Y → Amb d) (z : Noise d X → ℝ) (t : J → ℝ) :
    ∀ k, (meanSubstitution k).eval (Sum.elim
      (Sum.elim (parameters t P) (fun yi : Y × Fin d => v yi.1 yi.2)) z) =
      Sum.elim (fun x => (∑ y, P x y • v y) + WithLp.toLp 2 (fun a => z (x, a))) v k.1 k.2 := by
  rintro ⟨x | y, i⟩
  · simp [meanSubstitution, parameters, WithLp.ofLp_sum, smul_eq_mul]
  · simp [meanSubstitution]

theorem gaussian_terms_affine_polynomial {d : ℕ} {J B X Y : Type}
    [Fintype J] [Fintype B] [Fintype X] [Fintype Y] [DecidableEq X]
    (weight : B → ℝ) (hw : ∑ k, weight k = 1) (site : Y → B → X)
    (T : J → DriftTensors d X)
    (hF : ∀ j I, ∃ A : (Amb d) [×4]→L[ℝ] ℝ, ∀ w, (T j).F I w = A w)
    (hG : ∀ j I, ∃ A : (Amb d) [×6]→L[ℝ] ℝ, ∀ w, (T j).G I w = A w) :
    let Q : Matrix Y X ℝ := fun y x => ∑ k, if site y k = x then weight k else 0
    ∃ p q : MvPolynomial ((Params J X Y ⊕ (Y × Fin d)) ⊕ (Noise d X × Noise d X)) ℝ,
      ∀ (t : J → ℝ) (_ht : ∑ j, t j = 1) (v : Y → Amb d) (C : Matrix X X ℝ),
        (affineNoiseCov (d := d) C).PosSemidef →
        let P := C * Qᵀ
        let b := Sum.elim (Sum.elim (parameters t P) (fun yi : Y × Fin d => v yi.1 yi.2))
          (fun ij => affineNoiseCov (d := d) C ij.1 ij.2)
        driftGaussianTerms Q (tensorAffine T t) C v = (p.eval b, q.eval b) := by
  classical
  dsimp only
  choose p q h using fun j => action_polynomial weight hw site (T j) (hF j) (hG j)
  let tvar (j : J) : MvPolynomial ((Params J X Y ⊕ (Y × Fin d)) ⊕ Noise d X) ℝ :=
    MvPolynomial.X (.inl (.inl (.inl j)))
  let σ := eval₂Hom C (meanSubstitution (d := d) (J := J) (X := X) (Y := Y))
  let p₀ := ∑ j, tvar j * σ (p j)
  let q₀ := ∑ j, tvar j * σ (q j)
  obtain ⟨p₁, q₁, h₁⟩ := gaussian_correction_polynomials p₀ q₀
  refine ⟨p₁, q₁, fun t ht v S hS => ?_⟩
  let Q : Matrix Y X ℝ := fun y x => ∑ k, if site y k = x then weight k else 0
  let P := S * Qᵀ
  let b := Sum.elim (parameters t P) (fun yi : Y × Fin d => v yi.1 yi.2)
  have he (z : Noise d X → ℝ) (r : MvPolynomial ((X ⊕ Y) × Fin d) ℝ) :
      (σ r).eval (Sum.elim b z) = r.eval (fun k =>
        Sum.elim (fun x => (∑ y, P x y • v y) + WithLp.toLp 2 (fun a => z (x, a))) v
          k.1 k.2) := by
    have hcomp : (eval (Sum.elim b z)).comp σ = eval (fun k =>
        Sum.elim (fun x => (∑ y, P x y • v y) + WithLp.toLp 2 (fun a => z (x, a))) v
          k.1 k.2) := by
      apply MvPolynomial.ringHom_ext
      · intro r
        simp [σ]
      · intro k
        simpa only [RingHom.comp_apply, eval_X, σ, eval₂Hom_X'] using
          eval_substitution P v z t k
    exact DFunLike.congr_fun hcomp r
  let u (z : Noise d X → ℝ) (x : X) := (∑ y, P x y • v y) + WithLp.toLp 2 (fun a => z (x, a))
  have hact (z : Noise d X → ℝ) :
      (p₀.eval (Sum.elim b z), q₀.eval (Sum.elim b z)) =
        driftActionTerms Q (tensorAffine T t) (u z) v := by
    have htv (j : J) : (tvar j).eval (Sum.elim b z) = t j := eval_X _
    simp only [p₀, q₀, eval_sum, eval_mul, htv, he, action_affine Q T t ht]
    exact Prod.ext
      (Finset.sum_congr rfl fun j _ => congrArg (fun r : ℝ × ℝ => t j * r.1) (h j (u z) v))
      (Finset.sum_congr rfl fun j _ => congrArg (fun r : ℝ × ℝ => t j * r.2) (h j (u z) v))
  change driftGaussianTerms Q (tensorAffine T t) S v =
    (p₁.eval (Sum.elim b fun ij => affineNoiseCov S ij.1 ij.2),
      q₁.eval (Sum.elim b fun ij => affineNoiseCov S ij.1 ij.2))
  rw [← h₁ b (affineNoiseCov S) hS]
  have hpz (z : Noise d X → ℝ) :
      p₀.eval (Sum.elim b z) = (driftActionTerms Q (tensorAffine T t) (u z) v).1 :=
    congrArg Prod.fst (hact z)
  have hqz (z : Noise d X → ℝ) :
      q₀.eval (Sum.elim b z) = (driftActionTerms Q (tensorAffine T t) (u z) v).2 :=
    congrArg Prod.snd (hact z)
  simp only [hpz, hqz]
  rfl

end

end SigmaModel.DriftMapOneStepBounds
