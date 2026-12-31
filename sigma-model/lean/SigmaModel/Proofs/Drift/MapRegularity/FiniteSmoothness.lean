module

public import SigmaModel.Statements.Drift.MapRegularity
public import SigmaModel.Proofs.Drift.MapRegularity.ActionPolynomial
import SigmaModel.Proofs.Drift.MapRegularity.GaussianCorrection
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Smoothness of finite corrections for `DriftMapRegularity`

The finite Gaussian correction of L2262 and L2341 is smooth on a
line wherever the precision is invertible with positive covariance.
-/

public section

open Filter MeasureTheory MvPolynomial
open scoped Matrix Matrix.Norms.Operator Topology

namespace SigmaModel.DriftMapRegularity

noncomputable section

private abbrev Noise (d : ℕ) (X : Type) := X × Fin d
private abbrev Params (X Y : Type) := Unit ⊕ (X × Y)

private def meanSubstitution {d : ℕ} {X Y : Type} [Fintype Y] :
    ((X ⊕ Y) × Fin d) →
      MvPolynomial (((Params X Y) ⊕ (Y × Fin d)) ⊕ Noise d X) ℝ
  | (.inl x, i) => (∑ y : Y, MvPolynomial.X (.inl (.inl (.inr (x, y)))) *
        MvPolynomial.X (.inl (.inr (y, i)))) + MvPolynomial.X (.inr (x, i))
  | (.inr y, i) => MvPolynomial.X (.inl (.inr (y, i)))

private def parameters {X Y : Type} (t : ℝ) (P : Matrix X Y ℝ) : Params X Y → ℝ :=
  Sum.elim (fun _ => t) (fun xy => P xy.1 xy.2)

private def noiseCov {d : ℕ} {X : Type} (C : Matrix X X ℝ) :
    Matrix (Noise d X) (Noise d X) ℝ :=
  fun x y => if x.2 = y.2 then C x.1 y.1 else 0

private theorem eval_substitution {d : ℕ} {X Y : Type} [Fintype Y]
    (P : Matrix X Y ℝ) (v : Y → Amb d) (z : Noise d X → ℝ) (t : ℝ) :
    ∀ k, (meanSubstitution k).eval (Sum.elim
      (Sum.elim (parameters t P) (fun yi : Y × Fin d => v yi.1 yi.2)) z) =
      Sum.elim (fun x => (∑ y, P x y • v y) + WithLp.toLp 2 (fun a => z (x, a))) v k.1 k.2 := by
  rintro ⟨x | y, i⟩
  · simp [meanSubstitution, parameters, WithLp.ofLp_sum, smul_eq_mul]
  · simp [meanSubstitution]

private theorem action_mix {d : ℕ} {X Y : Type} [Fintype X] [Fintype Y]
    (Q : Matrix Y X ℝ) (T T' : DriftTensors d X) (t : ℝ) (u : X → Amb d) (v : Y → Amb d) :
    driftActionTerms Q (T.mix T' t) u v =
      ((1 - t) * (driftActionTerms Q T u v).1 + t * (driftActionTerms Q T' u v).1,
       (1 - t) * (driftActionTerms Q T u v).2 + t * (driftActionTerms Q T' u v).2) := by
  unfold driftActionTerms DriftTensor.diag
  simp only [DriftTensors.mix, Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1 <;> ring

private theorem gaussian_terms_polynomial {d : ℕ} {J X Y : Type}
    [Fintype J] [Fintype X] [Fintype Y] [DecidableEq X]
    (weight : J → ℝ) (hw : ∑ k, weight k = 1) (site : Y → J → X)
    (T T' : DriftTensors d X)
    (hF : ∀ I, ∃ A : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => Amb d) ℝ, ∀ w, T.F I w = A w)
    (hG : ∀ I, ∃ A : ContinuousMultilinearMap ℝ (fun _ : Fin 6 => Amb d) ℝ, ∀ w, T.G I w = A w)
    (hF' : ∀ I, ∃ A : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => Amb d) ℝ, ∀ w,
      T'.F I w = A w)
    (hG' : ∀ I, ∃ A : ContinuousMultilinearMap ℝ (fun _ : Fin 6 => Amb d) ℝ, ∀ w,
      T'.G I w = A w) :
    let Q : Matrix Y X ℝ := fun y x => ∑ k, if site y k = x then weight k else 0
    ∃ p q : MvPolynomial (((Params X Y) ⊕ (Y × Fin d)) ⊕ (Noise d X × Noise d X)) ℝ,
      ∀ (t : ℝ) (v : Y → Amb d) (C : Matrix X X ℝ), (noiseCov (d := d) C).PosSemidef →
        let P := C * Qᵀ
        let b := Sum.elim (Sum.elim (parameters t P) (fun yi : Y × Fin d => v yi.1 yi.2))
          (fun ij => noiseCov (d := d) C ij.1 ij.2)
        driftGaussianTerms Q (T.mix T' t) C v = (p.eval b, q.eval b) := by
  classical
  dsimp only
  obtain ⟨p, q, h⟩ := action_polynomial weight hw site T hF hG
  obtain ⟨p', q', h'⟩ := action_polynomial weight hw site T' hF' hG'
  let tvar : MvPolynomial (((Params X Y) ⊕ (Y × Fin d)) ⊕ Noise d X) ℝ :=
    MvPolynomial.X (.inl (.inl (.inl ())))
  let σ := eval₂Hom C (meanSubstitution (d := d) (X := X) (Y := Y))
  let p₀ := (1 - tvar) * σ p + tvar * σ p'
  let q₀ := (1 - tvar) * σ q + tvar * σ q'
  obtain ⟨p₁, q₁, h₁⟩ := gaussian_correction_polynomials p₀ q₀
  refine ⟨p₁, q₁, fun t v S hS => ?_⟩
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
  have hact (z : Noise d X → ℝ) :
      (p₀.eval (Sum.elim b z), q₀.eval (Sum.elim b z)) =
        driftActionTerms Q (T.mix T' t)
          (fun x => (∑ y, P x y • v y) + WithLp.toLp 2 (fun a => z (x, a))) v := by
    have htv : tvar.eval (Sum.elim b z) = t := by
      change (MvPolynomial.X (.inl (.inl (.inl ())))).eval (Sum.elim b z) = t
      exact eval_X _
    simp only [p₀, q₀, eval_add, eval_mul, map_sub, map_one, htv, he]
    rw [action_mix]
    exact congrArg₂ (fun r s : ℝ × ℝ =>
      ((1 - t) * r.1 + t * s.1, (1 - t) * r.2 + t * s.2)) (h _ v) (h' _ v)
  change driftGaussianTerms Q (T.mix T' t) S v =
    (p₁.eval (Sum.elim b fun ij => noiseCov S ij.1 ij.2),
      q₁.eval (Sum.elim b fun ij => noiseCov S ij.1 ij.2))
  rw [← h₁ b (noiseCov S) hS]
  let R (z : Noise d X → ℝ) := driftActionTerms Q (T.mix T' t)
    (fun x => (∑ y, P x y • v y) + WithLp.toLp 2 (fun a => z (x, a))) v
  have hpz (z : Noise d X → ℝ) : p₀.eval (Sum.elim b z) = (R z).1 :=
    congrArg Prod.fst (hact z)
  have hqz (z : Noise d X → ℝ) : q₀.eval (Sum.elim b z) = (R z).2 :=
    congrArg Prod.snd (hact z)
  simp only [hpz, hqz]
  rfl

private theorem noiseCov_nonneg {d : ℕ} {X : Type} [Fintype X]
    {C : Matrix X X ℝ} (hC : C.PosSemidef) : (noiseCov (d := d) C).PosSemidef := by
  have he : noiseCov (d := d) C = Matrix.kronecker C (1 : Matrix (Fin d) (Fin d) ℝ) := by
    ext x y
    by_cases h : x.2 = y.2 <;> simp [noiseCov, Matrix.one_apply, h]
  rw [he]
  exact hC.kronecker Matrix.PosSemidef.one

end

end SigmaModel.DriftMapRegularity

