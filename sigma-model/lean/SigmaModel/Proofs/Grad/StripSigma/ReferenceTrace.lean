module

public import SigmaModel.Statements.Grad.WeightParts
import SigmaModel.Proofs.Grad.StripSigma.FinitePrecision
import SigmaModel.Proofs.Grad.WeightFold.ReferenceSigma
import SigmaModel.Proofs.Compact.LocalCentres.RegularGrid
import SigmaModel.Proofs.Pred.Distance.PeriodFibres
import SigmaModel.Proofs.Pred.FinitePrecision.FoldCoercivity

/-!
# The reference covariance contribution (P2:L3274–3275)

Translation invariance is proved directly on the finite reference grid. It
uses the symmetry of the finite covariance and the exact quotient definition.
-/

public section

namespace SigmaModel.GradStripSigma

open Compact SigmaModel.Pred SigmaModel.Pred.Distance
open SigmaModel.Grad CompactLocalCentres

open scoped Matrix

private theorem finite_covariant (g : Grid) (hg : g.Legal) (hr : g.remainder = 0)
    (φ : ℝ → ℝ) (K : Lattice → Lattice → ℝ)
    (hK : ∀ x y v, K (x+v) (y+v) = K x y) (z : g.Y) :
    (g.C φ (planeFold g.fine K)).submatrix (fineTranslate g z) (fineTranslate g z) =
      g.C φ (planeFold g.fine K) := by
  let e := fineTranslate g z
  let f := Equiv.addRight z
  have hQ : (g.Q φ).submatrix f e = g.Q φ := regular_Q_translate g φ hg hr z
  have hQt : (g.Q φ).transpose.submatrix e f = (g.Q φ).transpose := by
    simpa only [Matrix.transpose_submatrix] using congrArg Matrix.transpose hQ
  have hG : ((g.Q φ).transpose * g.Q φ).submatrix e e =
      (g.Q φ).transpose * g.Q φ := by
    rw [← Matrix.submatrix_mul_equiv _ _ e f e, hQ, hQt]
  have hK' : (planeFold g.fine K).submatrix e e = planeFold g.fine K := by
    ext x y
    simpa only [Matrix.submatrix_apply, e, fineTranslate, Equiv.coe_addRight] using
      finite_reference_covariant K hK x y _
  have hA : (g.A φ (planeFold g.fine K)).submatrix e e = g.A φ (planeFold g.fine K) :=
    congrArg₂ (· + ·) hK' hG
  change ((g.A φ (planeFold g.fine K))⁻¹).submatrix e e = _
  rw [← Matrix.inv_submatrix_equiv, hA]
  rfl

/-- On an equal grid the lifted reference hypotheses supply the exact sigma
identity with the finite reference trace. -/
theorem reference_sigma (g : Grid) (φ : ℝ → ℝ) (K C W : Lattice → Lattice → ℝ)
    {a B : ℝ} (h : GradPlaneInput g φ (planeFold g.fine K) K C a B)
    (hr : g.remainder = 0) (hK : ∀ x y v, K (x+v) (y+v) = K x y)
    (hW : ∀ x y v, W (x+v) (y+v) = W x y) (hsym : ∀ x y, W x y = W y x)
    (hrow : ∀ x, HasSum (W x) 1) :
    ∀ Y, sigma g (planeFold g.fine W) (planeFold g.fine C) Y =
      -traceMean (planeFold g.fine W) (planeFold g.fine C) := by
  obtain ⟨hg, -, -, -, -, -, -, -, he, hp, -⟩ := h
  have ht : (planeFold g.fine W).transpose = planeFold g.fine W :=
    PredFinite.folded_symmetric (fun x y z => hW x y (g.fine • z)) hsym
  have hs : (planeFold g.fine C).transpose = planeFold g.fine C := by
    rw [he]
    exact hp.isHermitian.isSymm.eq
  apply GradReferenceSigma.proof g hg hr _ _ ht hs
  · intro x
    let T := Periods.square g.fine g.fine
    have hsum := (hrow (T.lift x)).tsum_fiberwise T.proj
    exact (hasSum_fintype _).unique hsum
  · intro z x y
    refine ⟨finite_reference_covariant W hW x y _, ?_⟩
    rw [he]
    have hxy := congrFun (congrFun (finite_covariant g hg hr φ K hK z) x) y
    simpa only [Matrix.submatrix_apply, fineTranslate, Equiv.coe_addRight, Nat.cast_mul]
      using hxy

end SigmaModel.GradStripSigma
