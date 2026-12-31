module

public import SigmaModel.Statements.Euclid.Inverse
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! # Hessian symmetry and tensor coercivity, P2:L2493, L2505. -/

public section

open Finset

namespace SigmaModel.EuclidInverse

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d j : ℕ}

theorem hess_symm {W : EuclidCoords ι d → ℝ} (hW : Bg.HasPolynomialJets W)
    (z : EuclidCoords ι d) (a c : EuclidCoord ι d) :
    euclidHess W z a c = euclidHess W z c a := by
  let L (i : EuclidCoord ι d) : (EuclidCoords ι d →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)
  have hs : ContDiff ℝ (1 : WithTop ENat) (fderiv ℝ W) :=
    hW.1.fderiv_right (by simp)
  have hd (i k : EuclidCoord ι d) : Bg.coordDeriv i (Bg.coordDeriv k W) z =
      fderiv ℝ (fderiv ℝ W) z (Pi.single i 1) (Pi.single k 1) := by
    change fderiv ℝ (L k ∘ fderiv ℝ W) z (Pi.single i 1) = _
    rw [fderiv_comp z (L k).differentiableAt (hs.differentiable one_ne_zero z), (L k).fderiv]
    rfl
  unfold euclidHess
  rw [hd, hd]
  exact hW.1.contDiffAt.isSymmSndFDerivAt (by simp) _ _

/-- A quadratic lower bound is preserved by the sum over ordered tensor slots. -/
theorem mass_coercive {W : EuclidCoords ι d → ℝ} {γ : ℝ}
    (hW : EuclidPotential W γ) (z : EuclidCoords ι d) (u : EuclidTensor ι d j) :
    j * γ * (∑ A, u A ^ 2) ≤ ∑ A, euclidMass W z u A * u A := by
  classical
  have hs (k : Fin j) :
      γ * (∑ A, u A ^ 2) ≤
        ∑ A, ∑ c, euclidHess W z (A k) c * u (Function.update A k c) * u A := by
    let e := Equiv.piSplitAt k (fun _ : Fin j => EuclidCoord ι d)
    let v (t : (i : {i : Fin j // i ≠ k}) → EuclidCoord ι d) (c : EuclidCoord ι d) :=
      u (e.symm (c,t))
    have hk (A : EuclidIndex ι d j) (c : EuclidCoord ι d) :
        Function.update A k c = e.symm (c, (e A).2) := by
      funext i
      by_cases hi : i = k
      · subst i
        simp [e, Equiv.piSplitAt]
      · simp [e, Equiv.piSplitAt, hi]
    rw [Fintype.sum_equiv e (fun A => u A ^ 2)
      (fun p => u (e.symm p) ^ 2) (by intro A; simp)]
    rw [Fintype.sum_equiv e
      (fun A => ∑ c, euclidHess W z (A k) c * u (Function.update A k c) * u A)
      (fun p => ∑ c, euclidHess W z p.1 c * v p.2 c * v p.2 p.1) ?_]
    · let T := {i : Fin j // i ≠ k} → EuclidCoord ι d
      have hleft : (∑ p : EuclidCoord ι d × T, u (e.symm p) ^ 2) =
          ∑ t : T, ∑ a : EuclidCoord ι d, v t a ^ 2 := by
        rw [Fintype.sum_prod_type, sum_comm]
      have hright : (∑ p : EuclidCoord ι d × T,
          ∑ c, euclidHess W z p.1 c * v p.2 c * v p.2 p.1) =
          ∑ t : T, ∑ a : EuclidCoord ι d,
            ∑ c, euclidHess W z a c * v t c * v t a := by
        rw [Fintype.sum_prod_type, sum_comm]
      rw [hleft, hright]
      rw [mul_sum]
      apply sum_le_sum fun t _ => ?_
      refine (hW.2.2.1 z (v t)).trans_eq ?_
      apply sum_congr rfl fun a _ => sum_congr rfl fun c _ => ?_
      ring
    · intro A
      apply sum_congr rfl fun c _ => ?_
      rw [hk]
      have hv : v (e A).2 (e A).1 = u A := by
        change u (e.symm ((e A).1, (e A).2)) = u A
        rw [Prod.mk.eta, e.symm_apply_apply]
      rw [hv]
      rfl
  calc
    _ = ∑ k : Fin j, γ * (∑ A, u A ^ 2) := by simp; ring
    _ ≤ ∑ k : Fin j, ∑ A, ∑ c,
        euclidHess W z (A k) c * u (Function.update A k c) * u A :=
      sum_le_sum fun k _ => hs k
    _ = _ := by
      simp only [euclidMass, sum_mul]
      rw [sum_comm]

end SigmaModel.EuclidInverse
