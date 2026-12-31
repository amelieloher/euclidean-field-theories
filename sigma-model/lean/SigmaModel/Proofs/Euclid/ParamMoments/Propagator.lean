module

public import SigmaModel.Statements.Euclid.Flow
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Unweighted propagator bound

For EuclidParamUniformMoments, P2:L2566–2569 and P2:L2635.
-/

public section

open Finset

namespace SigmaModel.ParamMoments

noncomputable section

variable {ι Ω : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω] {d : ℕ}

/-- The full Hessian lower bound implies exponential decay of every propagator entry. -/
theorem propagator_entry {γ : ℝ} {W : EuclidCoords ι d → ℝ}
    {X : Ω → ℝ → EuclidCoords ι d} {G : EuclidPropagator Ω ι d}
    (hW : EuclidPotential W γ) (hG : G.IsSolution W X)
    (ξ : Ω) (s t : ℝ) (hst : s ≤ t) (c e : EuclidCoord ι d) :
    |G ξ t s c e| ≤ Real.exp (-γ * (t - s)) := by
  let R : ℝ → ℝ := fun u => ∑ k, G ξ u s k e ^ 2
  let Q : ℝ → ℝ := fun u => ∑ k, ∑ j,
    G ξ u s k e * euclidHess W (X ξ u) k j * G ξ u s j e
  have hR (u : ℝ) : HasDerivAt R (-2 * Q u) u := by
    have hd := HasDerivAt.fun_sum (u := univ) (fun k _ => (hG.2.2 ξ s u k e).pow 2)
    convert hd using 1
    dsimp [Q]
    simp only [pow_one, mul_neg]
    rw [mul_sum]
    apply sum_congr rfl
    intro k _
    rw [mul_sum, mul_sum, ← sum_neg_distrib]
    apply sum_congr rfl
    intro j _
    ring
  let F : ℝ → ℝ := fun u => Real.exp (2 * γ * (u - s)) * R u
  have hF (u : ℝ) : HasDerivAt F
      (Real.exp (2 * γ * (u - s)) * (2 * γ * R u - 2 * Q u)) u := by
    have hd := ((hasDerivAt_id u).sub_const s).const_mul (2 * γ)
    have hd' := hd.exp.mul (hR u)
    convert hd' using 1
    · rfl
    · simp only [id_eq, mul_one]
      ring
  have ha : Antitone F := antitone_of_deriv_nonpos
    (fun u => (hF u).differentiableAt) (fun u => by
      rw [(hF u).deriv]
      apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      have hq : γ * R u ≤ Q u := hW.2.2.1 (X ξ u) (fun k => G ξ u s k e)
      linarith)
  have hFs : F s = 1 := by
    simp [F, R, hG.2.1 ξ s, Matrix.one_apply, Finset.sum_ite_eq']
  have hb := ha hst
  rw [hFs] at hb
  have hRt : R t ≤ Real.exp (-γ * (t-s)) ^ 2 := by
    have hb' : Real.exp (2 * γ * (t - s)) * R t ≤ 1 := hb
    rw [← Real.exp_nat_mul, Nat.cast_ofNat, show 2 * (-γ * (t - s)) =
      -(2 * γ * (t - s)) by ring, Real.exp_neg]
    rw [← one_div, le_div_iff₀ (Real.exp_pos _)]
    simpa [mul_comm] using hb'
  have hc : G ξ t s c e ^ 2 ≤ R t :=
    single_le_sum (fun k _ => sq_nonneg (G ξ t s k e)) (mem_univ c)
  nlinarith [sq_abs (G ξ t s c e), abs_nonneg (G ξ t s c e), Real.exp_pos (-γ * (t-s))]

end

end SigmaModel.ParamMoments
