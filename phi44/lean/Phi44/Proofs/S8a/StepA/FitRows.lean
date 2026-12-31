module

public import Phi44.Defs.S8a.Coords
public import Phi44.Proofs.S7.Convex.Geometry
import Phi44.Proofs.S8a.StepA.Bounds
import Phi44.Proofs.S8a.StepA.Envelope

/-!
# Weighted Hessian bounds for the coordinate fit

The four terms in the averaged Hessian expansion give a bound of order
the coupling in the weighted row norm used in the fit
(paper lines 2052–2057).
-/

namespace Phi44.Proofs

variable {b m N : ℕ} [NeZero b] [NeZero N]
variable {ν r gm ϱ' T K' A a CG CJ CP Av E₀ : ℝ} {H' : TorusField N → ℝ}

/-- Collect the weighted rows of the four Hessian contributions. -/
public theorem stepA_fitRows (hr : 0 < ϱ') (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2)
    (hg : 0 < gm) (hgm1 : gm ≤ 1) (hKg : K' * gm^2 ≤ gm)
    (hag : a ≤ A * gm) (hrfit : |r| ≤ K' * gm^2 + a)
    (hCG : 0 ≤ CG) (hCJ : 0 ≤ CJ) (hCP : 0 ≤ CP) (hAv : 0 ≤ Av)
    (hE₀ : 0 ≤ E₀) (hEsmall : E₀ ≤ K' * gm^2)
    (J S Ea : Matrix (TorusSite N) (TorusSite N) ℝ)
    (hJrow : ∀ x, ∑ y, Real.exp (ϱ' * torusDist x y) * |J x y| ≤ (CJ * b) * (K' * gm^2))
    (hSker : ∀ x y, |S x y| ≤ CP * env (2 * ϱ') 1 ![x, y])
    (hEavg : ∀ x y, |Ea x y| ≤ (Av * E₀) * env (2 * ϱ') 1 ![x, y]) :
    let Lt := refInvDerivT b (m + 1) N ν T
    let Rw := (convexExpMass ϱ')^2
    let CB := 2 * (b : ℝ)^2 * (1 + A) * CG * Rw + CJ * b + 96 * CP * Rw + Av * Rw
    (∀ x y, |Lt x y| ≤ CG * env (2 * ϱ') 1 ![x, y]) →
    (coordB b (m + 1) N T H' ν = ((b : ℝ)^2 * ν * r) • Lt + J +
      (-6 * ν^4 * gm^2) • S + Ea) →
    ∀ x, ∑ y, Real.exp (ϱ' * torusDist x y) * |coordB b (m + 1) N T H' ν x y| ≤ CB * gm := by
  intro Lt Rw CB hLt hB'
  have hν₀ : 0 < ν := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hν.1
  have hRw : 0 ≤ Rw := sq_nonneg _
  have hJrow' (x : TorusSite N) :
      ∑ y, Real.exp (ϱ' * torusDist x y) * |J x y| ≤ (CJ * b) * gm :=
    (hJrow x).trans (mul_le_mul_of_nonneg_left hKg (by positivity))
  have hRrow (L : ℕ) [NeZero L] (D : Matrix (TorusSite L) (TorusSite L) ℝ) (ε' : ℝ)
      (hε' : 0 ≤ ε') (hD : ∀ x y, |D x y| ≤ ε' * env (2 * ϱ') 1 ![x, y]) (x : TorusSite L) :
      ∑ y, Real.exp (ϱ' * torusDist x y) * |D x y| ≤ Rw * ε' :=
    stepA_weightedRow_le hr hε' D hD x
  have hmassSize : |(b : ℝ)^2 * ν * r| ≤ 2 * (b : ℝ)^2 * (1 + A) * gm := by
    have hR : |r| ≤ (1 + A) * gm := by
      linarith only [hrfit, hKg, hag]
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_nonneg hν₀.le]
    calc
      _ ≤ ((b : ℝ)^2 * 2) * ((1 + A) * gm) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hν.2 (sq_nonneg _)) hR (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hqSize : |(-6 : ℝ) * ν^4 * gm^2| ≤ 96 * gm^2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hν₀.le 4), abs_of_nonneg (sq_nonneg gm)]
    norm_num
    have hh := pow_le_pow_left₀ hν₀.le hν.2 4
    norm_num at hh
    exact mul_le_mul_of_nonneg_right (by linarith only [hh]) (sq_nonneg gm)
  intro x
  rw [hB']
  have hrE : Rw * (Av * E₀) ≤ Rw * Av * gm := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hEsmall.trans hKg) hAv) hRw
  have hrS : |(-6 : ℝ) * ν^4 * gm^2| * (Rw * CP) ≤ 96 * CP * Rw * gm := by
    have hg₂ : gm^2 ≤ gm := by nlinarith only [mul_le_mul_of_nonneg_right hgm1 hg.le]
    have hh := mul_le_mul_of_nonneg_right (hqSize.trans (mul_le_mul_of_nonneg_left hg₂ (by norm_num))) (show 0 ≤ Rw * CP by positivity)
    exact hh.trans_eq (by ring)
  have hrM : |(b : ℝ)^2 * ν * r| * (Rw * CG) ≤ 2 * (b : ℝ)^2 * (1 + A) * CG * Rw * gm :=
    (mul_le_mul_of_nonneg_right hmassSize (mul_nonneg hRw hCG)).trans_eq (by ring)
  exact (stepA_row_add _ _ (stepA_row_add _ _ (stepA_row_add _ _
    (fun x => (stepA_row_smul Lt _ (hRrow N Lt CG hCG hLt) x).trans hrM)
    hJrow') (fun x => (stepA_row_smul S _ (hRrow N S CP hCP hSker) x).trans hrS))
    (fun x => (hRrow N Ea (Av * E₀) (by positivity) (fun x y => (hEavg x y)) x).trans hrE) x).trans_eq
    (by dsimp only [CB]; ring)

end Phi44.Proofs
