module

public import Phi44Eps.Proofs.S9.ChainEquation.Calculus
public import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Associativity of integrals of smooth matrix functions against paths

Paper `paper/phi44eps.tex`, the paragraph "The free chain" (line 8957). For matrix functions `c`, `σ` of class `C¹` and a continuous path `β` let `n = ∫ σ dβ`. Then `∫ c dn = ∫ (c σ) dβ`
(`pathIntegral_assoc`). All integrals are integrals by parts along one path.
-/

public section

open MeasureTheory Set
open scoped Matrix

namespace Phi44Eps.Proofs.LowerFree

open ChainEquation

variable {X : Type} [Fintype X]

/-- The derivative of a matrix function applied to a vector function. -/
theorem hasDerivAt_mulVec {A : ℝ → Matrix X X ℝ} {A' : Matrix X X ℝ} {v : ℝ → X → ℝ} {v' : X → ℝ} {t : ℝ} (hA : ∀ x y, HasDerivAt (fun t => A t x y) (A' x y) t)
    (hv : ∀ y, HasDerivAt (fun t => v t y) (v' y) t) (x : X) : HasDerivAt (fun t => (A t *ᵥ v t) x) ((A' *ᵥ v t + A t *ᵥ v') x) t := by
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun y _ => (hA x y).mul (hv y)

theorem continuous_mulVec {A : ℝ → Matrix X X ℝ} {v : ℝ → X → ℝ} (hA : ∀ x y, Continuous fun t => A t x y) (hv : Continuous v) : Continuous fun t => A t *ᵥ v t :=
  continuous_pi fun x => continuous_finsetSum _ fun y _ => (hA x y).mul ((continuous_apply y).comp hv)

/-- `∫₀ᵗ a dF = a(t) F(t) - ∫₀ᵗ a' F`, with matrices applied to vectors. -/
theorem pathIntegral_eq_mulVec {a a' : ℝ → Matrix X X ℝ} {F : ℝ → X → ℝ} (ha : ∀ t x y, HasDerivAt (fun t => a t x y) (a' t x y) t) (hc : ∀ x y, Continuous fun t => a' t x y)
    (hF : Continuous F) (t : ℝ) (x : X) : pathIntegral a F t x = (a t *ᵥ F t) x - ∫ s in (0 : ℝ)..t, (a' s *ᵥ F s) x := by
  have hd (y : X) : deriv (fun s => a s x y) = fun s => a' s x y := funext fun s => (ha s x y).deriv
  simp only [pathIntegral, hd, Finset.sum_sub_distrib, Matrix.mulVec, dotProduct]
  have hi (y : X) : IntervalIntegrable (fun s => a' s x y * F s y) volume 0 t := ((hc x y).mul ((continuous_apply y).comp hF)).intervalIntegrable _ _
  exact congrArg (_ - ·) (intervalIntegral.integral_finsetSum fun y _ => hi y).symm

/-- **Associativity**: `∫ c d(∫ σ dβ) = ∫ (c σ) dβ`. -/
theorem pathIntegral_assoc {c c' σ σ' : ℝ → Matrix X X ℝ} {β : ℝ → X → ℝ} (hc : ∀ t x y, HasDerivAt (fun t => c t x y) (c' t x y) t) (hc' : ∀ x y, Continuous fun t => c' t x y)
    (hσ : ∀ t x y, HasDerivAt (fun t => σ t x y) (σ' t x y) t) (hσ' : ∀ x y, Continuous fun t => σ' t x y) (hβ : Continuous β) (t : ℝ) (x : X) :
    pathIntegral c (pathIntegral σ β) t x = pathIntegral (fun t => c t * σ t) β t x := by
  have cc (x y : X) : Continuous fun t => c t x y := continuous_iff_continuousAt.2 fun t => (hc t x y).continuousAt
  have cσ (x y : X) : Continuous fun t => σ t x y := continuous_iff_continuousAt.2 fun t => (hσ t x y).continuousAt
  let J : ℝ → X → ℝ := fun t y => ∫ s in (0 : ℝ)..t, (σ' s *ᵥ β s) y
  have hJ' : Continuous fun s => σ' s *ᵥ β s := continuous_mulVec hσ' hβ
  have hJ (t : ℝ) (y : X) : HasDerivAt (fun t => J t y) ((σ' t *ᵥ β t) y) t := hasDerivAt_primitive ((continuous_apply y).comp hJ') 0 t
  have hJc : Continuous J := continuous_pi fun y => continuous_primitive ((continuous_apply y).comp hJ') 0
  have hn : pathIntegral σ β = fun t => σ t *ᵥ β t - J t := funext fun t => funext fun y => pathIntegral_eq_mulVec hσ hσ' hβ t y
  have hnc : Continuous (pathIntegral σ β) := by
    rw [hn]
    exact (continuous_mulVec cσ hβ).sub hJc
  have hp (t : ℝ) (x y : X) : HasDerivAt (fun t => (c t * σ t) x y) ((c' t * σ t + c t * σ' t) x y) t := by
    simp only [Matrix.add_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]
    exact HasDerivAt.fun_sum fun z _ => (hc t x z).mul (hσ t z y)
  have hp' (x y : X) : Continuous fun t => (c' t * σ t + c t * σ' t) x y := by
    simp only [Matrix.add_apply, Matrix.mul_apply]
    exact (continuous_finsetSum _ fun z _ => (hc' x z).mul (cσ z y)).add (continuous_finsetSum _ fun z _ => (cc x z).mul (hσ' z y))
  rw [pathIntegral_eq_mulVec hc hc' hnc, pathIntegral_eq_mulVec hp hp' hβ, ← Matrix.mulVec_mulVec]
  have key : (c t *ᵥ J t) x + ∫ s in (0 : ℝ)..t, (c' s *ᵥ pathIntegral σ β s) x = ∫ s in (0 : ℝ)..t, ((c' s * σ s + c s * σ' s) *ᵥ β s) x := by
    refine eq_of_hasDerivAt (f := fun t => (c t *ᵥ J t) x + ∫ s in (0 : ℝ)..t, (c' s *ᵥ pathIntegral σ β s) x) (f' := fun t => ((c' t * σ t + c t * σ' t) *ᵥ β t) x)
      (fun t => ?_) (fun t => hasDerivAt_primitive ((continuous_apply x).comp (continuous_mulVec hp' hβ)) 0 t) ?_ t
    · refine ((hasDerivAt_mulVec (hc t) (hJ t) x).add (hasDerivAt_primitive ((continuous_apply x).comp (continuous_mulVec hc' hnc)) 0 t)).congr_deriv ?_
      simp only [Function.comp_apply, hn, Matrix.add_mulVec, Matrix.mulVec_sub, Pi.add_apply, Pi.sub_apply, Matrix.mulVec_mulVec]
      ring
    · have h0 : J 0 = 0 := funext fun y => by simp [J]
      simp [h0]
  rw [← key, hn, Matrix.mulVec_sub, Pi.sub_apply]
  ring

end Phi44Eps.Proofs.LowerFree
