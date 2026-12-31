module

public import Phi44Eps.Defs.S9.Chain
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Integrals of smooth matrix functions against continuous paths

Paper `paper/phi44eps.tex`, e.src.sde (line 2975). For a matrix function `a` of class `C¹` and a continuous path `F` with `F(0) = 0` let `∫₀ᵗ a dF = a(t) F(t) - ∫₀ᵗ a'(s) F(s) ds`
(`pathIntegral`). If `σ A = 1`, then `B = ∫ A dF` gives back `F = ∫ σ dB` (`pathIntegral_inverse`), and for `F = ∫₀ᵗ g` the integral is `∫₀ᵗ a g` (`pathIntegral_primitive`).
-/

public section

open MeasureTheory Set
open scoped NNReal

namespace Phi44Eps.Proofs.ChainEquation

variable {X : Type} [Fintype X]

/-- The integral `∫₀ᵗ a dF = a(t) F(t) - ∫₀ᵗ a'(s) F(s) ds`, for `F(0) = 0`. -/
@[expose] noncomputable def pathIntegral (a : ℝ → Matrix X X ℝ) (F : ℝ → X → ℝ) (t : ℝ) (x : X) : ℝ :=
  ∑ y, (a t x y * F t y - ∫ s in (0 : ℝ)..t, deriv (fun s => a s x y) s * F s y)

theorem hasDerivAt_primitive {f : ℝ → ℝ} (hf : Continuous f) (a t : ℝ) : HasDerivAt (fun t => ∫ s in a..t, f s) (f t) t :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _) hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt

theorem continuous_primitive {f : ℝ → ℝ} (hf : Continuous f) (a : ℝ) : Continuous fun t => ∫ s in a..t, f s :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_primitive hf a t).continuousAt

/-- Two functions with the same derivative and the same value at `0`. -/
theorem eq_of_hasDerivAt {f g f' : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (f' t) t) (hg : ∀ t, HasDerivAt g (f' t) t) (h0 : f 0 = g 0) (t : ℝ) : f t = g t := by
  have h (t : ℝ) : HasDerivAt (fun t => f t - g t) 0 t := ((hf t).sub (hg t)).congr_deriv (sub_self _)
  have h1 := is_const_of_deriv_eq_zero (fun t => (h t).differentiableAt) (fun t => (h t).deriv) t 0
  simp only [h0, sub_self] at h1
  exact sub_eq_zero.1 h1

variable {a σ A : ℝ → Matrix X X ℝ} {F G g : ℝ → X → ℝ}

omit [Fintype X] in
theorem continuous_entry_deriv (ha : ∀ x y, ContDiff ℝ 1 fun t => a t x y) (hF : Continuous F) (x y : X) : Continuous fun s => deriv (fun s => a s x y) s * F s y :=
  ((ha x y).continuous_deriv le_rfl).mul ((continuous_apply y).comp hF)

theorem continuous_pathIntegral (ha : ∀ x y, ContDiff ℝ 1 fun t => a t x y) (hF : Continuous F) : Continuous (pathIntegral a F) :=
  continuous_pi fun x => continuous_finsetSum _ fun y _ => ((ha x y).continuous.mul ((continuous_apply y).comp hF)).sub (continuous_primitive (continuous_entry_deriv ha hF x y) 0)

theorem pathIntegral_zero (h0 : F 0 = 0) : pathIntegral a F 0 = 0 := by
  funext x
  simp [pathIntegral, h0]

theorem pathIntegral_add (ha : ∀ x y, ContDiff ℝ 1 fun t => a t x y) (hF : Continuous F) (hG : Continuous G) (t : ℝ) (x : X) :
    pathIntegral a (F + G) t x = pathIntegral a F t x + pathIntegral a G t x := by
  rw [pathIntegral, pathIntegral, pathIntegral, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  have h1 := intervalIntegral.integral_add ((continuous_entry_deriv ha hF x y).intervalIntegrable (μ := volume) 0 t) ((continuous_entry_deriv ha hG x y).intervalIntegrable 0 t)
  simp only [Pi.add_apply, mul_add]
  rw [h1]
  ring

/-- `∫₀ᵗ a dF = ∫₀ᵗ a g` for `F = ∫₀ᵗ g`. -/
theorem pathIntegral_primitive (ha : ∀ x y, ContDiff ℝ 1 fun t => a t x y) (hg : Continuous g) (t : ℝ) (x : X) :
    pathIntegral a (fun t x => ∫ s in (0 : ℝ)..t, g s x) t x = ∫ s in (0 : ℝ)..t, ∑ y, a s x y * g s y := by
  have hgy (y : X) : Continuous fun s => g s y := (continuous_apply y).comp hg
  have hP : Continuous fun (t : ℝ) (x : X) => ∫ s in (0 : ℝ)..t, g s x := continuous_pi fun y => continuous_primitive (hgy y) 0
  have hd (y : X) (t : ℝ) : HasDerivAt (fun s => a s x y) (deriv (fun s => a s x y) t) t := ((ha x y).differentiable one_ne_zero t).hasDerivAt
  refine eq_of_hasDerivAt (f := fun t => pathIntegral a (fun t x => ∫ s in (0 : ℝ)..t, g s x) t x) (f' := fun t => ∑ y, a t x y * g t y) (fun t => ?_)
    (fun t => hasDerivAt_primitive (continuous_finsetSum _ fun y _ => (ha x y).continuous.mul (hgy y)) 0 t) (by simp [pathIntegral]) t
  unfold pathIntegral
  refine HasDerivAt.fun_sum fun y _ => ?_
  exact (((hd y t).mul (hasDerivAt_primitive (hgy y) 0 t)).sub (hasDerivAt_primitive (continuous_entry_deriv ha hP x y) 0 t)).congr_deriv (by ring)

/-- **Inversion**: if `σ A = 1`, then `B = ∫ A dF` gives `∫ σ dB = F`. -/
theorem pathIntegral_inverse [DecidableEq X] (hσ : ∀ x y, ContDiff ℝ 1 fun t => σ t x y) (hA : ∀ x y, ContDiff ℝ 1 fun t => A t x y) (h1 : ∀ t, σ t * A t = 1)
    (hF : Continuous F) (t : ℝ) (x : X) : pathIntegral σ (pathIntegral A F) t x = F t x := by
  have hB := continuous_pathIntegral hA hF
  let J : ℝ → X → ℝ := fun t y => ∑ z, ∫ s in (0 : ℝ)..t, deriv (fun s => A s y z) s * F s z
  have hBJ (t : ℝ) (y : X) : pathIntegral A F t y = (∑ z, A t y z * F t z) - J t y := by rw [pathIntegral, Finset.sum_sub_distrib]
  have hJ (t : ℝ) (y : X) : HasDerivAt (fun t => J t y) (∑ z, deriv (fun s => A s y z) t * F t z) t :=
    HasDerivAt.fun_sum fun z _ => hasDerivAt_primitive (continuous_entry_deriv hA hF y z) 0 t
  have hdσ (y : X) (t : ℝ) : HasDerivAt (fun s => σ s x y) (deriv (fun s => σ s x y) t) t := ((hσ x y).differentiable one_ne_zero t).hasDerivAt
  have hdA (y z : X) (t : ℝ) : HasDerivAt (fun s => A s y z) (deriv (fun s => A s y z) t) t := ((hA y z).differentiable one_ne_zero t).hasDerivAt
  -- the derivative of `σ A = 1`
  have hone (t : ℝ) (z : X) : ∑ y, (deriv (fun s => σ s x y) t * A t y z + σ t x y * deriv (fun s => A s y z) t) = 0 := by
    have h2 : HasDerivAt (fun s => ∑ y, σ s x y * A s y z) (∑ y, (deriv (fun s => σ s x y) t * A t y z + σ t x y * deriv (fun s => A s y z) t)) t :=
      HasDerivAt.fun_sum fun y _ => (hdσ y t).mul (hdA y z t)
    have h3 : (fun s => ∑ y, σ s x y * A s y z) = fun _ => (1 : Matrix X X ℝ) x z := funext fun s => by rw [← h1 s, Matrix.mul_apply]
    rw [h3] at h2
    exact h2.unique (hasDerivAt_const t _)
  have key (t : ℝ) : ∑ y, (σ t x y * J t y + ∫ s in (0 : ℝ)..t, deriv (fun s => σ s x y) s * pathIntegral A F s y) = 0 := by
    refine eq_of_hasDerivAt (f := fun t => ∑ y, (σ t x y * J t y + ∫ s in (0 : ℝ)..t, deriv (fun s => σ s x y) s * pathIntegral A F s y)) (g := fun _ => 0) (f' := fun _ => 0)
      (fun t => ?_) (fun t => hasDerivAt_const t _) (by simp [J]) t
    have h2 := HasDerivAt.fun_sum (u := Finset.univ) fun y (_ : y ∈ Finset.univ) =>
      ((hdσ y t).mul (hJ t y)).add (hasDerivAt_primitive (continuous_entry_deriv hσ hB x y) 0 t)
    refine h2.congr_deriv ?_
    have h4 : ∑ z, (∑ y, (deriv (fun s => σ s x y) t * A t y z + σ t x y * deriv (fun s => A s y z) t)) * F t z = 0 :=
      Finset.sum_eq_zero fun z _ => by rw [hone t z, zero_mul]
    simp only [Finset.sum_mul] at h4
    rw [Finset.sum_comm] at h4
    rw [← h4]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [hBJ]
    simp only [add_mul, Finset.sum_add_distrib, mul_sub, Finset.mul_sum, mul_assoc]
    ring
  have h5 : ∑ y, σ t x y * (∑ z, A t y z * F t z) = F t x := by
    have h6 : ((σ t * A t).mulVec (F t)) x = F t x := by rw [h1 t, Matrix.one_mulVec]
    rw [← Matrix.mulVec_mulVec] at h6
    exact h6
  have h7 : pathIntegral σ (pathIntegral A F) t x = (∑ y, σ t x y * (∑ z, A t y z * F t z)) -
      ∑ y, (σ t x y * J t y + ∫ s in (0 : ℝ)..t, deriv (fun s => σ s x y) s * pathIntegral A F s y) := by
    rw [pathIntegral, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [hBJ]
    ring
  rw [h7, h5, key t, sub_zero]

/-- The integral of the definition of the chain is `pathIntegral`. -/
theorem smoothStochasticIntegral_eq (w : X → ℝ≥0 → ℝ) (hw : ∀ y, w y 0 = 0) (t : ℝ) (x : X) :
    smoothStochasticIntegral a w t x = pathIntegral a (fun t y => w y t.toNNReal) t x := by
  simp only [smoothStochasticIntegral, pathIntegral, hw, mul_zero, sub_zero]

theorem continuous_smoothStochasticIntegral (ha : ∀ x y, ContDiff ℝ 1 fun t => a t x y) {w : X → ℝ≥0 → ℝ} (hw : ∀ y, Continuous (w y)) (x : X) :
    Continuous fun t => smoothStochasticIntegral a w t x := by
  have h1 : Continuous fun (t : ℝ) (y : X) => w y t.toNNReal := continuous_pi fun y => (hw y).comp continuous_real_toNNReal
  exact continuous_finsetSum _ fun y _ => (((ha x y).continuous.mul ((continuous_apply y).comp h1)).sub continuous_const).sub (continuous_primitive (continuous_entry_deriv ha h1 x y) 0)

end Phi44Eps.Proofs.ChainEquation
