module

public import Phi44.Statements.S8a.Reference
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Totals from the constant mode

The derivative of the precision total (paper line 1746) and the mass-derivative
identity give the column sum needed for the quartic profile at line 1748.
-/

open scoped Matrix

namespace Phi44.Proofs.Totals

private theorem mass_total_derivative (τ : ℝ) (hτ : 0 ≤ τ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun u : ℝ => u * (1 + u * τ)⁻¹) (((1 + t * τ)⁻¹) ^ 2) t := by
  have hn : (0 : ℝ) < 1 + t * τ := by positivity
  have hid : HasDerivAt (fun x : ℝ => x) 1 t := hasDerivAt_id t
  have hi := ((hid.mul_const τ).const_add 1).inv hn.ne'
  have H : HasDerivAt (fun u : ℝ => u * (1 + u * τ)⁻¹)
      (1 * (1 + t * τ)⁻¹ + t * (-(1 * τ) / (1 + t * τ) ^ 2)) t := hid.mul hi
  have he : 1 * (1 + t * τ)⁻¹ + t * (-(1 * τ) / (1 + t * τ) ^ 2) =
      ((1 + t * τ)⁻¹) ^ 2 := by
    field_simp [hn.ne']
    ring
  exact he ▸ H

/-- Differentiate the precision total on the full allowed mass interval. -/
public theorem mass_total {b m N : ℕ} [NeZero b] [NeZero N] {ν t : ℝ}
    (ht : t ∈ Set.Ioc (0 : ℝ) 1)
    (htotal : ∀ u ∈ Set.Ioc (0 : ℝ) 1,
      matrixTotal (refCov b m N ν u)⁻¹ = u * (1 + u * tau b m)⁻¹)
    (hd : ∀ y : TorusSite N, DifferentiableAt ℝ (fun u => (refCov b m N ν u)⁻¹ 0 y) t) :
    matrixTotal (refInvDerivT b m N ν t) = ((1 + t * tau b m)⁻¹) ^ 2 := by
  classical
  have hτ : 0 ≤ tau b m := by unfold tau; positivity
  have hD := ((mass_total_derivative _ hτ ht.1).hasDerivWithinAt).congr_of_mem htotal ht
  have hS : HasDerivAt (fun u => matrixTotal (refCov b m N ν u)⁻¹)
      (matrixTotal (refInvDerivT b m N ν t)) t := by
    exact HasDerivAt.fun_sum fun y _ => (hd y).hasDerivAt
  have hunique := uniqueDiffOn_Ioc (0 : ℝ) 1 t ht
  rw [← hS.hasDerivWithinAt.derivWithin hunique, hD.derivWithin hunique]

private theorem fourth_row_sum {ι : Type*} [Fintype ι] {N : ℕ} [NeZero N]
    (J : Matrix ι (TorusSite N) ℝ) {L d : ℝ} (hL : L ≠ 0) (hd : d ≠ 0)
    (hr : ∀ x, ∑ y, J x y = L⁻¹ * d)
    (hs : ∑ y, (L ^ 2)⁻¹ * (Jᵀ * J) 0 y = d ^ 2) :
    tensorTotal (k := 3) (fun ys : Fin 4 → TorusSite N => ∑ x, ∏ i, J x (ys i)) = d ^ 4 := by
  classical
  have hsum : d ^ 2 = (L ^ 2)⁻¹ * ((∑ x, J x 0) * (L⁻¹ * d)) := by
    rw [← hs, ← Finset.mul_sum]
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hr]
    rw [Finset.sum_mul]
  have hcol : ∑ x, J x 0 = L ^ 3 * d := by
    field_simp [hL, hd] at hsum
    rw [← hsum]
    ring
  unfold tensorTotal
  rw [Finset.sum_comm]
  have hp (x : ι) :
      (∑ ys : Fin 3 → TorusSite N, ∏ i, J x (ys i)) = (L⁻¹ * d) ^ 3 := by
    rw [← Fintype.prod_sum (f := fun (_ : Fin 3) y => J x y), hr, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
  have hterm (x : ι) :
      (∑ ys : Fin 3 → TorusSite N, ∏ i : Fin 4, J x (Fin.cons (α := fun _ => TorusSite N) 0 ys i)) =
        J x 0 * (L⁻¹ * d) ^ 3 := by
    rw [← hp x, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ys _
    rw [Fin.prod_univ_succ]
    rfl
  simp_rw [hterm]
  rw [← Finset.sum_mul, hcol]
  field_simp [hL]

/-- A constant row sum and the precision mass-derivative identity fix the quartic total. -/
public theorem quartic_total {b m N : ℕ} [NeZero b] [NeZero N] {ν t : ℝ} (ht : 0 < t)
    (hrow : (condMean b 0 m N ν t *ᵥ fun _ => 1) =
      (fun _ => ((b : ℝ) ^ m)⁻¹ * (1 + tau b m * t)⁻¹))
    (hderiv : ∀ x y : TorusSite N, HasDerivAt (fun u => (refCov b m N ν u)⁻¹ x y)
      ((((b : ℝ) ^ m) ^ 2)⁻¹ * ((condMean b 0 m N ν t)ᵀ * condMean b 0 m N ν t) x y) t)
    (htotal : matrixTotal (refInvDerivT b m N ν t) = ((1 + t * tau b m)⁻¹) ^ 2) :
    tensorTotal (quarticProfile b m N ν t) = ((1 + t * tau b m)⁻¹) ^ 4 := by
  have hL : (0 : ℝ) < (b : ℝ) ^ m := pow_pos (Nat.cast_pos.mpr (NeZero.pos b)) m
  have hτ : 0 ≤ tau b m := by unfold tau; positivity
  have hd : 0 < (1 + t * tau b m)⁻¹ := by positivity
  refine fourth_row_sum (condMean b 0 m N ν t) hL.ne' hd.ne' (fun x => ?_) ?_
  · simpa only [Matrix.mulVec, dotProduct, mul_one, mul_comm (tau b m) t] using congrFun hrow x
  · rw [← htotal, matrixTotal]
    exact Finset.sum_congr rfl fun y _ => (hderiv 0 y).deriv.symm

end Phi44.Proofs.Totals
