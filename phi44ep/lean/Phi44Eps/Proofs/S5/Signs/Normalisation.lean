module

public import Phi44Eps.Statements.S5.Currents
import Phi44Eps.Proofs.S5.Signs.SignSum

/-!
# The Ising model in normal form

Paper `paper/phi44eps.tex`, lines 756 and 772. The diagonal of `J` multiplies every weight by the constant `exp(½ b ∑_x J(x,x))`, because `φ(x)² = b`, and the
normalisation removes it. The field `√b σ` has the same exponent for `(J, h)` as the signs `σ` for `(bJ, √b h)`.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs

open Signs

variable {X : Type*} [Fintype X]

/-- If `J'` and `J` agree off the diagonal, then their exponents differ by a constant on the fields with `φ(x)² = b`. -/
private theorem ferroExponent_diagonal {b : ℝ} (hb : 0 ≤ b) {J J' : Matrix X X ℝ} (hJ : ∀ x y, x ≠ y → J' x y = J x y) (h : X → ℝ)
    (s : X → ℤˣ) :
    ferroExponent J' h (signField b s) = (∑ x, (J' x x - J x x) * b) / 2 + ferroExponent J h (signField b s) := by
  classical
  have key : ∑ x, ∑ y, J' x y * signField b s x * signField b s y =
      ∑ x, (J' x x - J x x) * b + ∑ x, ∑ y, J x y * signField b s x * signField b s y := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← sub_eq_iff_eq_add, ← Finset.sum_sub_distrib, Finset.sum_eq_single x]
    · rw [mul_assoc, mul_assoc, signField_mul_self hb, sub_mul]
    · intro y _ hy
      rw [hJ x y hy.symm, sub_self]
    · exact fun hx => absurd (Finset.mem_univ x) hx
  rw [ferroExponent, ferroExponent, key]
  ring

private theorem ferroLaw_diagonal {b : ℝ} (hb : 0 ≤ b) {J J' : Matrix X X ℝ} (hJ : ∀ x y, x ≠ y → J' x y = J x y) (h : X → ℝ) :
    ferroLaw ⊤ b J' h = ferroLaw ⊤ b J h := by
  classical
  have hw (s : X → ℤˣ) : signWeight b J' h s = Real.exp ((∑ x, (J' x x - J x x) * b) / 2) * signWeight b J h s := by
    rw [signWeight, ferroExponent_diagonal hb hJ, Real.exp_add, signWeight]
  rw [ferroLaw_top, ferroLaw_top]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [hw]
  rw [← Finset.mul_sum, mul_div_mul_left _ _ (Real.exp_pos _).ne']

private theorem ferroExponent_scale {b : ℝ} (hb : 0 ≤ b) (J : Matrix X X ℝ) (h : X → ℝ) (s : X → ℤˣ) :
    ferroExponent (b • J) (√b • h) (signField 1 s) = ferroExponent J h (signField b s) := by
  simp only [ferroExponent, signField_apply, Real.sqrt_one, one_mul, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
  congr 2
  · refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    nth_rewrite 1 [← Real.mul_self_sqrt hb]
    ring
  · funext x
    ring

private theorem ferroLaw_scale {b : ℝ} (hb : 0 ≤ b) (J : Matrix X X ℝ) (h : X → ℝ) :
    ferroLaw ⊤ b J h = (ferroLaw ⊤ 1 (b • J) (√b • h)).map fun σ x => √b * σ x := by
  classical
  have hm : Measurable fun (σ : X → ℝ) x => √b * σ x := by fun_prop
  have hw (s : X → ℤˣ) : signWeight 1 (b • J) (√b • h) s = signWeight b J h s := by
    rw [signWeight, ferroExponent_scale hb, signWeight]
  have hf (s : X → ℤˣ) : (fun x => √b * signField 1 s x) = signField b s := by
    funext x
    rw [signField_one_apply, signField_apply]
  rw [ferroLaw_top, ferroLaw_top, ← Measure.mapₗ_apply_of_measurable hm, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Measure.mapₗ_apply_of_measurable hm, Measure.map_smul, Measure.map_dirac' hm, hf]
  · simp only [hw]
  · exact hm.aemeasurable

/-- The normal form of the Ising model (lines 756, 772). -/
theorem isingNormalisation : Phi44Eps.IsingNormalisation.Stmt := fun _ _ _ hb J h =>
  ⟨fun _ hJ => ferroLaw_diagonal hb.le hJ h, ferroLaw_scale hb.le J h⟩

end Phi44Eps.Proofs
