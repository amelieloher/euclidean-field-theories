module

public import Phi44Eps.Proofs.S19.Gauss.Quadratic
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.Holder

/-!
# A quadratic polynomial of two random fields that are close in `L⁴`

Paper `paper/phi44eps.tex`, line 8400: "`E|Y - Ỹ|²` is at most …, by the inequality of Hölder". The coefficients of the polynomial are arbitrary.
-/

public section

open Finset MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.GaussReduction

variable {X Ω : Type*} [Fintype X] [MeasurableSpace Ω] {P : Measure Ω}

instance holderTriple_four_four_two : ENNReal.HolderTriple 4 4 2 := ⟨by
  have h : (4 : ℝ≥0∞) = 2 * 2 := by norm_num
  have h2 : (2 : ℝ≥0∞)⁻¹ * 2⁻¹ + 2⁻¹ * 2⁻¹ = 2⁻¹ := by rw [← mul_add, ENNReal.inv_two_add_inv_two, mul_one]
  rwa [h, ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)]⟩

private theorem eLpNorm_mul_le {f g : Ω → ℝ} (hf : AEStronglyMeasurable f P) (hg : AEStronglyMeasurable g P) {a b : ℝ} (ha : 0 ≤ a) (h1 : eLpNorm f 4 P ≤ ENNReal.ofReal a) (h2 : eLpNorm g 4 P ≤ ENNReal.ofReal b) :
    eLpNorm (fun ω => f ω * g ω) 2 P ≤ ENNReal.ofReal (a * b) := by
  rw [ENNReal.ofReal_mul ha]
  exact (eLpNorm_smul_le_mul_eLpNorm (p := 4) (q := 4) (r := 2) hf hg).trans (mul_le_mul' h1 h2)

/-- A quadratic polynomial of a field in `L⁴` is in `L²`. -/
theorem memLp_quad (c : X → X → ℝ) {Z : Ω → X → ℝ} (hZ : ∀ z, MemLp (fun ω => Z ω z) 4 P) : MemLp (fun ω => quad c (Z ω)) 2 P := by
  unfold quad
  exact memLp_finsetSum _ fun z _ => memLp_finsetSum _ fun z' _ => ((hZ z).mul (hZ z') (r := 2)).const_mul (c z z')

theorem eLpNorm_quad_sub_le (c : X → X → ℝ) {Z Z' : Ω → X → ℝ} (hZ : ∀ z, AEStronglyMeasurable (fun ω => Z ω z) P) (hZ' : ∀ z, AEStronglyMeasurable (fun ω => Z' ω z) P)
    {L δ : X → ℝ} (hL : ∀ z, 0 ≤ L z) (hδ : ∀ z, 0 ≤ δ z) (h1 : ∀ z, eLpNorm (fun ω => Z ω z) 4 P ≤ ENNReal.ofReal (L z)) (h2 : ∀ z, eLpNorm (fun ω => Z' ω z) 4 P ≤ ENNReal.ofReal (L z))
    (h3 : ∀ z, eLpNorm (fun ω => Z ω z - Z' ω z) 4 P ≤ ENNReal.ofReal (δ z)) :
    eLpNorm (fun ω => quad c (Z ω) - quad c (Z' ω)) 2 P ≤ ENNReal.ofReal (∑ z, ∑ z', |c z z'| * (δ z * L z' + L z * δ z')) := by
  have e : (fun ω => quad c (Z ω) - quad c (Z' ω)) = ∑ z, ∑ z', c z z' • ((fun ω => (Z ω z - Z' ω z) * Z ω z') + fun ω => Z' ω z * (Z ω z' - Z' ω z')) := by
    funext ω
    simp only [quad, Finset.sum_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, ← sum_sub_distrib]
    exact sum_congr rfl fun z _ => sum_congr rfl fun z' _ => by ring
  have hpos (z z' : X) : 0 ≤ δ z * L z' + L z * δ z' := add_nonneg (mul_nonneg (hδ z) (hL z')) (mul_nonneg (hL z) (hδ z'))
  have hterm (z z' : X) : eLpNorm (c z z' • ((fun ω => (Z ω z - Z' ω z) * Z ω z') + fun ω => Z' ω z * (Z ω z' - Z' ω z'))) 2 P ≤ ENNReal.ofReal (|c z z'| * (δ z * L z' + L z * δ z')) := by
    rw [eLpNorm_const_smul, ENNReal.ofReal_mul (abs_nonneg _), Real.enorm_eq_ofReal_abs, ENNReal.ofReal_add (mul_nonneg (hδ z) (hL z')) (mul_nonneg (hL z) (hδ z'))]
    refine mul_le_mul' le_rfl ((eLpNorm_add_le one_le_two).trans (add_le_add ?_ ?_))
    · exact eLpNorm_mul_le ((hZ z).sub (hZ' z)) (hZ z') (hδ z) (h3 z) (h1 z')
    · exact eLpNorm_mul_le (hZ' z) ((hZ z').sub (hZ' z')) (hL z) (h2 z) (h3 z')
  rw [e, ENNReal.ofReal_sum_of_nonneg fun z _ => sum_nonneg fun z' _ => mul_nonneg (abs_nonneg _) (hpos z z')]
  refine (eLpNorm_sum_le one_le_two).trans (sum_le_sum fun z _ => ?_)
  rw [ENNReal.ofReal_sum_of_nonneg fun z' _ => mul_nonneg (abs_nonneg _) (hpos z z')]
  exact (eLpNorm_sum_le one_le_two).trans (sum_le_sum fun z' _ => hterm z z')

end Phi44Eps.Proofs.GaussReduction
