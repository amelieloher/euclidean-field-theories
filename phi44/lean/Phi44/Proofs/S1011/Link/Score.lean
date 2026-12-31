module

public import Phi44.Statements.S1011.OneLink
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Directional force bound

The covariance square root turns the form bound into a Euclidean norm bound.
Applying it twice controls the test direction of the preconditioned force.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal Matrix MatrixOrder

namespace Phi44.Proofs.Link

variable {X : Type*} [Fintype X] [DecidableEq X]

private theorem transpose_sqrt_eq (S : Matrix X X ℝ) :
    (CFC.sqrt S)ᵀ = CFC.sqrt S := by
  have hh := (CFC.sqrt_nonneg S).isSelfAdjoint
  simpa only [IsSelfAdjoint, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hh

/-- The covariance form bound controls the Euclidean norm of its action on a test vector. -/
theorem sum_sq_mulVec_le {S : Matrix X X ℝ} (hS : S.PosSemidef) {c : ℝ} (hc : 0 ≤ c)
    (hform : FormLE S (c • (1 : Matrix X X ℝ))) (v : X → ℝ) :
    ∑ i, (S *ᵥ v) i ^ 2 ≤ c ^ 2 * ∑ i, v i ^ 2 := by
  let L := CFC.sqrt S
  have hL : L * L = S := CFC.sqrt_mul_sqrt_self S hS.nonneg
  have hT : Lᵀ = L := transpose_sqrt_eq S
  have hroot (w : X → ℝ) : ∑ i, (L *ᵥ w) i ^ 2 ≤ c * ∑ i, w i ^ 2 := by
    have h := hform w
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul] at h
    simpa only [dotProduct, pow_two] using
      (calc
        (L *ᵥ w) ⬝ᵥ (L *ᵥ w) = w ⬝ᵥ (Lᵀ *ᵥ (L *ᵥ w)) :=
          (Matrix.dotProduct_transpose_mulVec L w (L *ᵥ w)).symm
        _ = w ⬝ᵥ (S *ᵥ w) := by rw [hT, Matrix.mulVec_mulVec, hL]
        _ ≤ c * (w ⬝ᵥ w) := h)
  calc
    _ = ∑ i, (L *ᵥ (L *ᵥ v)) i ^ 2 := by rw [Matrix.mulVec_mulVec, hL]
    _ ≤ c * ∑ i, (L *ᵥ v) i ^ 2 := hroot _
    _ ≤ c * (c * ∑ i, v i ^ 2) := mul_le_mul_of_nonneg_left (hroot _) hc
    _ = _ := by ring

omit [DecidableEq X] in
/-- Scaling a unit test vector controls the score in an arbitrary direction.
The zero direction is handled even when the state space has dimension zero. -/
theorem score_direction_le {A : Type*} [MeasurableSpace A] (μ : Measure A)
    {g : A → X → ℝ} (hg : Measurable g) (w : X → ℝ) :
    (∫⁻ a, ENNReal.ofReal ((w ⬝ᵥ g a) ^ 2) ∂μ) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (Real.sqrt (∑ i, w i ^ 2)) *
        (⨆ (u : X → ℝ) (_ : ∑ i, u i ^ 2 = 1),
          (∫⁻ a, ENNReal.ofReal ((u ⬝ᵥ g a) ^ 2) ∂μ) ^ (1 / 2 : ℝ)) := by
  let n := Real.sqrt (∑ i, w i ^ 2)
  have hn : 0 ≤ n := Real.sqrt_nonneg _
  have hn2 : n ^ 2 = ∑ i, w i ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  by_cases h : n = 0
  · have hw (i : X) : w i = 0 := by
      have hh := Finset.single_le_sum (f := fun i => w i ^ 2)
        (fun i _ => sq_nonneg (w i)) (Finset.mem_univ i)
      rw [← hn2, h] at hh
      nlinarith
    have hz : w = 0 := funext hw
    simp [hz]
  let u := n⁻¹ • w
  have hw : w = n • u := by rw [show u = n⁻¹ • w from rfl, smul_smul, mul_inv_cancel₀ h, one_smul]
  have hu : ∑ i, u i ^ 2 = 1 := by
    change ∑ i, (n⁻¹ * w i) ^ 2 = 1
    simp_rw [mul_pow, ← Finset.mul_sum, ← hn2, ← mul_pow, inv_mul_cancel₀ h, one_pow]
  have hm : Measurable (fun a => ENNReal.ofReal ((u ⬝ᵥ g a) ^ 2)) := by
    unfold dotProduct
    fun_prop
  have hp : (ENNReal.ofReal (n ^ 2)) ^ (1 / 2 : ℝ) = ENNReal.ofReal n := by
    calc
      _ = ENNReal.ofReal ((n ^ 2) ^ (1 / 2 : ℝ)) :=
        ENNReal.ofReal_rpow_of_nonneg (sq_nonneg n) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      _ = _ := by rw [← Real.sqrt_eq_rpow, Real.sqrt_sq hn]
  calc
    _ = (ENNReal.ofReal (n ^ 2) * ∫⁻ a, ENNReal.ofReal ((u ⬝ᵥ g a) ^ 2) ∂μ) ^
          (1 / 2 : ℝ) := by
        rw [← lintegral_const_mul _ hm]
        congr 1
        apply lintegral_congr
        intro a
        rw [hw, smul_dotProduct, smul_eq_mul, mul_pow, ENNReal.ofReal_mul (sq_nonneg n)]
    _ = ENNReal.ofReal n * (∫⁻ a, ENNReal.ofReal ((u ⬝ᵥ g a) ^ 2) ∂μ) ^ (1 / 2 : ℝ) := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), hp]
    _ ≤ _ := by
      gcongr
      exact le_iSup_of_le u (le_iSup
        (fun _ : ∑ i, u i ^ 2 = 1 =>
          (∫⁻ a, ENNReal.ofReal ((u ⬝ᵥ g a) ^ 2) ∂μ) ^ (1 / 2 : ℝ)) hu)

end Phi44.Proofs.Link
