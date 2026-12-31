module

public import SigmaModel.Statements.Exp.Prediction
import SigmaModel.Proofs.Obs.Window.Bounds
import Mathlib.Analysis.Matrix.Order

/-!
# Spectral bounds for FailureBound (L1585–L1588)

The scalar window covariance is positive and bounded between scalar matrices.
Tensoring with the identity on the spin coordinates preserves these bounds.
-/

public section

open Matrix
open scoped Matrix

namespace SigmaModel.ExpFailure

noncomputable section

variable {G : Type} [DecidableEq G]

private theorem quadratic_window (A d : G → G → ℝ) (E : Finset G) (r c C : ℝ)
    (hc : 0 ≤ c)
    (h : ∀ f : G → ℝ, let q := (∑ x ∈ E, ∑ y ∈ E,
      f x * windowCov A d E r 0 x y * f y);
      c * ∑ x ∈ E, f x ^ 2 ≤ q ∧ q ≤ C * ∑ x ∈ E, f x ^ 2) :
    let S : Matrix E E ℝ := fun x y => windowCov A d E r 0 x y
    S.PosSemidef ∧ (C • (1 : Matrix E E ℝ) - S).PosSemidef := by
  classical
  intro S
  have hsym : S.IsHermitian := by
    ext i j
    change (windowCov A d E r 0 j i) = windowCov A d E r 0 i j
    simp only [windowCov]; rw [add_comm]
  have hb (z : E → ℝ) :
      0 ≤ z ⬝ᵥ (S *ᵥ z) ∧ z ⬝ᵥ (S *ᵥ z) ≤ C * (z ⬝ᵥ z) := by
    let f : G → ℝ := fun x => if hx : x ∈ E then z ⟨x, hx⟩ else 0
    have hf (x : E) : f x = z x := by simp [f, x.property]
    have hh := h f
    have he : (∑ x ∈ E, f x ^ 2) = z ⬝ᵥ z := by
      rw [Finset.sum_subtype (F := inferInstanceAs (Fintype E)) E (fun _ => Iff.rfl)]
      simp [hf, dotProduct, pow_two]
    have hq : (∑ x ∈ E, ∑ y ∈ E,
        f x * windowCov A d E r 0 x y * f y) = z ⬝ᵥ (S *ᵥ z) := by
      rw [Finset.sum_subtype (F := inferInstanceAs (Fintype E)) E (fun _ => Iff.rfl)]
      simp_rw [Finset.sum_subtype (F := inferInstanceAs (Fintype E)) E (fun _ => Iff.rfl), hf]
      simp only [dotProduct, mulVec, Finset.mul_sum, S, mul_assoc]
    dsimp only at hh
    rw [he, hq] at hh
    exact ⟨(mul_nonneg hc (Finset.sum_nonneg fun i _ => mul_self_nonneg (z i))).trans hh.1, hh.2⟩
  refine ⟨Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hsym, fun z => ?_⟩,
    Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨
      (Matrix.isHermitian_one.smul (IsSelfAdjoint.all C)).sub hsym, fun z => ?_⟩⟩
  · simpa only [star_trivial] using (hb z).1
  · simpa only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, sub_nonneg] using (hb z).2

/-- Covariance in site and spin coordinates. -/
theorem tensor_window (A d : G → G → ℝ) (E : Finset G) (r c C : ℝ) (n : ℕ)
    (hc : 0 ≤ c)
    (h : ∀ f : G → ℝ, let q := (∑ x ∈ E, ∑ y ∈ E,
      f x * windowCov A d E r 0 x y * f y);
      c * ∑ x ∈ E, f x ^ 2 ≤ q ∧ q ≤ C * ∑ x ∈ E, f x ^ 2) :
    let S := Matrix.kronecker (fun x y : E => windowCov A d E r 0 x y)
      (1 : Matrix (Fin n) (Fin n) ℝ)
    S.PosSemidef ∧ (∀ z, z ⬝ᵥ (S *ᵥ z) ≤ C * (z ⬝ᵥ z)) ∧ ∀ i, S i i ≤ C := by
  classical
  intro S
  let T : Matrix E E ℝ := fun x y => windowCov A d E r 0 x y
  obtain ⟨hT, hTc⟩ := quadratic_window A d E r c C hc h
  have hS : S.PosSemidef := hT.kronecker Matrix.PosSemidef.one
  have hSc := hTc.kronecker (Matrix.PosSemidef.one :
    (1 : Matrix (Fin n) (Fin n) ℝ).PosSemidef)
  have he : Matrix.kronecker (C • (1 : Matrix E E ℝ) - T)
      (1 : Matrix (Fin n) (Fin n) ℝ) = C • (1 : Matrix (E × Fin n) (E × Fin n) ℝ) - S := by
    ext ⟨i, a⟩ ⟨j, b⟩
    change (C • (1 : Matrix E E ℝ) - T) i j * (1 : Matrix (Fin n) (Fin n) ℝ) a b =
      (C • (1 : Matrix (E × Fin n) (E × Fin n) ℝ)) (i, a) (j, b) -
        T i j * (1 : Matrix (Fin n) (Fin n) ℝ) a b
    by_cases hij : i = j <;> by_cases hab : a = b <;>
      simp [Matrix.one_apply, hij, hab]
  change (Matrix.kronecker (C • (1 : Matrix E E ℝ) - T)
    (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef at hSc
  rw [he] at hSc
  refine ⟨hS, fun z => ?_, fun i => ?_⟩
  · simpa only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, sub_nonneg] using hSc.dotProduct_mulVec_nonneg z
  · have hi := hSc.diag_nonneg (i := i)
    simpa [sub_nonneg] using hi

end

end SigmaModel.ExpFailure


