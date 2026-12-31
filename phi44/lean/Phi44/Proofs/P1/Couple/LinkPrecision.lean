module

public import Phi44.Defs.S7.Torus
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-! Form bounds on the link precision imply the uniform covariance
bound in `e.score`, paper lines 3312 and 3320. -/

namespace Phi44.Proofs

open Matrix

private theorem dotProduct_square_nonneg {X : Type*} [Fintype X] (x : X → ℝ) :
    0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun _ _ => mul_self_nonneg _

/-- A positive definite precision bounded below by (c I) has covariance
bounded above by (c^{-1} I). -/
public theorem coupling_inverse_form_le {X : Type*} [Fintype X] [DecidableEq X]
    (P : Matrix X X ℝ) (hP : P.PosDef) {c : ℝ} (hc : 0 < c)
    (h : FormLE (c • (1 : Matrix X X ℝ)) P) :
    FormLE P⁻¹ (c⁻¹ • (1 : Matrix X X ℝ)) := by
  intro v
  let u := P⁻¹ *ᵥ v
  have he : P *ᵥ u = v := by
    rw [show u = P⁻¹ *ᵥ v from rfl, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det P).mp hP.isUnit), Matrix.one_mulVec]
  have hco := h u
  rw [he, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul] at hco
  have hn := dotProduct_square_nonneg (v - c • u)
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_smul, smul_dotProduct,
    smul_dotProduct, dotProduct_smul, dotProduct_comm u v] at hn
  simp only [smul_eq_mul] at hn
  have hh : c * (v ⬝ᵥ u) ≤ v ⬝ᵥ v := by
    have hh := mul_le_mul_of_nonneg_left hco hc.le
    rw [dotProduct_comm u v] at hh
    nlinarith only [hn, hh]
  rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  change v ⬝ᵥ u ≤ c⁻¹ * (v ⬝ᵥ v)
  rw [← div_eq_inv_mul]
  exact (le_div_iff₀ hc).2 (by simpa only [mul_comm] using hh)

/-- A form perturbation bounded by (arepsilon I) preserves the
lower precision bound when (arepsilon le c/2). -/
public theorem coupling_precision_small_perturbation {X : Type*} [Fintype X] [DecidableEq X]
    (P R : Matrix X X ℝ) {c ε : ℝ} (hε : ε ≤ c / 2)
    (hR : FormLE (c • (1 : Matrix X X ℝ)) R)
    (hPR : FormLE (R - ε • (1 : Matrix X X ℝ)) P) :
    FormLE ((c / 2) • (1 : Matrix X X ℝ)) P := by
  intro v
  have hv := dotProduct_square_nonneg v
  have h₁ := hR v
  have h₂ := hPR v
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul] at h₁ h₂ ⊢
  nlinarith only [h₁, h₂, mul_le_mul_of_nonneg_right hε hv]

end Phi44.Proofs
