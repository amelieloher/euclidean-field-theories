module

public import Phi44.Statements.S1011.OneLink
public import Phi44.Defs.S7.FirstEnergy

/-! Completing the square for the first observation in paper line 3291. -/

namespace Phi44.Proofs

open Matrix MeasureTheory

private theorem gradient_form {L : ℕ} [NeZero L] (s : TorusField L) :
    s ⬝ᵥ (-laplacian L *ᵥ s) = ∑ x, ∑ k, torusGrad L s x k ^ 2 := by
  have hdir (a : TorusSite L) :
      ∑ x, s x * (2 * s x - s (x + a) - s (x - a)) = ∑ x, (s (x + a) - s x) ^ 2 := by
    have hsq : ∑ x, s (x + a) ^ 2 = ∑ x, s x ^ 2 :=
      Equiv.sum_comp (Equiv.addRight a) (fun x => s x ^ 2)
    have hcross : ∑ x, s x * s (x - a) = ∑ x, s x * s (x + a) := by
      calc
        _ = ∑ x, s (x + a) * s (x + a - a) :=
          (Equiv.sum_comp (Equiv.addRight a) (fun x => s x * s (x - a))).symm
        _ = _ := by simp only [add_sub_cancel_right, mul_comm (s (_ + a))]
    have h₁ (x : TorusSite L) : s x * (2 * s x - s (x + a) - s (x - a)) =
        2 * s x ^ 2 - s x * s (x + a) - s x * s (x - a) := by ring
    have h₂ (x : TorusSite L) :
        (s (x + a) - s x) ^ 2 = s (x + a) ^ 2 + s x ^ 2 - 2 * (s x * s (x + a)) := by ring
    simp_rw [h₁, h₂, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hsq, hcross]
    ring
  simp only [dotProduct, neg_mulVec, Pi.neg_apply, laplacian_mulVec_apply, torusGrad]
  simp_rw [← Finset.sum_neg_distrib, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun x k => (s (x + unitSite k) - s x) ^ 2)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← hdir]
  exact Finset.sum_congr rfl fun x _ => by ring

private theorem gibbsLaw_shift {X : Type*} [Fintype X] (H : (X → ℝ) → ℝ) (c : ℝ) :
    gibbsLaw (fun x => H x + c) = gibbsLaw H := by
  unfold gibbsLaw Measure.tilted
  congr 1
  funext x
  simp only [neg_add, Real.exp_add]
  rw [integral_mul_const, mul_div_mul_right _ _ (Real.exp_pos _).ne']

/-- The nonstandard first observation, with smoothing (B) and covariance
(B/64), uses precision (C^{-1}+64B) and mean (64Sigma y). Its link
law is the first posterior of the spin field. -/
public theorem coupling_first_link_energy {N : ℕ} [NeZero N] (mass g : ℝ)
    (C S : Matrix (TorusSite N) (TorusSite N) ℝ)
    (hS : (S⁻¹)ᵀ = S⁻¹) (hprec : S⁻¹ = C⁻¹ + (64 : ℝ) • smoothing N)
    (y a : TorusField N) (ha : S⁻¹ *ᵥ a = (64 : ℝ) • y) :
    let V := fun x => gibbsEnergy N mass g x - 1 / 2 * (x ⬝ᵥ (C⁻¹ *ᵥ x))
    let W := fun x : TorusField N =>
      ∑ i, (32 * (x i - y i) ^ 2 + mass / 2 * x i ^ 2 + g / 4 * x i ^ 4)
    linkLaw S V a = firstPosterior N mass g y ∧
      (HasGibbsDensity (fun x => 1 / 2 * ((x - a) ⬝ᵥ (S⁻¹ *ᵥ (x - a))) + V x) ↔
        HasGibbsDensity W) := by
  intro V W
  let k := 1 / 2 * (a ⬝ᵥ (S⁻¹ *ᵥ a)) - 32 * (y ⬝ᵥ y)
  have he (x : TorusField N) :
      1 / 2 * ((x - a) ⬝ᵥ (S⁻¹ *ᵥ (x - a))) + V x = W x + k := by
    have hadj : a ⬝ᵥ (S⁻¹ *ᵥ x) = x ⬝ᵥ (S⁻¹ *ᵥ a) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hS, dotProduct_comm]
    have hcenter : (x - a) ⬝ᵥ (S⁻¹ *ᵥ (x - a)) =
        x ⬝ᵥ (S⁻¹ *ᵥ x) - 2 * (x ⬝ᵥ (S⁻¹ *ᵥ a)) + a ⬝ᵥ (S⁻¹ *ᵥ a) := by
      rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hadj]
      ring
    have hb : (64 : ℝ) • smoothing N = (64 : ℝ) • 1 + laplacian N := by
      rw [smoothing, smul_add, smul_smul, mul_inv_cancel₀ (by norm_num : (64 : ℝ) ≠ 0), one_smul]
    have hdir : ∑ i, ∑ j, torusGrad N x i j ^ 2 = -(x ⬝ᵥ (laplacian N *ᵥ x)) := by
      rw [← gradient_form, Matrix.neg_mulVec, dotProduct_neg]
    have hsq : ∑ i, (x i - y i) ^ 2 = (x ⬝ᵥ x) - 2 * (x ⬝ᵥ y) + y ⬝ᵥ y := by
      simp only [dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hcenter, ha]
    unfold V W k gibbsEnergy
    rw [ha]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hdir, hsq, hprec, hb]
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul]
    ring
  have hW : gibbsLaw W = firstPosterior N mass g y := by
    unfold gibbsLaw firstPosterior W
    congr 1
    funext x
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  refine ⟨?_, ?_⟩
  · simp only [linkLaw, he, gibbsLaw_shift, hW]
  · simp only [he, hasGibbsDensity_iff_integrable, neg_add, Real.exp_add]
    exact ⟨fun h => by
      have hh := h.mul_const (Real.exp (-k))⁻¹
      simpa only [mul_assoc, mul_inv_cancel₀ (Real.exp_pos _).ne', mul_one] using hh,
      fun h => h.mul_const _⟩

end Phi44.Proofs
