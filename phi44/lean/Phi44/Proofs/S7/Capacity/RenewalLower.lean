module

public import Phi44.Proofs.S7.Capacity.Compensated
public import Phi44.Proofs.S7.Capacity.ExtensionConstant
public import Phi44.Proofs.S7.Capacity.OscillationGeometry
import Phi44.Proofs.S7.Capacity.Matrix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Absorption in the lower curvature renewal

Paper lines 1154–1158. Combine the compensated capacity lower bound,
the slab estimate for the weighted difference cost, and the Schur
minimum. This is the step that fixes the ratio of the two small
curvature parameters.
-/

open Matrix Finset
open scoped Matrix

namespace Phi44.Proofs

/-- After taking the Schur minimum, the mass and weighted Laplacian
terms have the coefficients of the lower renewal bound. -/
public theorem capacity_absorb_renewal_lower_of (hSq : CompletingSquare.Stmt)
    {b N : ℕ} [NeZero b] [NeZero N] {ϱ a δ κ c L C Λ : ℝ}
    (hδ : 0 < δ) (hκ : 0 ≤ κ) (hc : 0 < c) (hc' : c ≤ 1 / 2)
    (hδc : δ ≤ 8 * c) (hδL : δ * L ≤ c) (hC : 0 < C) (hκC : κ ≤ 1 / (16 * C))
    (hra : ϱ ≤ a)
    (S D : Matrix (TorusSite (b * N)) (TorusSite (b * N)) ℝ) (w : TorusField (b * N))
    (hD : CurvatureBounds (κ * δ) δ Λ ϱ D w) (hw : IsWeight w)
    (hW : ∀ y, 0 ≤ capacityWeight b ϱ δ D w y)
    (hΘ : (S + (blockAvg b N)ᵀ * blockAvg b N).PosDef)
    (hΘD : (S + (blockAvg b N)ᵀ * blockAvg b N + D).PosDef)
    (hΘq : ∀ z, (2 * c) * coerciveEnergy b z ≤ z ⬝ᵥ ((S + (blockAvg b N)ᵀ * blockAvg b N) *ᵥ z)) :
    let Q := -laplacian (b * N) + ((b : ℝ) ^ 2)⁻¹ • (1 : Matrix (TorusSite (b * N)) (TorusSite (b * N)) ℝ)
    let P := D - δ • weightedLaplacian ϱ w
    let W := capacityWeight b ϱ δ D w
    let J := capacityExtensionMatrix S
    let O (h : TorusField N) := ∑ y, W y * capacityOscillation a h y ^ 2
    (∀ (h : TorusField N) (u : TorusField (b * N)),
      (∑ y, W y * h y ^ 2) ≤ C * (capacityTrialEnergy Q P (J *ᵥ h) u + O h)) →
    (∀ (h : TorusField N) (u : TorusField (b * N)),
      capacityP ϱ w u ≤ (κ / 2) * (∑ x, w x * u x ^ 2) +
        L * coerciveEnergy b (u - J *ᵥ h) + (1 / 8) * O h) →
    FormLE ((2 * (κ * δ)) • Matrix.diagonal W + (δ / 2) • weightedLaplacian ϱ W)
      (renewedCurvature b S D) := by
  intro Q P W J O hcap hslab h
  let Θ := S + (blockAvg b N)ᵀ * blockAvg b N
  let z := J *ᵥ h
  let u := columnMatrix b S D *ᵥ h
  let T := ∑ y, W y * h y ^ 2
  let G := coerciveEnergy b (u - z)
  let E := u ⬝ᵥ (P *ᵥ u)
  have hu : (h ⬝ᵥ (renewedCurvature b S D *ᵥ h)) =
      u ⬝ᵥ (D *ᵥ u) + (u - z) ⬝ᵥ (Θ *ᵥ (u - z)) := by
    have hz : z = Θ⁻¹ *ᵥ ((blockAvg b N)ᵀ *ᵥ h) := by
      change ((Θ⁻¹ * (blockAvg b N)ᵀ) *ᵥ h) = _
      rw [mulVec_mulVec]
    have hh := (capacity_schur_minimum_of hSq hΘ hΘD h).2
    change _ = u ⬝ᵥ (D *ᵥ u) + (u - Θ⁻¹ *ᵥ ((blockAvg b N)ᵀ *ᵥ h)) ⬝ᵥ
      (Θ *ᵥ (u - Θ⁻¹ *ᵥ ((blockAvg b N)ᵀ *ᵥ h))) at hh
    rwa [← hz] at hh
  have hEu : (κ * δ) * (∑ x, w x * u x ^ 2) ≤ E := capacity_compensated_form_lower hD u
  have hE : 0 ≤ E :=
    (mul_nonneg (mul_nonneg hκ hδ.le) (sum_nonneg fun x _ => mul_nonneg (hw x).1 (sq_nonneg _))).trans hEu
  have hG : 0 ≤ G := coercive_energy_nonneg b (u - z)
  have hT : 0 ≤ T := sum_nonneg fun y _ => mul_nonneg (hW y) (sq_nonneg _)
  have hO : 0 ≤ O h := sum_nonneg fun y _ => mul_nonneg (hW y) (sq_nonneg _)
  have hP : capacityP ϱ w u = -(u ⬝ᵥ (weightedLaplacian ϱ w *ᵥ u)) := by
    exact capacity_P_eq ϱ w u
  have hDu : u ⬝ᵥ (D *ᵥ u) = E - δ * capacityP ϱ w u := by
    simp only [E, P, hP, Matrix.sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul,
      smul_eq_mul]
    ring
  have hcut : (1 / 2) * E + c * G - (δ / 8) * O h ≤ h ⬝ᵥ (renewedCurvature b S D *ᵥ h) := by
    rw [hu, hDu]
    have h₁ := mul_le_mul_of_nonneg_left (hslab h u) hδ.le
    have h₂ := mul_le_mul_of_nonneg_right hδL hG
    have h₃ : (2 * c) * G ≤ (u - z) ⬝ᵥ (Θ *ᵥ (u - z)) := hΘq (u - z)
    change δ * capacityP ϱ w u ≤ δ * ((κ / 2) * (∑ x, w x * u x ^ 2) + L * G + (1 / 8) * O h) at h₁
    linarith only [h₁, h₂, h₃, hEu]
  have hcap' : T ≤ C * (E + G + O h) := hcap h u
  have hbase : c / C * T - c * O h ≤ (1 / 2) * E + c * G := by
    have hh' : T / C ≤ E + G + O h := by
      rw [div_le_iff₀ hC, mul_comm]
      exact hcap'
    rw [show c / C * T = c * (T / C) by ring]
    linarith only [mul_le_mul_of_nonneg_left hh' hc.le, mul_le_mul_of_nonneg_right hc' hE]
  have hscale : 0 ≤ δ / (8 * c) ∧ δ / (8 * c) ≤ 1 :=
    ⟨by positivity, (div_le_one (by positivity)).mpr hδc⟩
  have hnon : 0 ≤ (1 / 2) * E + c * G := by positivity
  have hrenew : δ / (8 * C) * T - (δ / 4) * O h ≤ h ⬝ᵥ (renewedCurvature b S D *ᵥ h) := by
    have hh := (mul_le_mul_of_nonneg_left hbase hscale.1).trans (mul_le_of_le_one_left hnon hscale.2)
    have hCancel₁ : δ / (8 * c) * (c / C) = δ / (8 * C) := by
      field_simp [hc.ne', hC.ne']
    have hCancel₂ : δ / (8 * c) * c = δ / 8 := by field_simp [hc.ne']
    rw [mul_sub, ← mul_assoc, ← mul_assoc, hCancel₁, hCancel₂] at hh
    linarith only [hcut, hh]
  have hOW : O h ≤ -(h ⬝ᵥ (weightedLaplacian ϱ W *ᵥ h)) := by
    rw [← capacity_P_eq]
    unfold O capacityP
    simp only [capacity_oscillation_sq, mul_sum]
    refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
    rw [← neg_sub (h x) (h y), neg_sq]
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (hW x)) (sq_nonneg _)
    exact mul_le_mul_of_nonneg_right (neg_le_neg hra) (Real.sqrt_nonneg _ : 0 ≤ torusDist x y)
  have hκ' : (2 * (κ * δ)) ≤ δ / (8 * C) := by
    have hh := mul_le_mul_of_nonneg_right hκC (show 0 ≤ 2 * δ by positivity)
    have he : (1 / (16 * C)) * (2 * δ) = δ / (8 * C) := by ring
    rw [he] at hh
    linarith only [hh]
  have hdiag : (h ⬝ᵥ (Matrix.diagonal W *ᵥ h)) = T := coercive_qdiag W h
  simp only [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, hdiag]
  have hOW₀ : 0 ≤ -(h ⬝ᵥ (weightedLaplacian ϱ W *ᵥ h)) := hO.trans hOW
  linarith only [hrenew, mul_le_mul_of_nonneg_right hκ' hT,
    mul_le_mul_of_nonneg_left hOW (show 0 ≤ δ / 4 by positivity),
    mul_nonneg (show 0 ≤ δ / 4 by positivity) hOW₀]

end Phi44.Proofs
