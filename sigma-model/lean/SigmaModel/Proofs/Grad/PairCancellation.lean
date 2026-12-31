module

public import SigmaModel.Statements.Grad.Metric
public import SigmaModel.Statements.Grad.Velocity

/-!
# u.grad.pairCancellation (P2:L3207–3213, L3274–3275, L3396)
Signed polarization and the mass inequality of the diagonal correction.
-/

@[expose] public section

open SigmaModel.Compact SigmaModel.Grad

namespace SigmaModel

noncomputable section

/-- Signed polarization of a symmetric bilinear form. -/
theorem GradPairPolarization.proof : GradPairPolarization.Stmt := by
  intro Y E _ _ _ B hB p p' hp hp' V
  have key : ∀ r r' : Y → ℝ, (∑ Y, r Y) = 1 → (∑ Y, r' Y) = 1 →
      (∑ Y, ∑ Z, r Y * r' Z * B (V Y - V Z) (V Y - V Z)) =
        (∑ Y, r Y * B (V Y) (V Y)) + (∑ Z, r' Z * B (V Z) (V Z)) -
          2 * B (∑ Y, r Y • V Y) (∑ Z, r' Z • V Z) := by
    intro r r' hr hr'
    have h1 : ∀ Y Z, r Y * r' Z * B (V Y - V Z) (V Y - V Z) =
        r' Z * (r Y * B (V Y) (V Y)) + r Y * (r' Z * B (V Z) (V Z)) -
          2 * (r Y * (r' Z * B (V Y) (V Z))) := by
      intro Y Z
      simp only [map_sub, LinearMap.sub_apply]
      rw [hB (V Z) (V Y)]
      ring
    simp only [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, hr, hr', map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
      smul_eq_mul]
    have hsw : (∑ x, r x * ∑ y, r' y * (B (V x)) (V y)) =
        ∑ x, r' x * ∑ y, r y * (B (V y)) (V x) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    ring_nf
    rw [hsw]
  intro F a a' bracket
  have h1 := key p p' hp hp'
  have h2 := key p p hp hp
  have h3 := key p' p' hp' hp'
  simp only [F, bracket]
  rw [h1,h2,h3]
  simp only [map_sub, LinearMap.sub_apply]
  rw [hB a' a]
  ring

/-- The defining diagonal increment gives the mass inequality. -/
theorem GradDiagonalCorrection.proof : GradDiagonalCorrection.Stmt := by
  intro g n b c hn hb hlam P C W W₀ W'
  have hn' : (0:ℝ) < (n:ℝ) - 2 := by
    have : (3:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hW' : W' = W₀ + Matrix.diagonal (fun Y => ((n : ℝ) - 2) / (b * lambda n b c) *
    max 0 (sigma g W C Y + c * rowMass W₀ Y)) := by
    simp only [W', W₀, correctedWeight]
  refine ⟨fun Y Z h => by rw [hW']; simp [Matrix.diagonal_apply_ne _ h],fun Y => ?_,fun h => ?_⟩
  · have hm : rowMass W' Y = rowMass W₀ Y + ((n : ℝ) - 2) / (b * lambda n b c) *
        max 0 (sigma g W C Y + c * rowMass W₀ Y) := by
      rw [hW']
      simp only [rowMass, Matrix.add_apply, Finset.sum_add_distrib]
      congr 1
      simp [Matrix.diagonal_apply]
    rw [hm, mul_add]
    have h1 : lambda n b c * (((n : ℝ) - 2) / (b * lambda n b c) *
        max 0 (sigma g W C Y + c * rowMass W₀ Y)) =
        ((n:ℝ)-2)/b * max 0 (sigma g W C Y + c * rowMass W₀ Y) := by
      field_simp
    have h2 : ((n:ℝ)-2)/b * (sigma g W C Y + c * rowMass W₀ Y) ≤
        ((n:ℝ)-2)/b * max 0 (sigma g W C Y + c * rowMass W₀ Y) :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
    rw [h1]
    have h3 : lambda n b c * rowMass W₀ Y =
        rowMass W₀ Y - ((n:ℝ)-2)/b * (c * rowMass W₀ Y) := by unfold lambda; ring
    have h4 : ((n:ℝ)-2) * sigma g W C Y / b = ((n:ℝ)-2)/b * sigma g W C Y := by ring
    rw [h3,h4]
    linarith
  · rw [hW']
    have : (fun Y => ((n : ℝ) - 2) / (b * lambda n b c) *
        max 0 (sigma g W C Y + c * rowMass W₀ Y)) = fun _ => 0 := by
      funext Y
      rw [h Y]
      simp
    rw [this]
    simp

end
end SigmaModel
