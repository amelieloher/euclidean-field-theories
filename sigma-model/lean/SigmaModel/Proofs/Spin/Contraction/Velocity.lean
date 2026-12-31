module

public import SigmaModel.Defs.Spin.Window
public import SigmaModel.Proofs.Bg.Sphere.Calculus.HorizontalGenerator

/-!
# Subtracting the centre rotation for SpinCentredContraction

The decomposition and norm loss in the input velocity at L3456–L3459.
-/

public section

open scoped ENNReal

namespace SigmaModel.SpinContraction

open Bg

/-- Subtract the infinitesimal common rotation with the given velocity at the centre. -/
theorem subtract_centre_rotation {X : Type} {n : ℕ} (q : Config X n)
    (o : X) (v : X → Amb n) (hv : ∀ x, inner ℝ (q x : Amb n) (v x) = 0) :
    let A := spinGenerator (q o : Amb n) (v o)
    SpinSkew A ∧ A (q o) = v o ∧ ‖A‖ = ‖v o‖ ∧
      ∀ x, inner ℝ (q x : Amb n) (v x - A (q x)) = 0 ∧
        ‖v x - A (q x)‖ ≤ ‖v x - v o‖ + ‖v o‖ * ‖(q x : Amb n) - q o‖ := by
  dsimp only
  let A := spinGenerator (q o : Amb n) (v o)
  obtain ⟨hA, hAo, hnorm, -⟩ := HorizontalGenerator.proof n (q o) (v o) (hv o)
  change SpinSkew A at hA
  change A (q o) = v o at hAo
  change ‖A‖ = ‖v o‖ at hnorm
  change SpinSkew A ∧ A (q o) = v o ∧ ‖A‖ = ‖v o‖ ∧ _
  refine ⟨hA, hAo, hnorm, fun x => ⟨?_, ?_⟩⟩
  · have hz : inner ℝ (q x : Amb n) (A (q x)) = -inner ℝ (q x : Amb n) (A (q x)) :=
      (real_inner_comm _ _).trans (hA _ _)
    change inner ℝ (q x : Amb n) (v x - A (q x)) = 0
    rw [inner_sub_right, hv]
    linarith only [hz]
  · change ‖v x - A (q x)‖ ≤ _
    have hb : ‖A ((q x : Amb n) - q o)‖ ≤ ‖v o‖ * ‖(q x : Amb n) - q o‖ := by
      rw [← hnorm]
      exact A.le_opNorm ((q x : Amb n) - q o)
    calc
      _ = ‖(v x - v o) - A ((q x : Amb n) - q o)‖ := by rw [map_sub, hAo]; abel
      _ ≤ ‖v x - v o‖ + ‖A ((q x : Amb n) - q o)‖ := norm_sub_le _ _
      _ ≤ _ := add_le_add_right hb _

/-- Read the seminorm at a tangent velocity bounded by a multiple of the allowed weight. -/
theorem differential_le_seminorm {S : Finset Lattice} {n : ℕ} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (o : S) {b J M : ℝ} (hM : 0 < M) (m : ℕ) (q : Config S n) (hq : spinGood b 3 q)
    (F : (S → Amb n) → E) (v : S → Amb n)
    (hTan : ∀ y, inner ℝ (q y : Amb n) (v y) = 0)
    (hv : ∀ y, ‖v y‖ ≤ M * (spinNoise b * euclNorm (y.1 - o.1) ^ 2)) :
    ENNReal.ofReal ‖fderiv ℝ F (ambientConfig q) v‖ ≤
      ENNReal.ofReal M * (spinSemi o b J m F * spinSize o b J q ^ m) := by
  let u := M⁻¹ • v
  have hu : SpinVelocity o b q u := by
    intro y
    change inner ℝ (q y : Amb n) (M⁻¹ • v y) = 0 ∧ ‖M⁻¹ • v y‖ ≤ _
    refine ⟨by rw [real_inner_smul_right, hTan, mul_zero], ?_⟩
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hM.le), ← div_eq_inv_mul]
    exact (div_le_iff₀ hM).2 (by simpa only [mul_comm] using hv y)
  have hread : ENNReal.ofReal ‖fderiv ℝ F (ambientConfig q) u‖ / spinSize o b J q ^ m ≤
      spinSemi o b J m F :=
    le_iSup_of_le q (le_iSup_of_le hq (le_iSup_of_le u (le_iSup_of_le hu le_rfl)))
  have hSize : spinSize o b J q ≠ ∞ := by
    unfold spinSize
    exact ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, iSup_ne_top fun _ => ENNReal.ofReal_ne_top⟩
  have hpos : spinSize o b J q ≠ 0 := by
    unfold spinSize
    exact ne_of_gt (zero_lt_one.trans_le le_self_add)
  have h := (ENNReal.div_le_iff (pow_ne_zero m hpos) (ENNReal.pow_ne_top hSize)).1 hread
  have he : M • u = v := by simp only [u, smul_smul, mul_inv_cancel₀ hM.ne', one_smul]
  rw [← he, map_smul, norm_smul, Real.norm_of_nonneg hM.le, ENNReal.ofReal_mul hM.le]
  exact mul_le_mul_right h _

end SigmaModel.SpinContraction
