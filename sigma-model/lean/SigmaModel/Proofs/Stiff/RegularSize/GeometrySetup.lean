module

public import SigmaModel.Proofs.Stiff.Taylor.Geometry
import SigmaModel.Proofs.Compact.Force.Geometry

/-! # Base geometries for RegularSizeEstimate, with a rate fixed before L
(P2:L2465, L2643–2666). -/

public section

namespace SigmaModel.RegularSizeEstimate

open Compact Stiff ConditionalTaylor

/-- The geometric read chart and its decay do not use the incoming remainder bounds. -/
theorem base_geometry {a B : ℝ} (ha : 0 < a) (hB : 0 < B)
    (trunc : PassProfile (1/32) (1/16)) :
    ∃ K : Consts, K.a = a ∧ K.B = B ∧ K.χ = trunc ∧ 0 < K.r ∧
      ∃ (L₀ : ℕ) (τ₀ : ℝ), 10 ≤ L₀ ∧ 0 < τ₀ ∧ τ₀ < 1 ∧
      (∀ L ≥ L₀, 48 * K.B * K.S ≤ (L : ℝ)) ∧
      ∀ τ ≤ τ₀, τ * (16 + 128*(K.B*K.S) + 128*(K.B*K.S)^2) ≤ 1 := by
  obtain ⟨S, _, hm⟩ := CompactForce.radial_moment (a/2) (by positivity) 2
  let K : Consts :=
    { a := a, B := B, χ := trunc, S := max 1 S, r := min (a/8) (1/16)
      B_pos := hB, a_pos := ha, S_pos := le_max_left _ _
      r_nonneg := le_min (by positivity) (by norm_num)
      r_le := min_le_left _ _, r_le' := min_le_right _ _
      moment := fun R _ x => (hm R x).trans (le_max_right _ _) }
  let F := 16 + 128*(K.B*K.S) + 128*(K.B*K.S)^2
  have hB₁ : 0 < K.B*K.S := mul_pos hB (zero_lt_one.trans_le K.S_pos)
  have hF : 1 < F := by
    dsimp only [F]
    nlinarith
  refine ⟨K, rfl, rfl, rfl, lt_min (by positivity) (by norm_num),
    max 10 ⌈48 * K.B * K.S⌉₊, F⁻¹, le_max_left _ _, inv_pos.mpr (by linarith),
    inv_lt_one_of_one_lt₀ hF, ?_, ?_⟩
  · intro L hL
    exact (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hL)
  · intro τ hτ
    have hsmall := mul_le_mul_of_nonneg_right hτ (show 0 ≤ F by linarith)
    rwa [inv_mul_cancel₀ (show F ≠ 0 by linarith)] at hsmall

end SigmaModel.RegularSizeEstimate
