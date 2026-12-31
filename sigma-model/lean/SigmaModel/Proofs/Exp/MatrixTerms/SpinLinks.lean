module

public import SigmaModel.Proofs.Exp.MatrixTerms.Jets
import SigmaModel.Proofs.Exp.SquareNormal.Jets

/-!
# Small relative spin factors in ordinary matrix links (L1604–L1614)

The scaled rotation jets retain the small chord on each precision link, and the
tangent projection retains one power of the relative vector.
-/

public section

namespace SigmaModel.ExpMatrixTerms

/-- Uniform quadratic and linear bounds for the spin-dependent pieces of the links. -/
theorem spin_link_constants (n : ℕ) : ∃ D : ℝ, 1 ≤ D ∧
    ∀ (G : Type) (V : Config G n) (x y : G) (q : Sph n) (u B Z : ℝ),
      0 ≤ u → u ≤ 1 → u ≤ B → u ≤ Z →
      ‖(V x : Amb n) - V y‖ ≤ B → ‖(q : Amb n) - V x‖ ≤ Z →
      JetAt 8 u (fun W => ‖(W x : Amb n) - (W y : Amb n)‖ ^ 2) V (D * B ^ 2) ∧
      JetAt 8 u (fun W => tang (W x : Amb n) (W y)) V (D * B) ∧
      JetAt 8 u (fun W => tang (W x : Amb n) q) V (D * Z) := by
  obtain ⟨C, hC, h⟩ := spin_difference_jets n
  obtain ⟨C', hC', h'⟩ := SquareNormal.relative_spin_bound n
  let J := jetProductConstant
  let D := 1 + J * (2 * C) ^ 2 + (1 + J ^ 2 * C ^ 2) * (2 * C + C')
  have hC₀ : 0 ≤ C := hC.trans' zero_le_one
  have hC'₀ : 0 ≤ C' := hC'.trans' zero_le_one
  have hJ : 0 ≤ J := jetProductConstant_pos.le
  have hD : 1 ≤ D := by
    dsimp [D]
    have h₁ : 0 ≤ J * (2 * C) ^ 2 := by positivity
    have h₂ : 0 ≤ (1 + J ^ 2 * C ^ 2) * (2 * C + C') := by positivity
    linarith
  refine ⟨D, hD, ?_⟩
  intro G V x y q u B Z hu hu₁ huB huZ hB hZ
  have hB₀ := hu.trans huB
  have hZ₀ := hu.trans huZ
  obtain ⟨hx, hxy⟩ := h G V x y u B hu hu₁ huB hB
  obtain ⟨_, hyx⟩ := h G V y x u B hu hu₁ huB (by rwa [norm_sub_rev])
  have h2 := jet_inner (by positivity : 0 ≤ 2 * C * B)
    (by positivity : 0 ≤ 2 * C * B) hxy hxy
  have htan := jet_tang hC₀ (by positivity : 0 ≤ 2 * C * B) hx hyx
  have hrel := h' G V x q u Z hu hu₁ huZ (by rwa [norm_sub_rev])
  have hneg := SquareNormal.jet_smul hrel (-1)
  have hq : JetAt 8 u (fun W => (q : Amb n) - (W x : Amb n)) V (C' * Z) := by
    simpa only [neg_one_smul, neg_sub, abs_neg, abs_one, one_mul] using hneg
  have hz := jet_tang hC₀ (by positivity : 0 ≤ C' * Z) hx hq
  refine ⟨?_, ?_, ?_⟩
  · apply SquareNormal.jet_mono
      (B := jetProductConstant * (2 * C * B) * (2 * C * B))
    · simpa only [real_inner_self_eq_norm_sq] using h2
    · change J * (2 * C * B) * (2 * C * B) ≤ D * B ^ 2
      calc
        _ = (J * (2 * C) ^ 2) * B ^ 2 := by ring
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ (sq_nonneg B)
          dsimp [D]
          have h₂ : 0 ≤ (1 + J ^ 2 * C ^ 2) * (2 * C + C') := by positivity
          linarith
  · apply SquareNormal.jet_mono (B := (1 + jetProductConstant ^ 2 * C ^ 2) * (2 * C * B))
    · simpa only [tang_relative] using htan
    · change (1 + J ^ 2 * C ^ 2) * (2 * C * B) ≤ D * B
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ hB₀
      dsimp [D]
      nlinarith [mul_nonneg (show 0 ≤ 1 + J ^ 2 * C ^ 2 by positivity) hC'₀,
        mul_nonneg hJ (sq_nonneg (2 * C))]
  · apply SquareNormal.jet_mono (B := (1 + jetProductConstant ^ 2 * C ^ 2) * (C' * Z))
    · simpa only [tang_relative] using hz
    · change (1 + J ^ 2 * C ^ 2) * (C' * Z) ≤ D * Z
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ hZ₀
      dsimp [D]
      nlinarith [mul_nonneg (show 0 ≤ 1 + J ^ 2 * C ^ 2 by positivity)
        (show 0 ≤ 2 * C by positivity),
        mul_nonneg hJ (sq_nonneg (2 * C))]

end SigmaModel.ExpMatrixTerms
