module

public import SigmaModel.Proofs.Step.Tail.ParentMeanEnvelope

/-! Uniform polynomial bounds for the parent and sampled tangent coordinate
paths in the common region (L1818–L1823). -/

public section

namespace SigmaModel.StepTail

open LiftFlatScore OrbitDomination
open scoped Matrix

/-- The derivatives of the parent and unmarked sample are controlled by a polynomial
in the window scale, the old load, and the noise maximum. -/
theorem sample_envelope (n : ℕ) : ∃ P : ℝ → ℝ, (∀ K ≥ 1, 1 ≤ P K) ∧
    ∀ {𝕜 G G' : Type} [RCLike 𝕜] [AddCommGroup G] [AddCommGroup G']
      (X : StepOn 𝕜 n G G') (x : G) (Q : Finset G) (m : ℕ) (K : ℝ),
      X.g.IsLawful → X.T.IsCoarse X.g X.T' → 1 ≤ X.M → (X.g.side : ℝ) ≤ X.M →
      1 ≤ X.big → (X.M : ℝ) ≤ X.big → 0 < X.u → X.u ≤ 1 →
      0 ≤ X.u' → X.u' ≤ 1 → 0 ≤ X.eps → X.eps ≤ 1 → 1 ≤ K → x ∈ Q →
      (∀ (s : StepState n G G') (o : G'),
        wide X.g X.T' X.M 1 {o} ⊆ s.B →
        X.IsGood s (wide X.g X.T' X.M 1 {o}) →
        ∀ y ∈ X.free s.B s.m, X.T.blockOf X.g X.T' y = o →
          SigmaModel.JetAt 8 X.u' (fun U => X.mu {s with V := U} y) s.V (K * X.big ^ m * X.u)) →
      ∀ (V : Config G' n),
      (∀ e ∈ X.T'.bondsIn (X.regionOf x Q), ‖X.T'.diff V e‖ < 4 * X.u') →
      ∀ (j : ℕ) (A : Fin j → G' → Skew n), j ≤ 8 →
      (∀ i Y v, ‖Matrix.toEuclideanLin (A i Y : Matrix (Fin n) (Fin n) ℝ) v‖ ≤
        X.u' * (1 + (X.T'.graphDist Y (X.T.blockOf X.g X.T' x) : ℝ)) ^ 8 * ‖v‖) →
      ∀ Z : X.free (X.regionOf x Q) ∅ × Fin n → ℝ,
      let H := 1 + (X.T.load X.M Q : ℝ)
      let R := P K * X.big ^ (2 * (m + 64)) * H ^ 128 * (1 + ‖Z‖)
      ∀ y : angleSites X x Q,
        LiftFlatScore.JetAt 8 (fun z => (X.parent (rotateSpins A z V) y : Amb n)) 0 R ∧
        LiftFlatScore.JetAt 8 (fun z => movedCoord X x Q (rotateSpins A z V) Z y) 0 R := by

  obtain ⟨P₀, hP₀, hpath⟩ := parent_mean_envelope n
  let P (K : ℝ) := (2 + (2 : ℝ) ^ 16) * ((n : ℝ) + 1) * (P₀ K) ^ 2
  have hP (K : ℝ) (hK : 1 ≤ K) : 1 ≤ P K :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num)
      (le_add_of_nonneg_left (Nat.cast_nonneg _))) (one_le_pow₀ (hP₀ K hK))
  refine ⟨P, hP, ?_⟩
  intro 𝕜 G G' _ _ _ X x Q m K hg hc hM hside hbig hMbig hu hu₁ hu' hu'₁
    heps heps' hK hx hcmean V hV j A hj hA Z H R y
  let R₀ := P₀ K * X.big ^ (m + 64) * H ^ 64
  have hH : 1 ≤ H := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hR₀ : 1 ≤ R₀ := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (hP₀ K hK) (one_le_pow₀ hbig)) (one_le_pow₀ hH)
  obtain ⟨hparent', hmean'⟩ := hpath X x Q m K hg hc hM hside hbig hMbig hu hu₁ hu' hu'₁
    hK hx hcmean V hV j A hj hA y
  have hc := coord_path_budget X x Q (fun z => rotateSpins A z V) 0 y Z R₀ hR₀
    heps heps' hparent' hmean'
  have hR_eq' : R = (2 + (2 : ℝ) ^ 16) * ((n : ℝ) + 1) * R₀ ^ 2 * (1 + ‖Z‖) := by
    dsimp only [R, P, R₀]
    simp only [mul_pow, ← pow_mul, Nat.reduceMul]
    rw [Nat.mul_comm 2 (m + 64)]
    generalize (2 + (2 : ℝ) ^ 16) = c
    generalize (P₀ K) ^ 2 = p
    generalize X.big ^ ((m + 64) * 2) = b
    generalize H ^ 128 = h
    ring
  rw [hR_eq']
  refine ⟨hparent'.mono ?_, hc⟩
  calc
    R₀ ≤ R₀ ^ 2 := le_self_pow₀ hR₀ (by norm_num)
    _ ≤ (2 + (2 : ℝ) ^ 16) * ((n : ℝ) + 1) * R₀ ^ 2 := by
      apply le_mul_of_one_le_left (by positivity)
      exact one_le_mul_of_one_le_of_one_le (by norm_num) (le_add_of_nonneg_left (Nat.cast_nonneg _))
    _ ≤ _ := le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (norm_nonneg _))

end SigmaModel.StepTail

