module

public import SigmaModel.Proofs.Spin.ActionExpansion.Taylor
public import SigmaModel.Proofs.Spin.ActionExpansion.GramCoordinates
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Local analytic expansion for SpinActionExpansion

L3322–L3326 and L3472–L3477. A chart action term that is analytic in the Gram
entries has quadratic and quartic terms at strength one over the noise squared.
-/

public section

open scoped RealInnerProductSpace

namespace SigmaModel.SpinActionExpansion

noncomputable section

variable {J K E : Type} [Fintype J] [Fintype K] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]

private theorem partialSum_scaled {f : (K × K → ℝ) → ℝ} {p : FormalMultilinearSeries ℝ
    (K × K → ℝ) ℝ} (hf : HasFPowerSeriesAt f p 0) (s : ℝ) (G : K × K → ℝ) :
    p.partialSum 3 (s • G) = f 0 + s * fderiv ℝ f 0 G + s ^ 2 * p 2 (fun _ => G) := by
  rw [partialSum_three hf, map_smul, (p 2).map_smul_univ (fun _ => s) (fun _ => G)]
  simp

private theorem scaledGram_estimate (L : (J → ℝ) →L[ℝ] (K → E)) {M s R : ℝ}
    (hM : 1 ≤ M) (hs : 0 < s) (hR : 1 ≤ R) (hL : ‖L‖ ≤ M) (z : J → ℝ) (hz : ‖z‖ ≤ R) :
    let T := fun y => s • localGram (L y)
    ‖T z‖ ≤ s * (M ^ 2 * R) ^ 2 ∧ DifferentiableAt ℝ T z ∧
      ‖fderiv ℝ T z‖ ≤ 2 * s * (M ^ 2 * R) := by
  intro T
  have hG : ‖localGram (L z)‖ ≤ (M ^ 2 * R) ^ 2 := by
    refine (localGram_norm_le _).trans ?_
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    calc
      ‖L z‖ ≤ ‖L‖ * ‖z‖ := L.le_opNorm _
      _ ≤ M * R := by gcongr
      _ ≤ M ^ 2 * R := mul_le_mul_of_nonneg_right (le_self_pow₀ hM (by decide))
        (zero_le_one.trans hR)
  have hT : ‖T z‖ ≤ s * (M ^ 2 * R) ^ 2 := by
    simpa only [T, norm_smul, Real.norm_of_nonneg hs.le] using
      mul_le_mul_of_nonneg_left hG hs.le
  have hd := (localGram_differentiableAt L z).hasFDerivAt.const_smul s
  have hdT : ‖fderiv ℝ T z‖ ≤ 2 * s * (M ^ 2 * R) := by
    rw [show fderiv ℝ T z = s • fderiv ℝ (fun x => localGram (L x)) z from hd.fderiv,
      norm_smul, Real.norm_of_nonneg hs.le]
    calc
      _ ≤ s * (2 * ‖L‖ ^ 2 * ‖z‖) :=
        mul_le_mul_of_nonneg_left (localGram_fderiv_norm_le L z) hs.le
      _ ≤ s * (2 * M ^ 2 * R) := by gcongr
      _ = _ := by ring
  exact ⟨hT, hd.differentiableAt, hdT⟩

/-- A uniform error estimate for a fixed local chart term after subtraction of
its constant and the two ordered polynomials. -/
theorem local_expansion {f : (K × K → ℝ) → ℝ} (hf : AnalyticAt ℝ f 0) (M : ℝ) (hM : 1 ≤ M) :
    ∃ δ C B : ℝ, 0 < δ ∧ 0 < C ∧ 0 < B ∧
      ∀ L : (J → ℝ) →L[ℝ] (K → E), ‖L‖ ≤ M →
      ∃ (a₂ : (Fin 2 → J) → ℝ) (a₄ : (Fin 4 → J) → ℝ),
        (∀ v, |a₂ v| ≤ B) ∧ (∀ v, |a₄ v| ≤ B) ∧
        (∀ z, spinWickEval a₂ z = fderiv ℝ f 0 (localGram (L z))) ∧
        ∀ (s R : ℝ), 0 < s → 1 ≤ R → s * (M ^ 2 * R) ^ 2 < δ →
          let err := fun z => (f (s • localGram (L z)) - f 0) / s -
            spinWickEval a₂ z - s * spinWickEval a₄ z
          ∀ z, ‖z‖ ≤ R → DifferentiableAt ℝ err z ∧
            ‖err z‖ + ‖fderiv ℝ err z‖ ≤ C * s ^ 2 * R ^ 6 := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨δ, C, hδ, hC, hrem⟩ := gram_remainder (V := J → ℝ) hp
  have hM₀ : 0 < M := zero_lt_one.trans_le hM
  let B₂ := ‖fderiv ℝ f 0‖ * M ^ 2
  let B₄ := ‖p 2‖ * M ^ 4
  refine ⟨δ, C * M ^ 12, B₂ + B₄ + 1, hδ, by positivity, by positivity, ?_⟩
  intro L hL
  obtain ⟨a₂, he₂, hb₂⟩ := gram_linear_coefficients L (fderiv ℝ f 0)
  obtain ⟨a₄, he₄, hb₄⟩ := gram_bilinear_coefficients L (p 2)
  refine ⟨a₂, a₄, fun v => (hb₂ v).trans ?_, fun v => (hb₄ v).trans ?_, he₂, ?_⟩
  · dsimp [B₂, B₄]
    have h := pow_le_pow_left₀ (norm_nonneg L) hL 2
    nlinarith [mul_le_mul_of_nonneg_left h (norm_nonneg (fderiv ℝ f 0)),
      mul_nonneg (norm_nonneg (p 2)) (pow_nonneg hM₀.le 4)]
  · dsimp [B₂, B₄]
    have h := pow_le_pow_left₀ (norm_nonneg L) hL 4
    nlinarith [mul_le_mul_of_nonneg_left h (norm_nonneg (p 2)),
      mul_nonneg (norm_nonneg (fderiv ℝ f 0)) (pow_nonneg hM₀.le 2)]
  intro s R hs hR hsmall err z hz
  let T : (J → ℝ) → K × K → ℝ := fun y => s • localGram (L y)
  let rem : (J → ℝ) → ℝ := fun y => f (T y) - p.partialSum 3 (T y)
  have he : err = s⁻¹ • rem := by
    funext y
    change (f (T y) - f 0) / s - spinWickEval a₂ y - s * spinWickEval a₄ y =
      s⁻¹ * (f (T y) - p.partialSum 3 (T y))
    rw [he₂, he₄, show T y = s • localGram (L y) by rfl, partialSum_scaled hp]
    field_simp
    ring
  have hR' : 1 ≤ M ^ 2 * R := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hM) hR
  obtain ⟨hT, hd, hdT⟩ := scaledGram_estimate L hM hs hR hL z hz
  obtain ⟨hr, hest⟩ := hrem T z s (M ^ 2 * R) hs.le hR' hsmall hT hd hdT
  refine ⟨?_, ?_⟩
  · rw [he]
    exact hr.const_smul _
  have hfder : fderiv ℝ err z = s⁻¹ • fderiv ℝ rem z := by
    rw [he, fderiv_const_smul_field, Pi.smul_apply]
  rw [hfder, he, Pi.smul_apply, norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs.le),
    ← mul_add]
  refine (mul_le_mul_of_nonneg_left hest (inv_nonneg.mpr hs.le)).trans_eq ?_
  field_simp

private theorem partialSum_two {f : (K × K → ℝ) → ℝ} {p : FormalMultilinearSeries ℝ
    (K × K → ℝ) ℝ} (hf : HasFPowerSeriesAt f p 0) (G : K × K → ℝ) :
    p.partialSum 2 G = f 0 + fderiv ℝ f 0 G := by
  have h := partialSum_three hf G
  have he : p.partialSum 3 G = p.partialSum 2 G + p 2 (fun _ => G) :=
    Finset.sum_range_succ _ _
  exact add_right_cancel (he.symm.trans h)

theorem local_linear_expansion {f : (K × K → ℝ) → ℝ} (hf : AnalyticAt ℝ f 0) (M : ℝ)
    (hM : 1 ≤ M) :
    ∃ δ C B : ℝ, 0 < δ ∧ 0 < C ∧ 0 < B ∧
      ∀ L : (J → ℝ) →L[ℝ] (K → E), ‖L‖ ≤ M →
      ∃ a₂ : (Fin 2 → J) → ℝ, (∀ v, |a₂ v| ≤ B) ∧
        ∀ (s R : ℝ), 0 < s → 1 ≤ R → s * (M ^ 2 * R) ^ 2 < δ →
          let err := fun z => f (s • localGram (L z)) - f 0 - s * spinWickEval a₂ z
          ∀ z, ‖z‖ ≤ R → DifferentiableAt ℝ err z ∧
            ‖err z‖ + ‖fderiv ℝ err z‖ ≤ C * s ^ 2 * R ^ 4 := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨δ, C, hδ, hC, hrem⟩ := gram_remainder_order (V := J → ℝ) hp 1
  have hM₀ : 0 < M := zero_lt_one.trans_le hM
  let B := ‖fderiv ℝ f 0‖ * M ^ 2 + 1
  refine ⟨δ, C * M ^ 8, B, hδ, by positivity, by positivity, ?_⟩
  intro L hL
  obtain ⟨a₂, he₂, hb₂⟩ := gram_linear_coefficients L (fderiv ℝ f 0)
  refine ⟨a₂, fun v => (hb₂ v).trans ?_, ?_⟩
  · dsimp [B]
    have h := pow_le_pow_left₀ (norm_nonneg L) hL 2
    linarith only [mul_le_mul_of_nonneg_left h (norm_nonneg (fderiv ℝ f 0))]
  intro s R hs hR hsmall err z hz
  let T : (J → ℝ) → K × K → ℝ := fun y => s • localGram (L y)
  have he : err = fun y => f (T y) - p.partialSum 2 (T y) := by
    funext y
    change f (s • localGram (L y)) - f 0 - s * spinWickEval a₂ y =
      f (s • localGram (L y)) - p.partialSum 2 (s • localGram (L y))
    rw [partialSum_two hp, he₂, map_smul, smul_eq_mul]
    ring
  have hR' : 1 ≤ M ^ 2 * R := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hM) hR
  obtain ⟨hT, hd, hdT⟩ := scaledGram_estimate L hM hs hR hL z hz
  obtain ⟨hr, hest⟩ := hrem T z s (M ^ 2 * R) hs.le hR' hsmall hT hd hdT
  rw [he]
  refine ⟨hr, hest.trans_eq ?_⟩
  ring

theorem local_vanishing {f : (K × K → ℝ) → ℝ} (hf : AnalyticAt ℝ f 0) (hzero : f 0 = 0)
    (M : ℝ) (hM : 1 ≤ M) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
      ∀ (L : (J → ℝ) →L[ℝ] (K → E)), ‖L‖ ≤ M →
      ∀ (s R : ℝ), 0 < s → 1 ≤ R → s * (M ^ 2 * R) ^ 2 < δ →
        let T := fun y => f (s • localGram (L y))
        ∀ z, ‖z‖ ≤ R → DifferentiableAt ℝ T z ∧
          ‖T z‖ + ‖fderiv ℝ T z‖ ≤ C * s * R ^ 2 := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨δ, C, hδ, hC, H⟩ := gram_remainder_order (V := J → ℝ) hp 0
  have hp0 : p.partialSum 1 = 0 := by
    obtain ⟨_, hp⟩ := hp
    funext x
    simp only [FormalMultilinearSeries.partialSum, Finset.sum_range_one, hp.coeff_zero, hzero,
      Pi.zero_apply]
  refine ⟨δ, C * M ^ 4, hδ, by positivity, ?_⟩
  intro L hL s R hs hR hsmall T z hz
  let G := fun y => s • localGram (L y)
  have hR' : 1 ≤ M ^ 2 * R := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hM) hR
  obtain ⟨hG, hd, hdG⟩ := scaledGram_estimate L hM hs hR hL z hz
  have h := H G z s (M ^ 2 * R) hs.le hR' hsmall hG hd hdG
  have he : C * (s * (M ^ 2 * R) ^ 2) = C * M ^ 4 * s * R ^ 2 := by ring
  simpa only [Nat.zero_add, hp0, Pi.zero_apply, sub_zero, pow_one, he] using h

end

end SigmaModel.SpinActionExpansion

