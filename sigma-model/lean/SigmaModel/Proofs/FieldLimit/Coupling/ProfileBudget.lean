module

public import SigmaModel.Proofs.FieldLimit.Coupling.PairedProfiles
public import SigmaModel.Proofs.FieldLimit.Coupling.PairDifference
public import SigmaModel.Proofs.FieldLimit.Coupling.StoppedNoise
import all SigmaModel.Proofs.FieldLimit.Coupling.PairDifference
import all SigmaModel.Proofs.FieldLimit.Coupling.HeatTime
import all SigmaModel.Proofs.FieldLimit.Coupling.StoppedNoise

/-! # Uniform compact-profile and heat budgets for the coupling, L8171–L8208. -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace SigmaModel.FieldCouplingProof

/-- Both the input test and its mass-scaled anchor have uniform weighted
derivatives and support. -/
theorem paired_profile_jets (h : E2 → ℝ) (hh : IsAnchorWeight h) (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ {J : ℕ} {K : ℝ} {f : Fin J → E2 → ℝ},
      IsFieldProfiles A K f →
      let F := pairedFamily f (fun i => (∫ x, f i x) • h)
      ∀ i, ContDiff ℝ 10 (F i) ∧
        (∀ j ≤ 10, ∀ x, (1 + ‖x‖) ^ 8 * ‖iteratedFDeriv ℝ j (F i) x‖ ≤ C * K) ∧
        ∀ x, max 1 (2 * A) < ‖x‖ → F i x = 0 := by
  obtain ⟨C, hC, H⟩ := anchor_scaled_profiles hh hA
  let D := max C ((1 + 2 * A) ^ 8)
  refine ⟨D, hC.trans_le (le_max_left _ _), ?_⟩
  intro J K f hf
  let F := pairedFamily f (fun i => (∫ x, f i x) • h)
  have hl (i : Fin J) : F (Fin.castAdd J i) = f i := by
    simp only [F, pairedFamily, Fin.addCases_left]
  have hr (i : Fin J) : F (Fin.natAdd J i) = (∫ x, f i x) • h := by
    simp only [F, pairedFamily, Fin.addCases_right]
  change ∀ i, ContDiff ℝ 10 (F i) ∧ (∀ j ≤ 10, ∀ x, (1 + ‖x‖) ^ 8 *
    ‖iteratedFDeriv ℝ j (F i) x‖ ≤ D * K) ∧ ∀ x, max 1 (2 * A) < ‖x‖ → F i x = 0
  intro i
  apply Fin.addCases (motive := fun i => ContDiff ℝ 10 (F i) ∧
    (∀ j ≤ 10, ∀ x, (1 + ‖x‖) ^ 8 * ‖iteratedFDeriv ℝ j (F i) x‖ ≤ D * K) ∧
    ∀ x, max 1 (2 * A) < ‖x‖ → F i x = 0) ?_ ?_ i
  · intro i
    rw [hl]
    refine ⟨(hf.2.2.1 i).of_le (by simp), fun j hj x => (profile_weighted_jet hA hf i j hj x).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith [hf.2.1])), ?_⟩
    exact fun x hx => fieldProfiles_ball_support hA hf i x ((le_max_right _ _).trans_lt hx)
  · intro i
    rw [hr]
    obtain ⟨hs, hb⟩ := H hf i
    refine ⟨hs, fun j hj x => (hb j hj x).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith [hf.2.1])), ?_⟩
    intro x hx
    rw [Pi.smul_apply, hh.support x ((le_max_left _ _).trans_lt hx), smul_zero]

/-- A common weighted jet bound gives a scalar spatial norm budget. -/
theorem weighted_profile_norms :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (f : E2 → ℝ) (B : ℝ), 0 ≤ B → Continuous f →
      (∀ x, (1 + ‖x‖) ^ 8 * ‖f x‖ ≤ B) →
      Integrable f ∧ MemLp f 2 volume ∧
        eLpNorm f 1 volume ≤ ENNReal.ofReal (C * B) ∧ (∫ x, f x ^ 2) ≤ (C * B) ^ 2 := by
  let I := ∫ x : E2, ((1 + ‖x‖) ^ 8)⁻¹
  have hI : 0 ≤ I := integral_nonneg fun _ => by positivity
  refine ⟨1 + I, by linarith, fun f B hB hf hb => ?_⟩
  obtain ⟨hi, hL₁⟩ := fieldDecay_integral_bound hf hb
  obtain ⟨hi₂, hL₂⟩ := fieldDecay_square_bound hf hb
  refine ⟨hi, hi₂, ?_, ?_⟩
  · rw [eLpNorm_one_eq_lintegral_enorm hi.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_enorm hi]
    exact ENNReal.ofReal_le_ofReal (hL₁.trans (by dsimp [I]; nlinarith))
  · simp only [Real.norm_eq_abs, sq_abs] at hL₂
    exact hL₂.trans (by
      dsimp [I] at *
      nlinarith only [mul_nonneg (sq_nonneg B) (sq_nonneg I), mul_nonneg (sq_nonneg B) hI,
        sq_nonneg B])

/-- A uniform squared L² bound at each release bounds every active overlap
of backward heat profiles. -/
theorem backward_gram_bound {J : ℕ} (F : Fin J → E2 → ℝ)
    (σ : Fin J → ℝ) (hF : ∀ i, Integrable (F i)) (hF₂ : ∀ i, MemLp (F i) 2 volume)
    (Q : ℝ) (hQ : ∀ i, (∫ x, F i x ^ 2) ≤ Q) :
    ∀ t : ℝ, 0 ≤ t → ∀ i j, t ≤ min (σ i) (σ j) →
      |∫ x, backwardProfile (σ i) (F i) t x * backwardProfile (σ j) (F j) t x| ≤ Q := by
  intro t ht i j hij
  let a := backwardProfile (σ i) (F i) t
  let b := backwardProfile (σ j) (F j) t
  have hi : t ∈ Icc 0 (σ i) := ⟨ht, hij.trans (min_le_left _ _)⟩
  have hj : t ∈ Icc 0 (σ j) := ⟨ht, hij.trans (min_le_right _ _)⟩
  obtain ⟨_, _, H⟩ := Bg.PlaneHeat.proof
  have ha : MemLp a 2 volume := ((H (F i) (hF i)).2.2.2.2 (hF₂ i) _
    (sub_nonneg.mpr hi.2)).1
  have hb : MemLp b 2 volume := ((H (F j) (hF j)).2.2.2.2 (hF₂ j) _
    (sub_nonneg.mpr hj.2)).1
  have hqa : (∫ x, a x ^ 2) ≤ Q := by
    have hh := stoppedHeatProfile_square_le (σ i) (F i) (hF i) (hF₂ i) t
    have hh' : (∫ x, a x ^ 2) ≤ ∫ x, F i x ^ 2 := by
      simpa only [stoppedHeatProfile, hi, ite_eq_left, a] using hh
    exact hh'.trans (hQ i)
  have hqb : (∫ x, b x ^ 2) ≤ Q := by
    have hh := stoppedHeatProfile_square_le (σ j) (F j) (hF j) (hF₂ j) t
    have hh' : (∫ x, b x ^ 2) ≤ ∫ x, F j x ^ 2 := by
      simpa only [stoppedHeatProfile, hj, ite_eq_left, b] using hh
    exact hh'.trans (hQ j)
  calc
    _ ≤ ∫ x, |a x * b x| := abs_integral_le_integral_abs
    _ ≤ ∫ x, (a x ^ 2 + b x ^ 2) / 2 := by
      apply integral_mono (ha.integrable_mul hb).abs
        ((ha.integrable_sq.add hb.integrable_sq).div_const _)
      intro x
      change |a x * b x| ≤ (a x ^ 2 + b x ^ 2) / 2
      rw [abs_mul]
      nlinarith only [sq_nonneg (|a x| - |b x|), sq_abs (a x), sq_abs (b x)]
    _ = ((∫ x, a x ^ 2) + ∫ x, b x ^ 2) / 2 := by
      rw [integral_div, integral_add ha.integrable_sq hb.integrable_sq]
    _ ≤ Q := by linarith

end SigmaModel.FieldCouplingProof
