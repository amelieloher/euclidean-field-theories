module

public import SigmaModel.Statements.Mob.Trials
public import SigmaModel.Proofs.Mob.Radial.Radial

/-!
# Trial radial coefficient
MobTrialRadial, L5491–L5496 and L5521–L5524.

-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel

noncomputable section

private theorem normalization_test (n : ℕ) :
    MobRadialTest (fun x : Amb n => ‖x‖⁻¹ • x) fun u => (Real.sqrt u)⁻¹ := by
  refine ⟨measurable_norm.inv.smul measurable_id, ⟨1, zero_le_one, 0, fun x => ?_⟩,
    1 / 2, by norm_num,
    ?_, fun x _ => by simp only [Real.sqrt_sq (norm_nonneg _)]⟩
  · rw [pow_zero, mul_one, norm_smul, norm_inv, norm_norm]
    exact inv_mul_le_one
  · intro u hu
    have : 0 < u := by have := hu.1; norm_num at this; linarith
    exact ((Real.contDiffAt_sqrt this.ne').inv (Real.sqrt_pos.2 this).ne').contDiffWithinAt

private theorem dir_mean {ι : Type*} {n : ℕ} (Q : Finset ι) (hQ : 0 < Q.card)
    (q : Config ι n) {s : ℝ} (hs : 0 < s) :
    meanDir q Q = ‖mobMean s Q q‖⁻¹ • mobMean s Q q := by
  have hc : 0 < (s * Q.card)⁻¹ := by positivity
  unfold meanDir mobMean
  rw [norm_smul, Real.norm_of_nonneg hc.le, smul_smul, mul_inv, mul_right_comm,
    inv_mul_cancel₀ hc.ne', one_mul]

private theorem square_one {t w : ℕ} (a : Site t w) : square a 1 = {a} := by simp [square]

private theorem trial_radial_of (h : MobRadial.Stmt) : MobTrialRadial.Stmt := by
  intro n hn φ hφ Ag F cg cs Cst h0 h1 h2
  obtain ⟨L₀, hL₀, h⟩ := h n hn φ hφ Ag F cg cs Cst h0 h1 h2
  refine ⟨L₀, hL₀, fun L _ hL hdy K A σ hA hr κ C₀ O ε P D M₀ hP hM₀ => ?_⟩
  obtain ⟨H₀, hH₀, h⟩ := h L hL hdy K A σ hA hr κ C₀ O ε P D M₀ hP hM₀
  refine ⟨H₀, hH₀, fun H hH => ?_⟩
  obtain ⟨Cgap, Ca, hg, hCa, α, hα, h⟩ := h H hH _ _ (normalization_test n) 4 (by norm_num)
  have hα' : ∀ β, α β 0 = 1 := fun β => by rw [hα]; simp
  refine ⟨Cgap, hg, α, hα', Ca, hCa, fun p hp => ?_⟩
  obtain ⟨C, Pmin, hC, hPm, h⟩ := h p hp
  refine ⟨C, Pmin, hC, hPm, fun Pper hPp => ?_⟩
  obtain ⟨Bmin, hB, h⟩ := h Pper hPp
  refine ⟨Bmin, hB, fun β b B Y => ?_⟩
  intro s hs R _ i k hki hBi hw hk
  have hkN : k ≤ s.N := hki.trans hw.1
  have hrem := (hs.strength k hkN).2.1
  have hBk : 0 < B k := lt_of_lt_of_le (by positivity) hrem.2.2.1
  have hβ : 0 < β := lt_of_lt_of_le (by positivity) hrem.2.1
  have hamp : 0 < mobAmplitude n β (B k) := by unfold mobAmplitude spinAmplitude; positivity
  rcases hk with rfl | hk
  · refine ⟨by rw [hα', sub_self, abs_zero]; positivity, fun a => ?_⟩
    have hB0 : B 0 = β := isRemaining_unique hn (by simpa using hrem) (isRemaining_one hrem.2.1)
    have : (fun q : Config (Site R R) n => mobAverage a (L ^ 0) (L ^ (i - 0)) (fun a' =>
        meanDir q (square a' (L ^ 0)) -
          α β 0 • mobMean (mobAmplitude n β (B 0)) (square a' (L ^ 0)) q)) = 0 := by
      funext q
      have key : ∀ a' : Site R R, meanDir q (square a' (L ^ 0)) -
          α β 0 • mobMean (mobAmplitude n β (B 0)) (square a' (L ^ 0)) q = 0 := fun a' => by
        have hq : ‖(q a' : Amb n)‖ = 1 := by simp
        rw [hα', hB0, pow_zero, square_one]
        simp [meanDir, mobMean, mobAmplitude, spinAmplitude, div_self hβ.ne']
      unfold mobAverage
      simp only [key]
      simp
    rw [this]; simp
  · obtain ⟨hc, h⟩ := h β b B Y hs k i hki hw.1 hBi hk
    refine ⟨by simpa using hc, fun a => ?_⟩
    have := h R R hw a
    have hcard (a' : Site R R) : 0 < (square a' (L ^ k)).card :=
      Finset.card_pos.2 ⟨a', by
        simp only [square, Finset.mem_image]
        exact ⟨(0, 0), by simp [Nat.pow_pos (NeZero.pos L)], by simp⟩⟩
    refine (le_of_eq ?_).trans (this.trans (le_of_eq ?_))
    · congr 1
      funext q
      congr 1
      funext a'
      rw [dir_mean _ (hcard a') q hamp]
    · congr 1
      rw [div_eq_mul_inv, Real.rpow_neg hBk.le]
      norm_cast

theorem MobTrialRadial.proof_of (hRed : MobRadialReduction.Stmt) : MobTrialRadial.Stmt :=
  trial_radial_of (MobRadial.proof_of hRed)

end

end SigmaModel
