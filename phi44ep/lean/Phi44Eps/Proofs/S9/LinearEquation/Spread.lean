module

public import Phi44Eps.Proofs.S9.LinearEquation.Swap
public import Phi44Eps.Proofs.S9.LinearEquation.Tail
import Phi44Eps.Proofs.S10.Calculus.Transport

/-!
# The propagation of a function of the centres

Paper `paper/phi44eps.tex`, Step 1 of the proof of Theorem 9.10 (lines 3246–3263). `spread c ρ G p = ∫ ∏ e^{-c|ρ b_i - p_i|} G(b) db` is the integral over the centres `b` in e.src.prop. If `G` is invariant under common translations, then
`∫ spread c ρ G ≤ C ρ⁻³ ∫ G` for the integrals over the centres with the first one at the origin (`exists_lintegral_spread_le`): the integral over `b₁` for fixed differences costs `ρ⁻³`.
-/

public section

open MeasureTheory Finset
open scoped ENNReal

namespace Phi44Eps.Proofs.LinearEq

variable {l : ℕ}

/-- `G` does not change under common translations. -/
@[expose] def Invariant (G : (Fin l → Space) → ℝ≥0∞) : Prop := ∀ a (x : Space), G (fun i => a i + x) = G a

/-- An integral over all configurations with a weight at the point with the index `j`. -/
theorem lintegral_pin (j : Fin l) {η : Space → ℝ≥0∞} (hη : Measurable η) {G : (Fin l → Space) → ℝ≥0∞} (hG : Measurable G) (hi : Invariant G) :
    ∫⁻ a, η (a j) * G a = (∫⁻ x, η x) * ∫⁻ a, G a ∂pinnedVolume l := by
  have hm : Measurable fun a : Fin l → Space => η (a j) * G a := (hη.comp (measurable_pi_apply j)).mul hG
  rw [KernelNorm.lintegral_eq_pinned (Nat.zero_lt_of_lt j.2) hm, ← lintegral_const_mul _ hG]
  refine lintegral_congr fun a => ?_
  simp only [hi a]
  have hs : Measurable fun x : Space => η (a j + x) := hη.comp (by fun_prop)
  rw [lintegral_mul_const _ hs, lintegral_add_left_eq_self η (a j)]

/-- `∫ ∏ e^{-c|ρ b_i - p_i|} G(b) db`. -/
@[expose] noncomputable def spread (c ρ : ℝ) (G : (Fin l → Space) → ℝ≥0∞) (p : Fin l → Space) : ℝ≥0∞ := ∫⁻ b, (∏ i, tail c (ρ • b i - p i)) * G b

private theorem measurable_prod_tail (c ρ : ℝ) : Measurable fun q : (Fin l → Space) × (Fin l → Space) => ∏ i, tail c (ρ • q.2 i - q.1 i) :=
  Finset.measurable_prod _ fun i _ => (measurable_tail c).comp (by fun_prop)

theorem measurable_spread (c ρ : ℝ) {G : (Fin l → Space) → ℝ≥0∞} (hG : Measurable G) : Measurable (spread c ρ G) :=
  ((measurable_prod_tail c ρ).mul (hG.comp measurable_snd)).lintegral_prod_right'

theorem slow_spread {c : ℝ} (hc : 0 ≤ c) (ρ : ℝ) (G : (Fin l → Space) → ℝ≥0∞) : Slow (ENNReal.ofReal (Real.exp c) ^ l) (spread c ρ G) := by
  intro a a' h
  rw [spread, spread, ← lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
  refine lintegral_mono fun b => ?_
  rw [← mul_assoc]
  refine mul_le_mul_left ?_ _
  calc _ ≤ ∏ i, ENNReal.ofReal (Real.exp c) * tail c (ρ • b i - a' i) := prod_le_prod fun i _ => tail_near hc (by rw [sub_sub_sub_cancel_left, norm_sub_rev]; exact h i)
    _ = _ := by rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]

theorem spread_shift {c ρ : ℝ} (hρ : 0 < ρ) {G : (Fin l → Space) → ℝ≥0∞} (hi : Invariant G) : Invariant (spread c ρ G) := by
  intro p x
  rw [spread, ← lintegral_add_right_eq_self _ fun _ => ρ⁻¹ • x]
  refine lintegral_congr fun b => ?_
  rw [show (b + fun _ => ρ⁻¹ • x) = fun i => b i + ρ⁻¹ • x from rfl, hi b]
  simp only [smul_add, smul_inv_smul₀ hρ.ne', add_sub_add_right_eq_sub]

private theorem tail_split {c : ℝ} (hc : 0 < c) (j : Fin l) (y p : Fin l → Space) : tail c (p j) * ∏ i, tail c (y i - p i) ≤ tail (c / 2) (y j) * ∏ i, tail (c / 2) (y i - p i) := by
  rw [← mul_prod_erase univ (fun i => tail c (y i - p i)) (mem_univ j), ← mul_prod_erase univ (fun i => tail (c / 2) (y i - p i)) (mem_univ j), ← mul_assoc, ← mul_assoc]
  refine mul_le_mul' ?_ (prod_le_prod fun i _ => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)))))
  simp only [tail]
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← Real.exp_add]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  have h3 : ‖y j‖ ≤ ‖p j‖ + ‖y j - p j‖ := by simpa using norm_add_le (p j) (y j - p j)
  have h4 := mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ c / 2)
  have h5 := mul_nonneg hc.le (norm_nonneg (p j))
  linarith

private theorem weighted_spread_le {c : ℝ} (hc : 0 < c) (ρ : ℝ) (j : Fin l) {G : (Fin l → Space) → ℝ≥0∞} (hG : Measurable G) {B : ℝ≥0∞} (hB : B ≠ ⊤)
    (h : ∀ y : Fin l → Space, ∫⁻ p : Fin l → Space, ∏ i, tail (c / 2) (y i - p i) = B) :
    ∫⁻ p, tail c (p j) * spread c ρ G p ≤ B * ∫⁻ b : Fin l → Space, tail (c / 2) (ρ • b j) * G b := by
  have h1 (p : Fin l → Space) : tail c (p j) * spread c ρ G p = ∫⁻ b : Fin l → Space, tail c (p j) * (∏ i, tail c (ρ • b i - p i)) * G b := by
    rw [spread, ← lintegral_const_mul' _ _ (tail_ne_top _ _)]
    exact lintegral_congr fun b => (mul_assoc _ _ _).symm
  have hm1 : Measurable fun q : (Fin l → Space) × (Fin l → Space) => tail c (q.1 j) := (measurable_tail c).comp (by fun_prop)
  have hm2 : Measurable fun q : (Fin l → Space) × (Fin l → Space) => tail c (q.1 j) * (∏ i, tail c (ρ • q.2 i - q.1 i)) * G q.2 := (hm1.mul (measurable_prod_tail c ρ)).mul (hG.comp measurable_snd)
  have h2 (b : Fin l → Space) : ∫⁻ p : Fin l → Space, tail c (p j) * (∏ i, tail c (ρ • b i - p i)) * G b ≤ B * (tail (c / 2) (ρ • b j) * G b) := by
    have hm : Measurable fun p : Fin l → Space => ∏ i, tail (c / 2) (ρ • b i - p i) := Finset.measurable_prod _ fun i _ => (measurable_tail _).comp (by fun_prop)
    rw [← h fun i => ρ • b i, ← lintegral_mul_const _ hm]
    exact lintegral_mono fun p => (mul_le_mul_left (tail_split hc j (fun i => ρ • b i) p) (G b)).trans_eq (by ring)
  simp only [h1]
  rw [lintegral_lintegral_swap hm2.aemeasurable, ← lintegral_const_mul' _ _ hB]
  exact lintegral_mono h2

/-- **(e.src.prop)**: the integral of `spread c ρ G` over the centres costs a factor `ρ⁻³`. -/
theorem exists_lintegral_spread_le (l : ℕ) (hl : 1 ≤ l) {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ ρ : ℝ, 0 < ρ → ∀ G : (Fin l → Space) → ℝ≥0∞, Measurable G → Invariant G → ∫⁻ p, spread c ρ G p ∂pinnedVolume l ≤ ENNReal.ofReal (C * (ρ ^ 3)⁻¹) * ∫⁻ b, G b ∂pinnedVolume l := by
  have hT := tailInt_pos
  obtain ⟨T, hT0, hTe⟩ : ∃ T : ℝ, 0 < T ∧ ∫⁻ z, tail c z = ENNReal.ofReal T := ⟨_, by positivity, lintegral_tail hc⟩
  obtain ⟨T', hT0', hTe'⟩ : ∃ T' : ℝ, 0 < T' ∧ ∀ y : Fin l → Space, ∫⁻ p : Fin l → Space, ∏ i, tail (c / 2) (y i - p i) = ENNReal.ofReal T' := by
    refine ⟨(((c / 2) ^ 3)⁻¹ * tailInt) ^ l, by positivity, fun y => ?_⟩
    rw [lintegral_prod_tail (half_pos hc), ENNReal.ofReal_pow (by positivity)]
  refine ⟨T⁻¹ * (T' * (((c / 2) ^ 3)⁻¹ * tailInt)), by positivity, fun ρ hρ G hG hi => ?_⟩
  let j : Fin l := ⟨0, hl⟩
  have h1 := lintegral_pin j (measurable_tail c) (measurable_spread c ρ hG) (spread_shift hρ hi)
  rw [hTe] at h1
  have h7 (x : Space) : tail (c / 2) (ρ • x) = tail (c / 2 * ρ) x := by
    simp only [tail]
    rw [norm_smul, Real.norm_of_nonneg hρ.le, mul_assoc]
  have h6 := weighted_spread_le hc ρ j hG ENNReal.ofReal_ne_top hTe'
  have h8 := lintegral_pin j (measurable_tail (c / 2 * ρ)) hG hi
  simp only [h7] at h6
  rw [lintegral_tail (by positivity)] at h8
  rw [h1, h8] at h6
  have h9 : ENNReal.ofReal T ≠ 0 := (ENNReal.ofReal_pos.2 hT0).ne'
  have h10 : ENNReal.ofReal (T⁻¹ * (T' * (((c / 2) ^ 3)⁻¹ * tailInt)) * (ρ ^ 3)⁻¹) = (ENNReal.ofReal T)⁻¹ * (ENNReal.ofReal T' * ENNReal.ofReal (((c / 2 * ρ) ^ 3)⁻¹ * tailInt)) := by
    rw [← ENNReal.ofReal_inv_of_pos hT0, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), mul_pow, mul_inv]
    congr 1
    ring
  rw [h10, mul_assoc, mul_assoc]
  calc _ = (ENNReal.ofReal T)⁻¹ * (ENNReal.ofReal T * ∫⁻ p, spread c ρ G p ∂pinnedVolume l) := by rw [← mul_assoc, ENNReal.inv_mul_cancel h9 ENNReal.ofReal_ne_top, one_mul]
    _ ≤ _ := mul_le_mul_right h6 _

end Phi44Eps.Proofs.LinearEq
