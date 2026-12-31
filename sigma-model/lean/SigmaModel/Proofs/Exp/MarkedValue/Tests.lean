module

public import SigmaModel.Statements.Exp.Weights
public import SigmaModel.Proofs.Obs.FreeStep.Grid

/-!
# Compulsory profile and chart estimates for MarkedValue (L1566–L1575)
-/

public section

namespace SigmaModel.MarkedValue

open Classical Finset

private theorem cutoff_range (a b z : ℝ) :
    0 ≤ Bg.descendingCutoff a b z ∧ Bg.descendingCutoff a b z ≤ 1 := by
  unfold Bg.descendingCutoff
  constructor <;> linarith [Real.smoothTransition.nonneg ((z-a)/(b-a)),
    Real.smoothTransition.le_one ((z-a)/(b-a))]

private theorem cutoff_lower {a b d : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (h : 1 - Bg.descendingCutoff (a ^ 2) (b ^ 2) (d ^ 2) ≠ 0) (hd : 0 ≤ d) :
    a ≤ d := by
  by_contra! hda
  have hab' := (sq_lt_sq₀ ha (ha.trans hab.le)).2 hab
  have hd' := (sq_le_sq₀ hd ha).2 hda.le
  have hq : (d ^ 2 - a ^ 2) / (b ^ 2 - a ^ 2) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hd') (sub_nonneg.mpr hab'.le)
  exact h (by simp [Bg.descendingCutoff, Real.smoothTransition.zero_of_nonpos hq])

private theorem cutoff_upper {a b d : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (h : Bg.descendingCutoff (a ^ 2) (b ^ 2) (d ^ 2) ≠ 0) (hd : 0 ≤ d) :
    d < b := by
  by_contra! hbd
  have hab' := (sq_lt_sq₀ ha (ha.trans hab.le)).2 hab
  have hq : 1 ≤ (d ^ 2 - a ^ 2) / (b ^ 2 - a ^ 2) := by
    apply (le_div_iff₀ (sub_pos.mpr hab')).2
    linarith [(sq_le_sq₀ (ha.trans hab.le) hd).2 hbd]
  exact h (by simp [Bg.descendingCutoff, Real.smoothTransition.one_of_one_le hq])

private theorem mul_le_one_of_bounds {a b : ℝ} (ha : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1) :
    a * b ≤ 1 := (mul_le_mul_of_nonneg_right ha hb).trans (by simpa using hb')

private theorem selector_range (r : ℝ) : 0 ≤ selector r ∧ selector r ≤ 1 := by
  unfold selector
  split_ifs <;> try norm_num
  have h₁ := Real.exp_pos (-1 / (r - 1 / 2))
  have h₂ := Real.exp_pos (-1 / (3 / 4 - r))
  exact ⟨by positivity, (div_le_one (by positivity)).2 (by linarith)⟩

section
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
variable {X : StepOn 𝕜 n G G'} {s : StepState n G G'}
variable {act : Finset (EdgeOf G)} {A : G' → Option Lattice}

private theorem choice_range {A₀ : ℕ → ℝ} (hg : X.g.IsRegular A₀)
    (hA : ∀ Y k, A Y = some k → k ∈ X.g.block) (Y : G') :
    0 ≤ X.choiceWeight A s.q Y ∧ X.choiceWeight A s.q Y ≤ 1 := by
  unfold StepOn.choiceWeight
  dsimp only
  split
  · exact selector_range _
  · rename_i k hk
    have hw := FreeStep.weight_nonneg hg k
    have hle : X.g.weight k ≤ 1 := by
      rw [← FreeStep.weight_sum hg]
      exact single_le_sum (fun i _ => FreeStep.weight_nonneg hg i) (hA Y k hk)
    have h := selector_range ‖X.g.mean fun k => (s.q (X.T.siteOf X.g X.T' Y k) : Amb n)‖
    exact ⟨mul_nonneg (by linarith [h.2]) hw,
      mul_le_one_of_bounds (by linarith [h.1]) hw hle⟩

private theorem profile_range (a : EdgeOf G ⊕ G') :
    0 ≤ X.profile s.q s.V (X.chosen A s.q) a ∧
      X.profile s.q s.V (X.chosen A s.q) a ≤ 1 := by
  cases a <;> exact cutoff_range _ _ _

theorem tests_range {A₀ : ℕ → ℝ} (hg : X.g.IsRegular A₀)
    (hA : ∀ Y k, A Y = some k → k ∈ X.g.block) :
    0 ≤ X.markTests s act A ∧ X.markTests s act A ≤ 1 := by
  unfold StepOn.markTests
  dsimp only
  apply And.intro
  · apply mul_nonneg (mul_nonneg (prod_nonneg ?_) (prod_nonneg ?_)) (prod_nonneg ?_)
    · intro e _
      have h := profile_range (X := X) (s := s) (A := A) (Sum.inl e)
      split_ifs <;> nlinarith [h.1, h.2]
    · intro Y _
      have h := profile_range (X := X) (s := s) (A := A) (Sum.inr Y)
      have hw := choice_range (s := s) hg hA Y
      split_ifs <;> exact mul_nonneg (by linarith [h.1, h.2]) hw.1
    · intro f _
      split_ifs <;> norm_num
  · have h₁ : ∀ e : EdgeOf G, 0 ≤ (if Sum.inl e ∈ s.m then
        (1 - X.profile s.q s.V (X.chosen A s.q) (Sum.inl e)) *
        (if (e ∈ act ↔ X.u < ‖X.T.diff s.q e‖) then 1 else 0)
        else X.profile s.q s.V (X.chosen A s.q) (Sum.inl e)) ∧ (if Sum.inl e ∈ s.m then
        (1 - X.profile s.q s.V (X.chosen A s.q) (Sum.inl e)) *
        (if (e ∈ act ↔ X.u < ‖X.T.diff s.q e‖) then 1 else 0)
        else X.profile s.q s.V (X.chosen A s.q) (Sum.inl e)) ≤ 1 := by
      intro e
      have h := profile_range (X := X) (s := s) (A := A) (Sum.inl e)
      split_ifs <;> constructor <;> nlinarith [h.1, h.2]
    have h₂ : ∀ Y : G', 0 ≤ (if Sum.inr (Sum.inl Y) ∈ s.m then
          1 - X.profile s.q s.V (X.chosen A s.q) (Sum.inr Y)
          else X.profile s.q s.V (X.chosen A s.q) (Sum.inr Y)) *
            X.choiceWeight A s.q Y ∧
        (if Sum.inr (Sum.inl Y) ∈ s.m then
          1 - X.profile s.q s.V (X.chosen A s.q) (Sum.inr Y)
          else X.profile s.q s.V (X.chosen A s.q) (Sum.inr Y)) *
            X.choiceWeight A s.q Y ≤ 1 := by
      intro Y
      have h := profile_range (X := X) (s := s) (A := A) (Sum.inr Y)
      have hw := choice_range (s := s) hg hA Y
      split_ifs <;> exact ⟨mul_nonneg (by linarith [h.1, h.2]) hw.1,
        mul_le_one_of_bounds (by linarith [h.1, h.2]) hw.1 hw.2⟩
    refine mul_le_one_of_bounds (mul_le_one_of_bounds
      (prod_le_one₀ (fun e _ => (h₁ e).1) (fun e _ => (h₁ e).2))
      (prod_nonneg fun Y _ => (h₂ Y).1) (prod_le_one₀ (fun Y _ => (h₂ Y).1) (fun Y _ => (h₂ Y).2)))
      (prod_nonneg fun f _ => ?_) (prod_le_one₀ (fun f _ => ?_) (fun f _ => ?_)) <;>
      split_ifs <;> norm_num

theorem fine_test {e : EdgeOf G} (ht : X.markTests s act A ≠ 0)
    (hu : 0 < X.u) (he : e ∈ X.edges s.B) (hn : X.Near s.m 14 (X.T.bondPlace e)) :
    (Sum.inl e ∈ s.m → X.u / 4 ≤ ‖X.T.diff s.q e‖) ∧
      (Sum.inl e ∉ s.m → ‖X.T.diff s.q e‖ ≤ X.u / 2) := by
  unfold StepOn.markTests at ht
  have h := prod_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ht).1).1
    e (mem_filter.mpr ⟨he, hn⟩)
  constructor
  · intro hm
    rw [ite_eq_left hm] at h
    exact cutoff_lower (by positivity) (by linarith) (mul_ne_zero_iff.mp h).1 (norm_nonneg _)
  · intro hm
    rw [ite_eq_right hm] at h
    exact (cutoff_upper (by positivity) (by linarith) h (norm_nonneg _)).le

theorem block_test {Y : G'} (ht : X.markTests s act A ≠ 0)
    (hWu : 0 < X.W * X.u) (hY : Y ∈ s.B)
    (hn : X.Near s.m 14 (X.g.blockPlace (X.T'.lift Y))) :
    X.choiceWeight A s.q Y ≠ 0 ∧
      (Sum.inr (Sum.inl Y) ∈ s.m → X.W * X.u ≤ ‖(s.V Y : Amb n) - X.chosen A s.q Y‖) ∧
      (Sum.inr (Sum.inl Y) ∉ s.m →
        ‖(s.V Y : Amb n) - X.chosen A s.q Y‖ ≤ 2 * X.W * X.u) := by
  unfold StepOn.markTests at ht
  have h := mul_ne_zero_iff.mp
    (prod_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ht).1).2
    Y (mem_filter.mpr ⟨hY, hn⟩))
  refine ⟨h.2, ?_, ?_⟩
  · intro hm
    have hh := h.1
    rw [ite_eq_left hm] at hh
    exact cutoff_lower hWu.le (by linarith) hh (norm_nonneg _)
  · intro hm
    have hh := h.1
    rw [ite_eq_right hm] at hh
    exact (cutoff_upper hWu.le (by linarith) hh (norm_nonneg _)).le

theorem chosen_direction {A₀ : ℕ → ℝ} (hg : X.g.IsRegular A₀)
    (hA : ∀ Y k, A Y = some k → k ∈ X.g.block) {Y : G'}
    (ht : X.choiceWeight A s.q Y ≠ 0) :
    X.g.IsDirection (fun k => (s.q (X.T.siteOf X.g X.T' Y k) : Amb n)) (X.chosen A s.q Y) := by
  classical
  let r := ‖X.g.mean (fun k => (s.q (X.T.siteOf X.g X.T' Y k) : Amb n))‖
  cases h : A Y with
  | none =>
    left
    refine ⟨?_, by simp [StepOn.chosen, h]⟩
    by_contra! hr
    apply ht
    change (match A Y with | none => selector r | some k => (1 - selector r) * X.g.weight k) = 0
    rw [h]
    change selector r = 0
    exact ite_eq_left hr
  | some k =>
    right
    have hc : (1 - selector r) * X.g.weight k ≠ 0 := by
      simpa [StepOn.choiceWeight, h, r] using ht
    have hw := lt_of_le_of_ne (FreeStep.weight_nonneg hg k) (mul_ne_zero_iff.mp hc).2.symm
    refine ⟨?_, k, hA Y k h, hw, by simp [StepOn.chosen, h]⟩
    by_contra! hr
    have hsel : selector r = 1 := by
      unfold selector
      rw [ite_eq_right (by linarith : ¬ r ≤ 1 / 2), ite_eq_left hr]
    simp [hsel] at hc

theorem chart_factor (hKu : 0 < X.Kc * X.u) (hsmall : X.Kc * X.u ≤ 1 / 4) (x : G) :
    |X.cutA (X.turnSq s.V s.q x) * (inner ℝ (X.parent s.V x : Amb n) (s.q x))⁻¹| ≤ 2 := by
  by_cases h : X.cutA (X.turnSq s.V s.q x) = 0
  · simp [h]
  · have hq : ‖(s.q x : Amb n) - X.parent s.V x‖ < 2 * X.Kc * X.u :=
      cutoff_upper hKu.le (by linarith) h (norm_nonneg _)
    have hq' : ‖(s.q x : Amb n) - X.parent s.V x‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (by norm_num)).2 (by linarith)
    rw [norm_sub_sq_real, real_inner_comm] at hq'
    simp only [show ‖(s.q x : Amb n)‖ = 1 by simp,
      show ‖(X.parent s.V x : Amb n)‖ = 1 by simp, one_pow] at hq'
    have hinn : (1 / 2 : ℝ) ≤ inner ℝ (X.parent s.V x : Amb n) (s.q x) := by linarith
    have hp : 0 < inner ℝ (X.parent s.V x : Amb n) (s.q x) := by linarith
    have hinv := (inv_le_inv₀ hp (by norm_num : (0 : ℝ) < 1 / 2)).mpr hinn
    have hc := cutoff_range ((X.Kc * X.u) ^ 2) ((2 * X.Kc * X.u) ^ 2) (X.turnSq s.V s.q x)
    rw [abs_mul, abs_of_nonneg (show 0 ≤ X.cutA (X.turnSq s.V s.q x) from hc.1),
      abs_of_nonneg (inv_nonneg.mpr hp.le)]
    exact (mul_le_mul_of_nonneg_right hc.2 (inv_nonneg.mpr (by linarith))).trans
      (by simpa using hinv)

end

end SigmaModel.MarkedValue

