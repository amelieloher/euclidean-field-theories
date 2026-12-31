module

public import KPZ.Statements.Sec09a.Concentration
import KPZ.Proofs.Sec09a.LongFlat.GrowthMax
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Passages after a new ratio maximum

The estimates from maximality and the passage to `256h` in the positive lower-power case of
Step 3 of the proof of Lemma 9.13.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace KPZ.LongFlat

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {η : Mollifier} {d v : ℝ} {ξ : NoiseSpace ⊤ → Ω → ℝ}

theorem one_le_hatGrowthSize (t : ℝ) : 1 ≤ hatGrowthSize η d v P ξ t :=
  (le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans (le_max_left _ _)

theorem hatGrowthSize_le_at_ratioMax {δ t : ℝ} {r j : ℕ}
    (hr : IsRatioMax η d v P ξ δ r t) (hj : 4 ≤ j) (hjt : (j : ℝ) ≤ t) :
    hatGrowthSize η d v P ξ j ≤ hatGrowthSize η d v P ξ r * ((j : ℝ) / r) ^ δ := by
  have hj₀ : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  have hr₀ : (0 : ℝ) < r := by exact_mod_cast (show 0 < r from (by decide : 0 < 4).trans_le hr.1)
  have h := (div_le_iff₀ (Real.rpow_pos_of_pos hj₀ δ)).1 (hr.2.2 j hj hjt)
  rw [Real.div_rpow hj₀.le hr₀.le]
  exact h.trans_eq (by ring)

theorem pow_le_hatGrowthSize_ratioMax {δ t : ℝ} {r : ℕ}
    (hr : IsRatioMax η d v P ξ δ r t) :
    ((r : ℝ) / 4) ^ δ ≤ hatGrowthSize η d v P ξ r := by
  have hr₄ : (4 : ℝ) ≤ r := by exact_mod_cast hr.1
  have hr₀ : (0 : ℝ) < r := by linarith
  have h := (one_le_hatGrowthSize (η := η) (P := P) (ξ := ξ) (d := d) (v := v) 4).trans
    (hatGrowthSize_le_at_ratioMax hr (j := 4) le_rfl (by exact_mod_cast hr₄.trans hr.2.1))
  have hh : (1 : ℝ) ≤ hatGrowthSize η d v P ξ r * ((4 : ℝ) / r) ^ δ := h
  have hp := Real.rpow_pos_of_pos (div_pos (by norm_num : (0 : ℝ) < 4) hr₀) δ
  have hg := (div_le_iff₀ hp).2 (by simpa only [mul_assoc, one_mul] using hh)
  rw [one_div, ← Real.inv_rpow (by positivity : 0 ≤ (4 : ℝ) / r), inv_div] at hg
  exact hg

/-- A new maximum of the ratio is followed by a passage to `256 Â(r)` within a
bounded time factor for the fixed exponent `δ`. -/
theorem passageAfterRatioMax (hconc : Concentration.Stmt) (hhigh : HighValueAtNewMax.Stmt)
    (η : Mollifier) (Cw δ : ℝ) (hCw : 1 ≤ Cw) (hδ : 0 < δ) (hδ' : δ < 1 / 100) :
    ∃ C R : ℝ, 1 ≤ C ∧ 4 ≤ R ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
    ∀ d v : ℝ, TwoSidedWindow Cw d v → ∀ r : ℕ, R ≤ r →
    IsRatioMax η d v P ξ δ r r →
    ∃ j : ℕ, 4 ≤ j ∧ (j : ℝ) ≤ C * r ∧ 256 * hatGrowthSize η d v P ξ r <
      hatGrowthSize η d v P ξ j := by
  obtain ⟨C₀, _, α₀, hC₀, _, hα₀, hconc⟩ := hconc η Cw hCw 256 (by norm_num)
  obtain ⟨c, s₀, hc, hhigh⟩ := hhigh η Cw hCw δ hδ hδ' 514 (by norm_num)
  let α := max α₀ (1 - Real.log c)
  have hα : 0 < α := hα₀.trans_le (le_max_left _ _)
  have hcα : Real.exp (-α) < c := by
    rw [← Real.exp_log hc, Real.exp_lt_exp]
    linarith only [le_max_right α₀ (1 - Real.log c)]
  have he : Tendsto (fun r : ℝ => (r / 4) ^ δ) atTop atTop := by
    apply (tendsto_rpow_atTop hδ).comp
    simp only [div_eq_mul_inv]
    exact Tendsto.atTop_mul_const (by norm_num) tendsto_id
  obtain ⟨R, hR⟩ := eventually_atTop.1 (he.eventually_ge_atTop (α * C₀))
  let C := 2 + 2 * Real.exp (3 * α)
  refine ⟨C, max 4 (max R s₀), by dsimp only [C]; linarith [Real.exp_pos (3 * α)],
    le_max_left _ _, ?_⟩
  intro Ω _ P _ ξ hξ d v hw r hr hmax
  let h := hatGrowthSize η d v P ξ r
  have h₁ : 1 ≤ h := one_le_hatGrowthSize _
  have hαh : α ≤ h / C₀ := (le_div_iff₀ hC₀).2
    ((hR r (((le_max_left _ _).trans (le_max_right _ _)).trans hr)).trans
      (pow_le_hatGrowthSize_ratioMax hmax))
  have hh := hhigh Ω P ξ hξ d v hw r (((le_max_right _ _).trans (le_max_right _ _)).trans hr) hmax
  let U := (r : ℝ) + 2 * (⌈(r : ℝ) * Real.exp (3 * α)⌉ : ℝ)
  have hu : ∃ j : ℕ, 4 ≤ j ∧ (j : ℝ) ≤ U ∧ 256 * h < hatGrowthSize η d v P ξ j := by
    by_contra! hcap
    have hu := (hconc Ω P ξ hξ d v hw r hmax.1 h α h₁ (le_max_left _ _) hαh hcap).1
    have hhsub : {ω | velocity η d v P ξ * r + 514 * h ≤ twoEndedHeight η d v ξ 0 r 0 0 ω} ⊆
        {ω | velocity η d v P ξ * r + (2 * 256 + 1) * h < twoEndedHeight η d v ξ 0 r 0 0 ω} := by
      intro ω hω
      change velocity η d v P ξ * r + 514 * h ≤ twoEndedHeight η d v ξ 0 r 0 0 ω at hω
      change velocity η d v P ξ * r + (2 * 256 + 1) * h < twoEndedHeight η d v ξ 0 r 0 0 ω
      linarith only [hω, h₁]
    exact hcα.not_ge (hh.trans ((measureReal_mono hhsub).trans hu))
  obtain ⟨j, hj, hjU, hjh⟩ := hu
  have hr₄ : (4 : ℝ) ≤ r := by exact_mod_cast hmax.1
  have huC : U ≤ C * r := by
    dsimp only [U, C]
    rw [add_mul, mul_assoc, mul_comm (Real.exp (3 * α)) (r : ℝ)]
    linarith only [Int.ceil_lt_add_one ((r : ℝ) * Real.exp (3 * α)), hr₄]
  exact ⟨j, hj, hjU.trans huC, hjh⟩

end KPZ.LongFlat
