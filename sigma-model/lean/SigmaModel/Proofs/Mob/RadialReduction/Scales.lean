module

public import SigmaModel.Proofs.Spin.Prediction.PeriodScales
public import SigmaModel.Proofs.Loc.Score.Scales

/-!
# Scalar scales of the radial reduction
L5186–L5191 and L5237–L5240. The backward reference depth and the forward
averaging gap have logarithmic length, with uniform strength comparisons.
-/

public section

namespace SigmaModel.MobRadialReduction

open Real SpinPredictionBounds

/-- Turning a logarithmic depth into the required power of strength. -/
theorem pow_of_log_gap {L : ℕ} (hL : 2 ≤ L) {b M : ℝ} (hb : 0 < b)
    {d : ℕ} (h : M*Real.log b ≤ (d:ℝ)*Real.log L) :
    b^M ≤ (L:ℝ)^d := by
  have hl : (0:ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  apply (Real.strictMonoOn_log.le_iff_le (rpow_pos_of_pos hb _) (pow_pos hl _)).mp
  rw [Real.log_rpow hb,Real.log_pow]
  exact h

/-- The start of the polynomial prediction in L5188. When it is positive the
reference comparison gains the full requested inverse power. -/
theorem reference_depth {L : ℕ} (hL : 2 ≤ L) {b M : ℝ} (hb : 1 < b)
    (hM : 0 < M) (i : ℕ) :
    let l := i-⌈M*Real.log b/Real.log L⌉₊
    l ≤ i ∧ ((i-l:ℕ):ℝ) ≤ M*Real.log b/Real.log L+1 ∧
      (l = 0 ∨ b^M ≤ (L:ℝ)^(i-l)) := by
  intro l
  have hl : 0 < Real.log L := Real.log_pos (by exact_mod_cast (show 1 < L by omega))
  have hd : 0 ≤ M*Real.log b/Real.log L :=
    div_nonneg (mul_nonneg hM.le (Real.log_nonneg hb.le)) hl.le
  refine ⟨Nat.sub_le _ _,?_,?_⟩
  · have hh : i-l ≤ ⌈M*Real.log b/Real.log L⌉₊ := by dsimp [l]; omega
    exact (by exact_mod_cast hh : ((i-l:ℕ):ℝ) ≤ ⌈M*Real.log b/Real.log L⌉₊).trans
      (Nat.ceil_lt_add_one hd).le
  · by_cases h : l = 0
    · exact Or.inl h
    apply Or.inr
    have hh : i-l = ⌈M*Real.log b/Real.log L⌉₊ := by dsimp [l] at *; omega
    apply pow_of_log_gap hL (zero_lt_one.trans hb)
    rw [hh]
    exact (div_le_iff₀ hl).mp (Nat.le_ceil _)

/-- Large strengths on a logarithmic interval are comparable, by the uniform
increment bound. The threshold does not depend on the running strength ratio. -/
theorem logarithmic_strength_comparison {n L : ℕ} (hn : 3 ≤ n) (hL : 2 ≤ L)
    (K c : ℝ) (hc : 0 ≤ c) :
    ∃ b₀ : ℝ, 1 < b₀ ∧ ∀ b ≥ b₀, ∀ (i u : ℕ) (β B B' : ℝ),
      IsRemaining n β ((L:ℝ)^i) b →
      IsRemaining n β ((L:ℝ)^u) B →
      1 ≤ B → |B'-B| ≤ K →
      ((i-u:ℕ):ℝ)+((u-i:ℕ):ℝ) ≤ c*Real.log b →
      b/2 ≤ B' ∧ B' ≤ 2*b := by
  have hg := gamma_pos hn hL
  have hT := LocScore.logPower_eventually_le 1 (a := 1/2) (ε := 1)
    (by norm_num) zero_lt_one
  obtain ⟨t,ht⟩ := Filter.eventually_atTop.1 hT
  let b₀ := max (max t 2) (max (16*(2*stiffGamma n L*c)^2) (4*K))
  refine ⟨b₀,(by norm_num : (1:ℝ) < 2).trans_le
    ((le_max_right _ _).trans (le_max_left _ _)),?_⟩
  intro b hb i u β B B' hbi hBu hB hcomp hgap
  have hb₂ : 2 ≤ b := (le_max_right _ _).trans ((le_max_left _ _).trans hb)
  have hlog := ht b ((le_max_left _ _).trans ((le_max_left _ _).trans hb))
  have hlog' : Real.log b ≤ Real.sqrt b := by
    simpa [Real.rpow_one,Real.sqrt_eq_rpow] using hlog
  have hsq : 16*(2*stiffGamma n L*c)^2 ≤ b :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hb)
  have hroot : 4*(2*stiffGamma n L*c) ≤ Real.sqrt b := by
    apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (by linarith : 0 ≤ b)]
    nlinarith
  have hdist : |B-b| ≤ b/4 := by
    have hdelta : |B-b| ≤ 2*stiffGamma n L*c*Real.log b := by
      rcases le_total i u with h | h
      · have hs := remaining_spacing hn hL hbi hBu h hB
        have hanti := remaining_anti hn hL hbi hBu h
        rw [abs_of_nonpos (sub_nonpos.mpr hanti),neg_sub]
        exact hs.2.trans (by
          have hgap' : ((u-i:ℕ):ℝ) ≤ c*Real.log b := by
            linarith [Nat.cast_nonneg (α := ℝ) (i-u)]
          nlinarith [mul_le_mul_of_nonneg_left hgap' (by positivity : 0 ≤ 2*stiffGamma n L)])
      · have hs := remaining_spacing hn hL hBu hbi h (by linarith)
        have hanti := remaining_anti hn hL hBu hbi h
        rw [abs_of_nonneg (sub_nonneg.mpr hanti)]
        exact hs.2.trans (by
          have hgap' : ((i-u:ℕ):ℝ) ≤ c*Real.log b := by
            linarith [Nat.cast_nonneg (α := ℝ) (u-i)]
          nlinarith [mul_le_mul_of_nonneg_left hgap' (by positivity : 0 ≤ 2*stiffGamma n L)])
    refine hdelta.trans ?_
    have h₁ := mul_le_mul_of_nonneg_left hlog' (by positivity : 0 ≤ 2*stiffGamma n L*c)
    have h₂ := mul_le_mul_of_nonneg_right hroot (Real.sqrt_nonneg b)
    nlinarith only [h₁,h₂,Real.sq_sqrt (by linarith : 0 ≤ b)]
  obtain ⟨hlo,hhi⟩ := abs_le.mp hdist
  obtain ⟨hlo',hhi'⟩ := abs_le.mp hcomp
  have hK' : 4*K ≤ b := (le_max_right _ _).trans ((le_max_right _ _).trans hb)
  constructor <;> linarith

end SigmaModel.MobRadialReduction
