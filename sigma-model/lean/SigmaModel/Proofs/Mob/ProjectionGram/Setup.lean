module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import SigmaModel.Proofs.Mob.ProjectionGram.PathInput
public import SigmaModel.Proofs.Loc.PrefixExtension.Margin
public import SigmaModel.Proofs.Mob.Nested.Admission
public import SigmaModel.Proofs.Loc.Score.Scales

/-! Uniform thresholds and the admitted rectangular history, L5149–L5150 and L5284. -/

public section

open Filter Real
open scoped NNReal

namespace SigmaModel.MobProjectionGramAux

theorem scalar_threshold {c : ℝ} (hc : 0 < c) :
    ∃ T : ℝ, 1 < T ∧ ∀ b ≥ T,
      3*c*mobEpsilon b ≤ 1/2 ∧ (1+Real.log b)^2/b ≤ 4*mobEpsilon b^2 := by
  have hε : ∀ᶠ b : ℝ in atTop, mobEpsilon b < (6*c)⁻¹ :=
    (tendsto_rpow_neg_atTop (by norm_num : 0 < (1/3:ℝ))).eventually
      (gt_mem_nhds (by positivity))
  have hlog := LocScore.logPower_eventually_le 2 (a := 1/3) (ε := 1)
    (by norm_num) (by norm_num)
  have hlog1 := LocScore.eventual_log_ge 1
  obtain ⟨T,hT⟩ := eventually_atTop.mp (hε.and (hlog.and hlog1))
  refine ⟨max 2 T, by linarith [le_max_left (2:ℝ) T], fun b hb => ?_⟩
  obtain ⟨he,hl,hl1⟩ := hT b ((le_max_right _ _).trans hb)
  have hb' : 0 < b := by linarith [le_max_left (2:ℝ) T]
  have hε' : 3*c*mobEpsilon b ≤ 1/2 := by
    have hh := mul_le_mul_of_nonneg_left he.le (show 0 ≤ 3*c by positivity)
    have hins : 3*c*(6*c)⁻¹ = 1/2 := by field_simp; norm_num
    linarith
  have hl' : Real.log b ^ (2:ℕ) ≤ b ^ (1/3:ℝ) := by
    simpa only [Real.rpow_two, one_mul] using hl
  refine ⟨hε', ?_⟩
  rw [epsilon_sq hb']
  apply (div_le_iff₀ hb').mpr
  have hp : (1+Real.log b)^2 ≤ 4*(Real.log b)^2 := by nlinarith
  have heq : 4 * b ^ (-(2/3:ℝ)) * b = 4*b^(1/3:ℝ) := by
    rw [mul_assoc]
    conv_lhs => arg 2; arg 2; rw [← Real.rpow_one b]
    rw [← Real.rpow_add hb']
    norm_num
  rw [heq]
  exact hp.trans (mul_le_mul_of_nonneg_left hl' (by norm_num))

theorem tower_embeddings {L J t w : ℕ} (hL : 1 ≤ L) (ht : 1 ≤ t) (hw : 1 ≤ w) :
    (∀ k ≤ J, L^k ≤ towerSide L t J 0 ∧ L^k ≤ towerSide L w J 0) ∧
    (∀ l k, l ≤ k → k ≤ J → L^(k-l) ≤ towerSide L t J l ∧
      L^(k-l) ≤ towerSide L w J l) := by
  constructor
  · intro k hk
    unfold towerSide
    rw [Nat.sub_zero]
    exact ⟨(Nat.pow_le_pow_right hL hk).trans (Nat.le_mul_of_pos_right _ (by omega)),
      (Nat.pow_le_pow_right hL hk).trans (Nat.le_mul_of_pos_right _ (by omega))⟩
  · intro l k hl hk
    unfold towerSide
    exact ⟨(Nat.pow_le_pow_right hL (by omega)).trans (Nat.le_mul_of_pos_right _ (by omega)),
      (Nat.pow_le_pow_right hL (by omega)).trans (Nat.le_mul_of_pos_right _ (by omega))⟩

theorem moment_parameters {p c γ : ℝ} (hp : 1 ≤ p) (hc : 0 < c) (hγ : 0 < γ) :
    ∃ (m : ℕ) (E : ℝ) (q : ℝ≥0), p ≤ (m:ℝ) ∧ 1 ≤ m ∧ 1 ≤ E ∧ 6*c ≤ E*γ ∧
      1 ≤ q ∧ 3*(2*E*(4*m))+3 ≤ (q:ℝ) ∧ 2*(m:ℝ) ≤ q ∧ 2 ≤ 4*(q:ℝ) := by
  let m := ⌈p⌉₊
  have hpm : p ≤ (m:ℝ) := Nat.le_ceil _
  have hm1 : 1 ≤ m := by exact_mod_cast (show 1 ≤ (m:ℝ) by linarith)
  let E := 1 + 6*c/γ
  have hE : 1 ≤ E := by dsimp [E]; linarith [div_nonneg (by positivity : 0 ≤ 6*c) hγ.le]
  have hEg : 6*c ≤ E*γ := by
    dsimp [E]
    rw [add_mul, one_mul, div_mul_cancel₀ _ hγ.ne']
    linarith
  let q : ℝ≥0 := (3*(2*E*(4*(m:ℝ)))+3+2*m).toNNReal
  have hq' : (q:ℝ) = 3*(2*E*(4*(m:ℝ)))+3+2*m := by
    apply Real.coe_toNNReal
    positivity
  have hq : 1 ≤ q := by
    change (1:ℝ) ≤ (q:ℝ)
    rw [hq']
    nlinarith [mul_nonneg (by linarith : 0 ≤ E) (Nat.cast_nonneg (α := ℝ) m)]
  have hqbig : 3*(2*E*(4*m))+3 ≤ (q:ℝ) := by
    rw [hq']
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hqtwo : 2*(m:ℝ) ≤ q := by
    rw [hq']
    nlinarith [mul_nonneg (by linarith : 0 ≤ E) (Nat.cast_nonneg (α := ℝ) m)]
  have hq2 : 2 ≤ 4*(q:ℝ) := by
    have hqR : (1:ℝ) ≤ q := by exact_mod_cast hq
    linarith
  exact ⟨m,E,q,hpm,hm1,hE,hEg,hq,hqbig,hqtwo,hq2⟩

theorem lower_window {n L N j t w : ℕ} {β Pper : ℝ} {B : ℕ → ℝ}
    (hn : 3 ≤ n) (hL : 2 ≤ L) (hB1 : 1 ≤ B j) (hPper : 0 ≤ Pper)
    (hBmargin : 2 * stiffGamma n L * Pper ≤ B j * Real.log L)
    (hrem : ∀ k ≤ j, IsRemaining n β ((L:ℝ)^k) (B k))
    (window : MobRectWindow L N j t w (B j) Pper) :
    ∀ k ≤ j, MobRectWindow L N k t w (B k) Pper := by
  intro k hk
  have hpow : L^k ≤ L^j := Nat.pow_le_pow_right (by omega) hk
  refine ⟨hk.trans window.1, window.2.1, window.2.2.1,
    (Nat.mul_le_mul_left 2 hpow).trans window.2.2.2.1,
    hpow.trans window.2.2.2.2.1, ?_⟩
  exact SpinPredictionBounds.margin_down hn hL (hrem k hk) (hrem j le_rfl)
    hk hB1 hPper hBmargin window.2.2.2.2.2

theorem positive_factor {d t : ℕ} [NeZero t] (hd : d ∣ t) :
    ∃ t', 0 < t' ∧ t = d*t' := by
  obtain ⟨t', ht'⟩ := hd
  refine ⟨t', ?_, ht'⟩
  by_contra! hh
  rw [Nat.eq_zero_of_le_zero hh, mul_zero] at ht'
  exact (NeZero.ne t) ht'

end SigmaModel.MobProjectionGramAux
