module

public import SigmaModel.Proofs.Spin.Prediction.Scales
public import SigmaModel.Proofs.Loc.Score.Scales
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Scalar estimates for the half-lag resampling window, L3832–L3842. -/

public section

open Filter
open scoped Topology

namespace SigmaModel.ResampleCoupled

/-- Remaining strengths are monotone through an admitted history. -/
theorem strength_bounds {n L : ℕ} (hn : 3 ≤ n) (hL : 2 ≤ L)
    {β M : ℝ} {B b : ℕ → ℝ} {m : ℕ}
    (hrem : ∀ i ≤ m, IsRemaining n β ((L : ℝ) ^ i) (B i))
    (hclose : ∀ i ≤ m, |b i - B i| ≤ M) (hM : 0 ≤ M)
    (hlarge : 2 * M + 2 ≤ B m) (i : ℕ) (hi : i ≤ m) :
    B m ≤ B i ∧ 1 ≤ b i ∧ B i / 2 ≤ b i ∧ b i ≤ 2 * B i := by
  have hle := SpinPredictionBounds.remaining_anti hn hL (hrem i hi) (hrem m le_rfl) hi
  obtain ⟨h1,h2⟩ := abs_le.mp (hclose i hi)
  exact ⟨hle, by linarith, by linarith, by linarith⟩

/-- In the first half of the lag, the remaining stiffness controls the full lag. -/
theorem halfLag_strength {n L : ℕ} (hn : 3 ≤ n) (hL : 2 ≤ L)
    {β M : ℝ} {B b : ℕ → ℝ} {l k i m : ℕ}
    (hrem : ∀ j ≤ m, IsRemaining n β ((L : ℝ) ^ j) (B j))
    (hclose : ∀ j ≤ m, |b j - B j| ≤ M) (hM : 0 ≤ M)
    (hlarge : 2 * M + 2 ≤ B m) (hl : l ≤ i) (hi : i ≤ l + (k-l)/2)
    (hlk : l ≤ k) (hkm : k ≤ m) :
    1 + ((k - l : ℕ) : ℝ) ≤ (1 + 4 / stiffGamma n L) * b i ∧
      b i ≤ 2 * B l ∧ B l ≤ 6 * b i := by
  have hik : i ≤ k := by omega
  have hi' := strength_bounds hn hL hrem hclose hM hlarge i (hik.trans hkm)
  have hk' := strength_bounds hn hL hrem hclose hM hlarge k hkm
  have hBk : 1 ≤ B k := by linarith [hk'.1]
  have hγ := SpinPredictionBounds.gamma_pos hn hL
  have hspace := (SpinPredictionBounds.remaining_spacing hn hL (hrem i (hik.trans hkm))
    (hrem k hkm) hik hBk).1
  have hlag : ((k-l : ℕ) : ℝ) ≤ 2 * ((k-i : ℕ) : ℝ) := by
    exact_mod_cast (show k-l ≤ 2*(k-i) by omega)
  have hbound : stiffGamma n L * ((k-l : ℕ) : ℝ) ≤ 4 * b i := by
    have ht := mul_le_mul_of_nonneg_left hlag hγ.le
    nlinarith only [ht, hspace, hi'.2.2.1, hBk]
  have hdiv : ((k-l : ℕ) : ℝ) ≤ 4 / stiffGamma n L * b i := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hγ]
    simpa only [mul_comm] using hbound
  have hBi : 1 ≤ B i := by linarith [hi'.1]
  refine ⟨?_, hi'.2.2.2.trans ?_, ?_⟩
  · rw [add_mul, one_mul]
    linarith [hi'.2.1]
  · exact mul_le_mul_of_nonneg_left (SpinPredictionBounds.remaining_anti hn hL
      (hrem l (hl.trans (hik.trans hkm))) (hrem i (hik.trans hkm)) hl) (by norm_num)
  · have hspace' := (SpinPredictionBounds.remaining_spacing hn hL
      (hrem l (hl.trans (hik.trans hkm))) (hrem i (hik.trans hkm)) hl hBi).2
    have hhalf : ((i-l : ℕ) : ℝ) ≤ ((k-i : ℕ) : ℝ) := by
      exact_mod_cast (show i-l ≤ k-i by omega)
    nlinarith only [hspace, hspace', hBk, hi'.2.2.1,
      mul_le_mul_of_nonneg_left hhalf hγ.le]

/-- The length-test bond threshold and its superpolynomial tail. -/
theorem shortBond_scales (c δ a : ℝ) (hc : 0 < c) (hδ : 0 < δ) :
    ∃ b₀ : ℝ, 1 < b₀ ∧ ∀ b ≥ b₀,
      (Real.sqrt b)⁻¹ * Real.log b ^ 8 ≤ δ ∧
      Real.exp (-c * Real.log b ^ 16) ≤ b ^ (-a) := by
  have ht := LocScore.logPower_eventually_le 8 (a := 1 / 2) (ε := δ)
    (by norm_num) hδ
  have hl := Real.tendsto_log_atTop.eventually_ge_atTop (max 1 (a / c))
  obtain ⟨T, hT⟩ := eventually_atTop.mp (ht.and hl)
  refine ⟨max 2 T, by linarith [le_max_left (2:ℝ) T], fun b hb => ?_⟩
  obtain ⟨h1,h2⟩ := hT b ((le_max_right _ _).trans hb)
  have hb' : 0 < b := by linarith [le_max_left (2:ℝ) T]
  have hlog : 1 ≤ Real.log b := (le_max_left _ _).trans h2
  refine ⟨?_, ?_⟩
  · rw [← Real.sqrt_eq_rpow, show (8 : ℝ) = (8 : ℕ) by norm_num, Real.rpow_natCast] at h1
    rw [inv_mul_eq_div, div_le_iff₀ (Real.sqrt_pos.2 hb')]
    exact h1
  · rw [Real.rpow_def_of_pos hb', Real.exp_le_exp]
    have hlog' := mul_le_mul_of_nonneg_left ((div_le_iff₀ hc).mp
      ((le_max_right _ _).trans h2)) (show 0 ≤ Real.log b by linarith)
    have hp : Real.log b ^ 2 ≤ Real.log b ^ 16 :=
      pow_le_pow_right₀ hlog (by decide)
    nlinarith only [hlog', mul_le_mul_of_nonneg_left hp hc.le]

/-- Geometric contraction through half the lag is bounded by every inverse power of the lag. -/
theorem geometric_halfLag (a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℕ,
      (1 / 2 : ℝ) ^ (h / 2) ≤ C * (1 + (h : ℝ)) ^ (-a) := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero a (Real.log 2) hlog).eventually
      (eventually_le_nhds (by norm_num : (0:ℝ) < 1)))
  let D : ℝ := max 1 ((max T 1) ^ a)
  have hD : 1 ≤ D := le_max_left _ _
  have hb (x : ℝ) (hx : 1 ≤ x) : x ^ a * Real.exp (-Real.log 2 * x) ≤ D := by
    by_cases ht : T ≤ x
    · exact (hT x ht).trans hD
    · have hxp : x ^ a ≤ (max T 1) ^ a :=
        Real.rpow_le_rpow (by linarith) (le_max_of_le_left (le_of_not_ge ht)) ha.le
      have he : Real.exp (-Real.log 2 * x) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      exact ((mul_le_of_le_one_right (Real.rpow_nonneg (by linarith) _) he).trans hxp).trans
        (le_max_right _ _)
  refine ⟨2 ^ a * 2 * D, by positivity, fun h => ?_⟩
  let u : ℕ := h / 2
  have hx : 1 ≤ 1 + (u : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) u]
  have hx' : 0 < 1 + (u : ℝ) := by positivity
  have hh : 1 + (h : ℝ) ≤ 2 * (1 + (u : ℝ)) := by
    have hu : h ≤ 2 * u + 1 := by dsimp [u]; omega
    have hu' : (h : ℝ) ≤ 2 * (u : ℝ) + 1 := by exact_mod_cast hu
    linarith
  have he : Real.exp (-Real.log 2 * (1 + (u : ℝ))) = (1 / 2 : ℝ) ^ u / 2 := by
    rw [show -Real.log 2 * (1 + (u : ℝ)) = -Real.log 2 + Real.log 2 * (-(u : ℝ))
      by ring, Real.exp_add, Real.exp_neg, Real.exp_log (by norm_num),
      ← Real.rpow_def_of_pos (by norm_num : 0 < (2:ℝ)),
      Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), Real.rpow_natCast, ← inv_pow]
    ring
  have hbound := hb (1 + (u : ℝ)) hx
  rw [he] at hbound
  have hhp : (1 + (h : ℝ)) ^ a ≤ 2 ^ a * (1 + (u : ℝ)) ^ a := by
    exact (Real.rpow_le_rpow (by positivity) hh ha.le).trans_eq
      (Real.mul_rpow (by norm_num) hx'.le)
  have hpow : 0 < (1 + (h : ℝ)) ^ a := Real.rpow_pos_of_pos (by positivity) _
  rw [Real.rpow_neg (by positivity : 0 ≤ (1 + (h:ℝ))), ← div_eq_mul_inv, le_div_iff₀ hpow]
  change (1/2:ℝ)^u * (1+(h:ℝ))^a ≤ _
  calc
    _ ≤ (1/2:ℝ)^u * (2 ^ a * (1 + (u:ℝ)) ^ a) :=
      mul_le_mul_of_nonneg_left hhp (by positivity)
    _ = 2 ^ a * 2 * ((1 + (u:ℝ)) ^ a * ((1/2:ℝ)^u / 2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hbound (by positivity)

end SigmaModel.ResampleCoupled
