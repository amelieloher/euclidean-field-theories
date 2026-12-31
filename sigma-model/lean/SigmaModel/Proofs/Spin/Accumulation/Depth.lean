module

public import SigmaModel.Proofs.Spin.Prediction.Scales
public import SigmaModel.Statements.Spin.VarianceSum
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! The extended variance prefix, L3745, of `SpinVarianceAccumulation`. -/

public section

namespace SigmaModel.SpinAccumulation

open Real Filter SpinPredictionBounds

/-- A logarithmic increase in depth fits inside the larger margin. -/
theorem depth_margin {L N j R : ℕ} (hL : 2 ≤ L) {B B' h P Q : ℝ}
    (hB : exp 1 ≤ B) (hB' : 0 < B') (hle : B' ≤ B) (hh : 0 < h)
    (hQ : 0 < Q) (hP : Q + (h+1)*log L ≤ P)
    (hm : LocMargin L N j R R B P) :
    let m := j + ⌈h*log B⌉₊
    m ≤ N ∧ L^m ∣ R ∧ LocMargin L N m R R B' Q := by
  dsimp only
  obtain ⟨k, hjk, hkN, hd, _, hmar⟩ := hm
  have hL' : 1 < (L : ℝ) := by exact_mod_cast (show 1 < L by omega)
  have hlogL := log_pos hL'
  have hBpos := (exp_pos 1).trans_le hB
  have hlogB : 1 ≤ log B := by simpa using log_le_log (exp_pos 1) hB
  have hv := log_le_log (rpow_pos_of_pos hBpos P) hmar
  rw [log_rpow hBpos, log_pow] at hv
  have hc := Nat.ceil_lt_add_one (show 0 ≤ h*log B by positivity)
  have hloss : (⌈h*log B⌉₊ : ℝ)*log L ≤ ((h+1)*log L)*log B := by
    nlinarith only [mul_le_mul_of_nonneg_right hc.le hlogL.le,
      mul_le_mul_of_nonneg_right hlogB hlogL.le]
  have hgap : (⌈h*log B⌉₊ : ℝ)*log L < ((k-j : ℕ):ℝ)*log L := by
    nlinarith only [hv, hloss, mul_le_mul_of_nonneg_right hP (by linarith : 0 ≤ log B),
      mul_pos hQ (show 0 < log B by linarith)]
  have hk : j + ⌈h*log B⌉₊ < k := by
    have hlt : (⌈h*log B⌉₊ : ℝ) < ((k-j : ℕ):ℝ) := by
      by_contra! hn
      exact (not_le_of_gt hgap) (mul_le_mul_of_nonneg_right hn hlogL.le)
    have hn : ⌈h*log B⌉₊ < k-j := by exact_mod_cast hlt
    omega
  refine ⟨hk.le.trans hkN, (pow_dvd_pow L hk.le).trans hd, k, hk, hkN, hd, hd, ?_⟩
  apply (log_le_log_iff (rpow_pos_of_pos hB' _) (by positivity)).mp
  rw [log_rpow hB', log_pow]
  have he : ((k-(j+⌈h*log B⌉₊) : ℕ):ℝ) =
      ((k-j : ℕ):ℝ) - (⌈h*log B⌉₊ : ℝ) := by
    rw [Nat.cast_sub hk.le, Nat.cast_add, Nat.cast_sub hjk.le]
    ring
  rw [he]
  have ht := mul_le_mul_of_nonneg_left (log_le_log hB' hle) hQ.le
  nlinarith only [hv, hloss, ht, mul_le_mul_of_nonneg_right hP (by linarith : 0 ≤ log B)]

/-- The terminal stiffness stays above half of the original strength. -/
theorem terminal_strength {n L : ℕ} (hn : 3 ≤ n) (hL : 2 ≤ L)
    (h : ℝ) (hh : 0 < h) :
    ∃ T : ℝ, 2 ≤ T ∧ ∀ {β B B' : ℝ} {j m : ℕ}, T ≤ B →
      IsRemaining n β ((L : ℝ)^j) B →
      IsRemaining n β ((L : ℝ)^m) B' →
      m = j + ⌈h*log B⌉₊ → B/2 ≤ B' := by
  let γ := stiffGamma n L
  have hγ : 0 < γ := gamma_pos hn hL
  obtain ⟨T₀,hT₀⟩ := eventually_atTop.mp
    (Real.isLittleO_log_id_atTop.bound (show 0 < (8*γ*h)⁻¹ by positivity))
  refine ⟨max T₀ (max 2 (8*γ+2)), by simp, ?_⟩
  intro β B B' j m hB hj hm he
  have hB₂ : 2 ≤ B := (le_max_left _ _).trans ((le_max_right _ _).trans hB)
  have hBpos : 0 < B := by linarith
  have hBhalf : (2*π)⁻¹ ≤ B/2 := by
    have hp : (2*π)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [pi_gt_three])
    linarith
  have hlog := hT₀ B ((le_max_left _ _).trans hB)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, id_eq, abs_of_nonneg (log_nonneg (by linarith)),
    abs_of_pos hBpos] at hlog
  have hsmall : 8*γ*h*log B ≤ B := by
    exact (le_inv_mul_iff₀ (show 0 < 8*γ*h by positivity)).mp hlog
  have hceil := Nat.ceil_lt_add_one (mul_nonneg hh.le (log_nonneg (by linarith : 1 ≤ B)))
  have hbig : 8*γ+2 ≤ B := (le_max_right _ _).trans ((le_max_right _ _).trans hB)
  have hcost : 2*γ*(⌈h*log B⌉₊ : ℝ) < B/2 := by
    nlinarith only [mul_lt_mul_of_pos_left hceil (show 0 < 2*γ by positivity), hsmall,hbig]
  have hlogdiff : logLength n B - logLength n B' = (⌈h*log B⌉₊ : ℝ)*log L := by
    rw [hj.2.2.2, hm.2.2.2, he, log_pow, log_pow, Nat.cast_add]
    ring
  by_contra! hbad
  have hmono := (logLength_strictMonoOn hn) hm.2.2.1 hBhalf hbad
  have hdiff : logLength n B - logLength n (B/2) <
      (⌈h*log B⌉₊ : ℝ)*log L := by linarith
  have hloghalf : log B - log (B/2) ≤ B/2 := by
    have h := log_le_sub_one_of_pos (show 0 < B/(B/2) by positivity)
    rw [log_div hBpos.ne' (by positivity : B/2 ≠ 0),
      show B/(B/2) = 2 by field_simp] at h
    linarith
  have hn' : (0:ℝ) < (n:ℝ)-2 := by
    have : (3:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  unfold logLength at hdiff
  rw [← sub_div, div_lt_iff₀ hn'] at hdiff
  have hπ : 0 < 2*π := by positivity
  have hcost' := mul_lt_mul_of_pos_right hcost hπ
  have heq : 2*γ*(⌈h*log B⌉₊ : ℝ)*(2*π) =
      2*((n:ℝ)-2)*log L*(⌈h*log B⌉₊ : ℝ) := by
    dsimp [γ, stiffGamma]
    field_simp
  rw [heq] at hcost'
  nlinarith only [hdiff, hcost', hloghalf,
    mul_nonneg (show 0 ≤ π-1 by linarith [pi_gt_three]) hBpos.le]

end SigmaModel.SpinAccumulation
