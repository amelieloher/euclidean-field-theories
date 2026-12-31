module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Find
import Mathlib.Analysis.SpecificLimits.Normed

/-! Quantitative estimates for selecting the largest annular comparison
window (Step 4 of the proof of Theorem 6.4). -/

open Filter
open scoped Topology

namespace KPZ.Expansion

/-- On the comparison window, the Gaussian exceptional mass absorbs the
exponential growth of the total weight. -/
public theorem exceptionalMass_absorbs_growth {c B γ : ℝ} (hc : 0 < c) (hγ : 0 < γ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ z : ℝ, (2:ℝ)^(N+2) ≤ z →
      Real.exp (B*((N:ℝ)+1)) * Real.exp (-γ*z^2/(2^N)) ≤ Real.exp (-c*N) := by
  let r : ℝ := 1/2
  have hr₀ : 0 ≤ r := by norm_num [r]
  have hr₁ : r < 1 := by norm_num [r]
  have ht : Tendsto (fun N : ℕ => (B+c)*((N:ℝ)+1)*r^N) atTop (𝓝 0) := by
    have hh := (tendsto_self_mul_const_pow_of_lt_one hr₀ hr₁).add
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr₀ hr₁)
    have hh' : Tendsto (fun N : ℕ => (B+c)*((N:ℝ)*r^N+r^N)) atTop (𝓝 0) := by
      simpa only [add_zero,mul_zero] using hh.const_mul (B+c)
    refine hh'.congr (fun N => ?_)
    ring
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds (show 0 < 16*γ by positivity)))
  refine ⟨N₀,?_⟩
  intro N hN z hz
  have hh := (hN₀ N hN).le
  have hp : (B+c)*((N:ℝ)+1) ≤ 16*γ*(2^N) := by
    dsimp only [r] at hh
    rwa [div_pow,one_pow,mul_one_div,div_le_iff₀ (by positivity : 0 < (2:ℝ)^N)] at hh
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ (2:ℝ)^(N+2)) hz 2
  have h := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hγ.le)
    (by positivity : 0 ≤ (2:ℝ)^N)
  have he : γ*((2:ℝ)^(N+2))^2/(2^N) = 16*γ*2^N := by
    rw [pow_add]
    field_simp
    ring
  rw [he] at h
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  rw [neg_mul,neg_div]
  linarith only [hp,h,show 0 ≤ c by positivity]

private theorem cutoff_failure_bound {α c d : ℝ} (hα : 0 < α) (hc : 0 < c)
    (hd : 0 < d) {N : ℕ} (h : Real.exp (-(α*((N:ℝ)+1))) ≤ 2*d) :
    Real.exp (-c*N) ≤ Real.exp c * (2:ℝ)^(c/α) * d^(c/α) := by
  have hh := Real.rpow_le_rpow (Real.exp_pos _).le h (div_nonneg hc.le hα.le)
  rw [Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp,Real.mul_rpow (by norm_num) hd.le] at hh
  have he : -(α*((N:ℝ)+1))*(c/α) = -c*(N+1) := by field_simp
  rw [he,show -c*((N:ℝ)+1) = -c*N-c by ring,Real.exp_sub] at hh
  rw [div_le_iff₀ (Real.exp_pos c)] at hh
  nlinarith only [hh]

private theorem period_failure_bound {α c l : ℝ} (hα : 3 ≤ α) (hc : 0 < c)
    (hl : 1 ≤ l) {N : ℕ} (h : l ≤ (2:ℝ)^(N+3)) :
    Real.exp (-c*N) ≤ Real.exp (3*c) * l^(-(c/α)) := by
  have hα₀ : 0 < α := by linarith only [hα]
  have hθ : 0 < c/α := div_pos hc hα₀
  have hl₀ : 0 < l := zero_lt_one.trans_le hl
  have hlog := Real.log_le_log hl₀ h
  rw [Real.log_pow,Nat.cast_add,Nat.cast_ofNat] at hlog
  have hlog₂ : Real.log 2 ≤ α := (Real.log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ))).trans
    (by linarith only [hα])
  have he : (c/α)*Real.log 2 ≤ c := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hα₀]
    exact mul_le_mul_of_nonneg_left hlog₂ hc.le
  rw [Real.rpow_def_of_pos hl₀,← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hh := (mul_le_mul_of_nonneg_left hlog hθ.le).trans (show (c/α) * (((N:ℝ)+3)*Real.log 2) ≤
      ((N:ℝ)+3)*c by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left he (by positivity))
  linarith only [hh]

/-- At the last admissible truncation length the geometric error is a
power of the cutoff or reciprocal period. If the window is empty already
at the prescribed starting index, the same powers bound a constant. -/
public theorem selectComparisonLength {α c : ℝ} (hα : 3 ≤ α) (hc : 0 < c) (N₀ : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ {d l : ℝ}, 0 < d → 1 ≤ l →
      (∃ N ≥ N₀, 2*d ≤ Real.exp (-(α*N)) ∧ (2:ℝ)^(N+2) ≤ l ∧
        Real.exp (-c*N) ≤ M*(d^(c/α)+l^(-(c/α)))) ∨
      1 ≤ M*(d^(c/α)+l^(-(c/α))) := by
  classical
  have hα₀ : 0 < α := by linarith only [hα]
  let M₀ := max (Real.exp c * (2:ℝ)^(c/α)) (Real.exp (3*c))
  let M := Real.exp (c*N₀)*M₀
  have hM₀ : 0 < M₀ := (by positivity : 0 < Real.exp c * (2:ℝ)^(c/α)).trans_le (le_max_left _ _)
  have hM : 0 < M := by positivity
  have hMM : M₀ ≤ M := le_mul_of_one_le_left hM₀.le (Real.one_le_exp_iff.mpr (by positivity))
  refine ⟨M,hM,?_⟩
  intro d l hd hl
  let good (N : ℕ) := 2*d ≤ Real.exp (-(α*N)) ∧ (2:ℝ)^(N+2) ≤ l
  let E := d^(c/α)+l^(-(c/α))
  have hE : 0 ≤ E := by positivity
  have hfail (N : ℕ) (h : ¬good (N+1)) : Real.exp (-c*N) ≤ M₀*E := by
    simp only [good,not_and_or,not_le] at h
    rcases h with h | h
    · have h' : Real.exp (-(α*((N:ℝ)+1))) ≤ 2*d := by
        simpa only [Nat.cast_add,Nat.cast_one] using h.le
      exact (cutoff_failure_bound hα₀ hc hd h').trans
        (mul_le_mul (le_max_left _ _) (le_add_of_nonneg_right (by positivity))
          (by positivity) hM₀.le)
    · have h' : l ≤ (2:ℝ)^(N+3) := h.le
      exact (period_failure_bound hα hc hl h').trans
        (mul_le_mul (le_max_right _ _) (le_add_of_nonneg_left (by positivity)) (by positivity) hM₀.le)
  by_cases hN₀ : good N₀
  · have hex : ∃ k, ¬good (N₀+k+1) := by
      obtain ⟨k,hk⟩ := eventually_atTop.1
        ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).eventually_ge_atTop (l+1))
      exact ⟨k,fun h => by have hh := hk (N₀+k+1+2) (by omega); exact (not_le_of_gt (by linarith)) (hh.trans h.2)⟩
    let k := Nat.find hex
    have hk : ¬good (N₀+k+1) := Nat.find_spec hex
    have hg : good (N₀+k) := by
      by_cases hz : k = 0
      · simpa only [hz,Nat.add_zero] using hN₀
      · have hh : k-1 < k := by omega
        have h := not_not.mp (Nat.find_min hex hh)
        rwa [show N₀+(k-1)+1 = N₀+k by omega] at h
    exact Or.inl ⟨N₀+k,by omega,hg.1,hg.2,(hfail (N₀+k) hk).trans
      (mul_le_mul_of_nonneg_right hMM hE)⟩
  · have hbad : ¬good (N₀+1) := fun h =>
      hN₀ ⟨h.1.trans (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left
        (by exact_mod_cast Nat.le_succ N₀) hα₀.le))), (pow_le_pow_right₀ (by norm_num) (by omega)).trans h.2⟩
    have h := mul_le_mul_of_nonneg_left (hfail N₀ hbad) (Real.exp_pos (c*N₀)).le
    rw [← Real.exp_add,show c*(N₀:ℝ) + -c*N₀ = 0 by ring,Real.exp_zero,← mul_assoc] at h
    exact Or.inr h

end KPZ.Expansion
