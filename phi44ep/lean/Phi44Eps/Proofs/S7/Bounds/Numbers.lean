module

public import Phi44Eps.Statements.S7.WeakStatements
import Phi44Eps.Proofs.S5.KernelBounds.TimeIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Elementary inequalities for the bounds by the present coupling

Paper `paper/phi44eps.tex`, lines 2159–2196. The moments are compared with the inequality `(s + t)^k ≤ (1 + η) s^k + C t^k`, for all `k`, in place of the expansion (e.flow.add) for even `k`: the
coefficients in (e.flow.gaps) leave room for a small `η`. Only the second moment of `P_R` needs the symmetry of the law.
-/

public section

open Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.Present

/-- A power of a sum. For `k = 0` the constant is `0`. -/
theorem exists_young (k : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ (k = 0 → C = 0) ∧ ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → (s + t) ^ k ≤ (1 + η) * s ^ k + C * t ^ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨0, le_rfl, fun _ => rfl, fun s t _ _ => by simp [hη.le]⟩
  have h1 : Tendsto (fun d : ℝ => (1 + d) ^ k) (𝓝[>] 0) (𝓝 1) := by
    have h : Continuous fun d : ℝ => (1 + d) ^ k := by fun_prop
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨d, h2, hd⟩ := ((h1.eventually (gt_mem_nhds (show (1 : ℝ) < 1 + η by linarith))).and self_mem_nhdsWithin).exists
  have hd : 0 < d := hd
  refine ⟨(1 + d⁻¹) ^ k, by positivity, fun h => absurd h hk.ne', fun s t hs ht => ?_⟩
  rcases le_total t (d * s) with h | h
  · calc (s + t) ^ k ≤ ((1 + d) * s) ^ k := pow_le_pow_left₀ (by positivity) (by linarith) k
      _ = (1 + d) ^ k * s ^ k := mul_pow _ _ _
      _ ≤ (1 + η) * s ^ k := mul_le_mul_of_nonneg_right h2.le (by positivity)
      _ ≤ _ := le_add_of_nonneg_right (by positivity)
  · have h3 : s ≤ d⁻¹ * t := by rwa [inv_mul_eq_div, le_div_iff₀ hd, mul_comm]
    calc (s + t) ^ k ≤ ((1 + d⁻¹) * t) ^ k := pow_le_pow_left₀ (by positivity) (by linarith) k
      _ = (1 + d⁻¹) ^ k * t ^ k := mul_pow _ _ _
      _ ≤ _ := le_add_of_nonneg_left (by positivity)

/-- The mixed terms of a power of a sum. -/
theorem add_pow_le_mixed (k : ℕ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (s + t) ^ (k + 2) ≤ s ^ (k + 2) + t ^ (k + 2) + 3 ^ (k + 2) * (s ^ (k + 1) * t + s * t ^ (k + 1)) := by
  induction k with
  | zero =>
    have h : s ^ (0 + 2) + t ^ (0 + 2) + 3 ^ (0 + 2) * (s ^ (0 + 1) * t + s * t ^ (0 + 1)) = (s + t) ^ (0 + 2) + 16 * (s * t) := by ring
    rw [h]
    exact le_add_of_nonneg_right (by positivity)
  | succ k ih =>
    have h1 : s ^ 2 * t ^ (k + 1) + s ^ (k + 1) * t ^ 2 ≤ s ^ (k + 2) * t + s * t ^ (k + 2) := by
      have h : 0 ≤ s * t * ((s ^ k - t ^ k) * (s - t)) := by
        refine mul_nonneg (mul_nonneg hs ht) ?_
        rcases le_total s t with h | h
        · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (pow_le_pow_left₀ hs h k)) (sub_nonpos.2 h)
        · exact mul_nonneg (sub_nonneg.2 (pow_le_pow_left₀ ht h k)) (sub_nonneg.2 h)
      have h' : s * t * ((s ^ k - t ^ k) * (s - t)) = s ^ (k + 2) * t + s * t ^ (k + 2) - (s ^ 2 * t ^ (k + 1) + s ^ (k + 1) * t ^ 2) := by ring
      exact sub_nonneg.1 (h'.symm ▸ h)
    have h2 := mul_le_mul_of_nonneg_left ih (add_nonneg hs ht)
    have h3 : (1 : ℝ) ≤ 3 ^ (k + 2) := one_le_pow₀ (by norm_num)
    have h4 : 0 ≤ s ^ (k + 2) * t + s * t ^ (k + 2) := by positivity
    have h5 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 3 ^ (k + 2) by positivity)
    have h6 := mul_le_mul_of_nonneg_right h3 h4
    calc (s + t) ^ (k + 1 + 2) = (s + t) * (s + t) ^ (k + 2) := by ring
      _ ≤ _ := h2
      _ = s ^ (k + 1 + 2) + t ^ (k + 1 + 2) + (s ^ (k + 2) * t + s * t ^ (k + 2)) +
          3 ^ (k + 2) * (s ^ (k + 2) * t + s * t ^ (k + 2)) + 3 ^ (k + 2) * (s ^ 2 * t ^ (k + 1) + s ^ (k + 1) * t ^ 2) := by ring
      _ ≤ s ^ (k + 1 + 2) + t ^ (k + 1 + 2) + 3 ^ (k + 1 + 2) * (s ^ (k + 1 + 1) * t + s * t ^ (k + 1 + 1)) := by
        have h7 : (3 : ℝ) ^ (k + 1 + 2) = 3 * 3 ^ (k + 2) := by ring
        have h8 : s ^ (k + 1 + 1) = s ^ (k + 2) := rfl
        have h9 : t ^ (k + 1 + 1) = t ^ (k + 2) := rfl
        rw [h7, h8, h9, mul_assoc 3]
        generalize (3 : ℝ) ^ (k + 2) * (s ^ (k + 2) * t + s * t ^ (k + 2)) = P at *
        linarith

theorem three_add_pow_le (k : ℕ) {s t u : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hu : 0 ≤ u) : (s + t + u) ^ k ≤ 3 ^ k * (s ^ k + t ^ k + u ^ k) := by
  have hm : s + t + u ≤ 3 * max s (max t u) := by
    have h1 := le_max_left s (max t u)
    have h2 := (le_max_left t u).trans (le_max_right s (max t u))
    have h3 := (le_max_right t u).trans (le_max_right s (max t u))
    linarith
  refine (pow_le_pow_left₀ (by positivity) hm k).trans ?_
  rw [mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h1 : 0 ≤ s ^ k := by positivity
  have h2 : 0 ≤ t ^ k := by positivity
  have h3 : 0 ≤ u ^ k := by positivity
  rcases max_choice s (max t u) with h | h
  · rw [h]; linarith
  · rw [h]
    rcases max_choice t u with h | h <;> rw [h] <;> linarith

/-- A power of a logarithm is bounded by a small power, as in (e.flow.slow). -/
theorem exists_log_pow_le {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (j : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x : ℝ, 1 ≤ x → (A + B * Real.log x) ^ j ≤ C * x ^ (1 / 8 : ℝ) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · exact ⟨1, le_rfl, fun x hx => by simpa using Real.one_le_rpow hx (by norm_num)⟩
  have hj' : (0 : ℝ) < j := Nat.cast_pos.2 hj
  set s : ℝ := 1 / (8 * j) with hs
  have hs0 : 0 < s := by positivity
  refine ⟨max 1 ((A + B / s) ^ j), le_max_left _ _, fun x hx => ?_⟩
  have hx0 : 0 < x := one_pos.trans_le hx
  have h1 := Real.log_le_rpow_div hx0.le hs0
  have h2 : 1 ≤ x ^ s := Real.one_le_rpow hx hs0.le
  have h3 : A + B * Real.log x ≤ (A + B / s) * x ^ s := by
    calc _ ≤ A * x ^ s + B * (x ^ s / s) := add_le_add (le_mul_of_one_le_right hA h2) (mul_le_mul_of_nonneg_left h1 hB)
      _ = _ := by ring
  calc _ ≤ ((A + B / s) * x ^ s) ^ j := pow_le_pow_left₀ (add_nonneg hA (mul_nonneg hB (Real.log_nonneg hx))) h3 j
    _ = (A + B / s) ^ j * x ^ (1 / 8 : ℝ) := by
      rw [mul_pow, ← Real.rpow_natCast (x ^ s), ← Real.rpow_mul hx0.le, hs]
      congr 2
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hx0.le _)

theorem alphaExp_bounds {ε : ℝ} {g : ℝ≥0∞} {lam : ℝ} (hp : IsFlowParam ε g lam) : 3 / 2 ≤ alphaExp ε ∧ alphaExp ε ≤ 31 / 20 := by
  unfold alphaExp
  constructor <;> linarith [hp.1, hp.2.1]

/-- The numbers `d₁` and `χ̄_R` lie between absolute constants in the strip. -/
theorem exists_strip_bounds : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧ ∀ (ε : ℝ) (g : ℝ≥0∞) (lam R : ℝ), IsFlowParam ε g lam →
    |runningMass ε g lam R - 1| ≤ 1 / 10 → c ≤ scaledChi ε g lam R ∧ scaledChi ε g lam R ≤ C ∧ 0 < cutMass ε 1 ∧ cutMass ε 1 ≤ C := by
  obtain ⟨m, hm, M, hM, hΓ⟩ := KernelBounds.exists_Gamma_bounds
  refine ⟨m / 2, half_pos hm, 2 * M + m⁻¹, by positivity, fun ε g lam R hp hy => ?_⟩
  have hy₀ : 1 / 2 ≤ runningMass ε g lam R := by linarith only [(abs_le.mp hy).1]
  have hy₁ : runningMass ε g lam R ≤ 2 := by linarith only [(abs_le.mp hy).2]
  obtain ⟨hl, hu⟩ := hΓ (1 - alphaExp ε / 2) (by constructor <;> unfold alphaExp <;> linarith only [hp.1, hp.2.1])
  have hG := hm.trans_le hl
  have hd : cutMass ε 1 = (Real.Gamma (1 - alphaExp ε / 2))⁻¹ := by rw [cutMass, Real.one_rpow, one_div]
  have he : scaledChi ε g lam R = Real.Gamma (1 - alphaExp ε / 2) * runningMass ε g lam R := by
    rw [runningMass_eq_mul_scaledChi, hd, mul_inv_cancel_left₀ hG.ne']
  have hm' : 0 < m⁻¹ := inv_pos.2 hm
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [he]
    calc m / 2 = m * (1 / 2) := by ring
      _ ≤ _ := mul_le_mul hl hy₀ (by norm_num) hG.le
  · rw [he]
    calc _ ≤ M * 2 := mul_le_mul hu hy₁ (by linarith) hM.le
      _ ≤ _ := by linarith
  · rw [hd]; exact inv_pos.2 hG
  · rw [hd]
    have := inv_anti₀ hm hl
    linarith

end Phi44Eps.Proofs.Present
