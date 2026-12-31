module

public import YMFlow.M2.Proofs.OnEvent.EvMain
public import YMFlow.M2.Proofs.OnEvent.EvNorm

/-!
# OnEvent: the derivatives of `H_{m+1}` in the norm of the event (09:336-356)

l.polynomials applied to the normalised polynomials of the operators `D_{L'}`, `L'` a sublist of `L`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.OnEvent

open MeasureTheory ProbabilityTheory Finset YMFlow YMFlow.M2 YMFlow.Lib.Poly

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-- The normalised polynomials are local. -/
theorem pol_local (hD : DerivNorm.Stmt N) (H : HaarChart N) (n : ℕ) (K : Construction N ε) : ∃ Q : ℝ, 1 ≤ Q ∧
    ∀ (Lf Lc : ℕ+) (hb : (Lf : ℕ) = K.b * Lc) (L : List (Cs Lc N)) (𝒴 : Finset (Pt (Torus Lc))), L.length ≤ 3 →
    (∀ b ∈ L, b.1.1 ∈ 𝒴) →
    (∀ k ≤ n, (Q⁻¹ • PowerSeries.coeff k (dop (Lhat K Lf) L)).totalDegree ≤ 3 * (n + 2) ∧
      IsLocalAt hb (Q⁻¹ • PowerSeries.coeff k (dop (Lhat K Lf) L)) 𝒴 1) ∧
    ∀ s : ℝ, 0 ≤ s → s ≤ 1 → (Q⁻¹ • polL K Lf s n L).totalDegree ≤ 3 * (n + 2) ∧
      IsLocalAt hb (Q⁻¹ • polL K Lf s n L) 𝒴 1 := by
  obtain ⟨P, hP, h⟩ := exists_local (K := K) (Cj := fun _ => 0) (q := 0) (c := 1) hD H one_pos (ν := 1) zero_le_one n
  have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) n; linarith
  have hQ : 0 < ((n : ℝ) + 1) * P := by positivity
  refine ⟨((n : ℝ) + 1) * P, one_le_mul_of_one_le_of_one_le hn hP, fun Lf Lc hb L 𝒴 hL hY => ?_⟩
  have h1 := (h Lf Lc hb L 𝒴 hL hY).1
  have key : ∀ {p : MvPolynomial (LocalVar K.b Lc Lf N) ℝ}, Nice 1 hb 𝒴 (((n : ℝ) + 1) * P) (3 * (n + 2)) p →
      ((((n : ℝ) + 1) * P)⁻¹ • p).totalDegree ≤ 3 * (n + 2) ∧ IsLocalAt hb ((((n : ℝ) + 1) * P)⁻¹ • p) 𝒴 1 := fun hp => by
    have h2 := hp.smul (((n : ℝ) + 1) * P)⁻¹
    rw [abs_of_pos (inv_pos.2 hQ), inv_mul_cancel₀ hQ.ne'] at h2
    exact ⟨h2.2, (isLocalAt_iff _ _ _ _).2 h2.1⟩
  refine ⟨fun k hk => key ((h1 k hk).mono (le_mul_of_one_le_left (by linarith) hn) le_rfl), fun s hs hs1 => key ?_⟩
  have h3 : Nice 1 hb 𝒴 (∑ k ∈ range (n + 1), |s ^ k| * P) (3 * (n + 2)) (polL K Lf s n L) :=
    Nice.sum _ fun k hk => (h1 k (Nat.lt_succ_iff.1 (mem_range.1 hk))).smul _
  refine h3.mono ?_ le_rfl
  calc ∑ k ∈ range (n + 1), |s ^ k| * P ≤ ∑ _k ∈ range (n + 1), P := Finset.sum_le_sum fun k _ =>
        mul_le_of_le_one_left (by linarith) (by rw [abs_of_nonneg (by positivity)]; exact pow_le_one₀ hs hs1)
    _ = _ := by rw [Finset.sum_const, card_range, nsmul_eq_mul]; push_cast; ring

/-- The thresholds of the parameter. -/
theorem thresholds {κ t : ℝ} (hκ : 0 ≤ κ) (ht : 0 < t) : ∃ C₀ : ℝ, 3 ≤ C₀ ∧ ∀ β : ℝ, C₀ ≤ β →
    1 ≤ Real.log β ∧ ∀ a : ℝ, a ≤ -(1 / 4) → κ * β ^ a < t := by
  have h1 : Filter.Tendsto (fun β : ℝ => κ * β ^ (-(1 / 4 : ℝ))) Filter.atTop (nhds (κ * 0)) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).const_mul κ
  rw [mul_zero] at h1
  obtain ⟨C₀, hC⟩ := Filter.eventually_atTop.1 (h1.eventually (gt_mem_nhds ht))
  refine ⟨max 3 C₀, le_max_left _ _, fun β hβ => ?_⟩
  have h3 : 3 ≤ β := (le_max_left _ _).trans hβ
  refine ⟨?_, fun a ha => ?_⟩
  · rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  · refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith) ha) hκ)
      (hC β ((le_max_right _ _).trans hβ))

/-- The radius of the fields is at most a small power. -/
theorem radS_pow_le {D : ℝ} (hD : 0 ≤ D) (k : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ β : ℝ, 3 ≤ β → radS D β ^ k ≤ C * β ^ η := by
  obtain ⟨C, hC, h⟩ := polylog_le ((2 * D + 7) * k) (by positivity) hη
  refine ⟨2 ^ k * C, one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hC, fun β hβ => ?_⟩
  have hl : 0 ≤ Real.log β := Real.log_nonneg (by linarith)
  rw [radS, mul_pow, ← Real.rpow_natCast (Real.log β ^ (2 * D + 7)), ← Real.rpow_mul hl, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h β hβ) (by positivity)

end YMFlow.M2.Proofs.OnEvent
