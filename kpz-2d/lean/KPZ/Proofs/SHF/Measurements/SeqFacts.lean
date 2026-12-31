module

public import KPZ.Defs.SHF.Stationary
public import KPZ.Statements.Window

/-!
# Elementary facts about the data of Theorem A along a subsequence

Source: `paper-shf/sections/05-coupling.tex:88` ("Let `k` be so large that `ε_k ≤ R` and
`L_k ≥ 8R`") and (e.seq) (`04-stationary.tex:14-18`).

For a `StationarySequence η R₀` (`ε_k e^{2π/v_k} = R₀`, `ε_k → 0`, `L_k → ∞`):
`ε_k = R₀ e^{-2π/v_k}`, hence `v_k ≤ 1` for large `k`, and then `(ε_k, v_k)` lies in the window
`𝔉(1 + |log R₀|/(2π))`. Along a subsequence tending to infinity, `v_k ≤ 1`, `ε_k ≤ min R 1` and
`L_k ≥ 8 max R 1` for large `k`.
-/

public section

open Filter Topology

namespace KPZ.SHF.MeasurementsProof

variable {η : Mollifier} {R₀ : ℝ}

/-- `ε_k = R₀ e^{-2π/v_k}`. -/
theorem eps_eq (S : StationarySequence η R₀) (k : ℕ) : S.eps k = R₀ * refCutoff (S.v k) := by
  have h := S.length_eq k
  unfold lengthOf at h
  unfold refCutoff
  calc S.eps k = S.eps k * Real.exp (2 * Real.pi / S.v k) * Real.exp (-(2 * Real.pi / S.v k)) := by
        rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    _ = R₀ * Real.exp (-(2 * Real.pi / S.v k)) := by rw [h]

/-- `R₀ > 0`. -/
theorem length_pos (S : StationarySequence η R₀) : 0 < R₀ := by
  have h := S.length_eq 0
  unfold lengthOf at h
  exact h ▸ mul_pos (S.eps_pos 0) (Real.exp_pos _)

/-- `v_k ≤ 1` for large `k`. -/
theorem eventually_v_le_one (S : StationarySequence η R₀) : ∀ᶠ k in atTop, S.v k ≤ 1 := by
  have hR₀ := length_pos S
  have hc : Tendsto (fun k => S.eps k / R₀) atTop (𝓝 0) := by
    simpa using S.tendsto_eps.div_const R₀
  filter_upwards [(tendsto_order.1 hc).2 _ (Real.exp_pos (-(2 * Real.pi)))] with k hk
  rw [eps_eq S k, mul_div_cancel_left₀ _ hR₀.ne', refCutoff, Real.exp_lt_exp, neg_lt_neg_iff,
    lt_div_iff₀ (S.v_pos k)] at hk
  nlinarith [Real.pi_pos]

/-- For `v_k ≤ 1`, `(ε_k, v_k)` lies in the window `𝔉(1 + |log R₀|/(2π))`. -/
theorem window_of_v_le (S : StationarySequence η R₀) {k : ℕ} (hv : S.v k ≤ 1) :
    Window (1 + |Real.log R₀| / (2 * Real.pi)) (S.eps k) (S.v k) where
  d_pos := S.eps_pos k
  v_pos := S.v_pos k
  v_le := hv.trans (le_add_of_nonneg_right (by positivity))
  log_le := by
    have hR₀ := length_pos S
    have hπ : 0 < 2 * Real.pi := by positivity
    have hlog : Real.log (1 / S.eps k) = 2 * Real.pi / S.v k - Real.log R₀ := by
      rw [eps_eq S k, refCutoff, one_div, Real.log_inv,
        Real.log_mul hR₀.ne' (Real.exp_pos _).ne', Real.log_exp]
      ring
    rw [hlog]
    have he : (2 * Real.pi)⁻¹ * (2 * Real.pi / S.v k - Real.log R₀) =
        1 / S.v k - Real.log R₀ / (2 * Real.pi) := by
      field_simp
    rw [he]
    have h₁ : -(Real.log R₀ / (2 * Real.pi)) ≤ |Real.log R₀| / (2 * Real.pi) := by
      rw [← neg_div]
      exact div_le_div_of_nonneg_right (neg_le_abs _) hπ.le
    linarith

/-- Along a subsequence tending to infinity, for large `k`: `v ≤ 1`, `ε ≤ min R 1`,
`L ≥ 8 max R 1`. -/
theorem eventually_facts (S : StationarySequence η R₀) {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) {R : ℝ} (hR : 0 < R) :
    ∀ᶠ k in atTop, S.v (φ k) ≤ 1 ∧ S.eps (φ k) ≤ min R 1 ∧ 8 * max R 1 ≤ S.side (φ k) := by
  have h1 := hφ.eventually (eventually_v_le_one S)
  have h2 := hφ.eventually ((tendsto_order.1 S.tendsto_eps).2 _ (lt_min hR one_pos))
  have h3 := hφ.eventually (S.tendsto_side.eventually_ge_atTop (8 * max R 1))
  filter_upwards [h1, h2, h3] with k hk1 hk2 hk3
  exact ⟨hk1, hk2.le, hk3⟩

end KPZ.SHF.MeasurementsProof
