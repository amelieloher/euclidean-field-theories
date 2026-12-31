module

public import SigmaModel.Proofs.Spin.Source.RadiusNoise
public import SigmaModel.Defs.Spin.Amplitude

/-!
# Noise-power bounds for row matching
L3491–L3494. Both restored row errors and the scalar variance
error decay exponentially at the adjacent window radii.
-/

public section

namespace SigmaModel.SpinSource

open SpinContraction

/-- The two explicit row-comparison errors are bounded by the required noise powers. -/
theorem source_row_tails (L n l : ℕ) [NeZero L]
    (c a B R C V K : ℝ) (hc : 0 < c) (ha : 0 < a) (hB : 0 ≤ B)
    (hR : 0 ≤ R) (hC : 0 ≤ C) (hV : 0 ≤ V) (hK : 0 < K) :
    ∃ b₀ : ℝ, 1 < b₀ ∧ ∀ b b' σ : ℝ, b₀ ≤ b → b₀ ≤ b' → |b' - b| ≤ K →
      1 + Real.log b / 2 ≤ σ → σ ≤ 2 * (1 + Real.log b) →
      let r := (spinRadius 1 b : ℝ)
      let r' := (spinRadius 1 b' : ℝ)
      let W := B * σ ^ 20
      (2 * (R * W) * (C * Real.exp (-c * (r / 10))) +
        2 * W * (C * Real.exp (-c * (r / (2 * L)))) +
        2 * W * (C * Real.exp (-c * (r' / 10)))) ≤ spinNoise b ^ 4 ∧
      (Real.exp (-a * r) * V * (1 + 2 * C) ^ 2 +
        2 * V * (1 + 3 * C) * (C * Real.exp (-c * (r / 10)))) *
          (|spinEigenvalue n l| / 2) ≤ spinNoise b ^ 2 := by
  let α := min a (min (c / 10) (c / (2 * L)))
  have hLp : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  have hα : 0 < α := by
    dsimp only [α]
    exact lt_min ha (lt_min (by positivity) (by positivity))
  let N := 1 + 2 * R * B * C + 2 * B * C +
    (V * (1 + 2 * C) ^ 2 + 2 * V * (1 + 3 * C) * C) * (|spinEigenvalue n l| / 2)
  have hN : 0 ≤ N := by dsimp only [N]; positivity
  obtain ⟨bt, hbt, Ht⟩ := adjacent_radius_tail_small α K N hα hK hN 20 5
  obtain ⟨bs, hbs, Hs⟩ := noise_mul_log_pow_small 0 (ε := 1 / 4) (by norm_num)
  refine ⟨max bt bs, hbt.trans_le (le_max_left _ _), ?_⟩
  intro b b' σ hb hb' hd hσ hσ' r r' W
  have hbpos : 0 < b := by linarith [hbt.trans_le ((le_max_left _ _).trans hb)]
  have hg : 0 < spinNoise b := by unfold spinNoise; positivity
  have hσ₁ : 1 ≤ σ := by linarith [Real.log_nonneg (hbt.trans_le ((le_max_left _ _).trans hb)).le]
  have hg' : spinNoise b ≤ 1 / 4 := by
    simpa using Hs b σ ((le_max_right _ _).trans hb) (by linarith) hσ'
  have H := Ht b b' σ ((le_max_left _ _).trans hb) ((le_max_left _ _).trans hb') hd hσ hσ'
  have hαa : α ≤ a := min_le_left _ _
  have hαc : α ≤ c / 10 := (min_le_right _ _).trans (min_le_left _ _)
  have hαL : α ≤ c / (2 * L) := (min_le_right _ _).trans (min_le_right _ _)
  have htail (t β : ℝ) (ht : 0 ≤ t) (hβ : α ≤ β) :
      Real.exp (-β * t) ≤ Real.exp (-α * t) :=
    Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_right hβ ht])
  have hr : 0 ≤ r := Nat.cast_nonneg _
  have hr' : 0 ≤ r' := Nat.cast_nonneg _
  have h1 : 2 * (R * W) * (C * Real.exp (-c * (r / 10))) ≤ spinNoise b ^ 5 := by
    calc
      _ = (2 * R * B * C) * σ ^ 20 * Real.exp (-(c / 10) * r) := by dsimp only [W]; ring
      _ ≤ N * σ ^ 20 * Real.exp (-α * r) := by
        gcongr
        · dsimp only [N]
          linarith [show 0 ≤ 2 * B * C +
            (V * (1 + 2 * C) ^ 2 + 2 * V * (1 + 3 * C) * C) * (|spinEigenvalue n l| / 2)
            by positivity]
      _ ≤ _ := H.1
  have h2 (t : ℝ) (ht : 0 ≤ t) (β : ℝ) (hβ : α ≤ β)
      (Ht : N * σ ^ 20 * Real.exp (-α * t) ≤ spinNoise b ^ 5) :
      2 * W * (C * Real.exp (-β * t)) ≤ spinNoise b ^ 5 := by
    calc
      _ = (2 * B * C) * σ ^ 20 * Real.exp (-β * t) := by dsimp only [W]; ring
      _ ≤ N * σ ^ 20 * Real.exp (-α * t) := by
        gcongr
        · dsimp only [N]
          linarith [show 0 ≤ 2 * R * B * C +
            (V * (1 + 2 * C) ^ 2 + 2 * V * (1 + 3 * C) * C) * (|spinEigenvalue n l| / 2)
            by positivity]
      _ ≤ _ := Ht
  have h2' := h2 r hr (c / (2 * L)) hαL H.1
  have h3' := h2 r' hr' (c / 10) hαc H.2
  rw [show -(c / (2 * L)) * r = -c * (r / (2 * L)) by ring] at h2'
  rw [show -(c / 10) * r' = -c * (r' / 10) by ring] at h3'
  have hvar : (Real.exp (-a * r) * V * (1 + 2 * C) ^ 2 +
      2 * V * (1 + 3 * C) * (C * Real.exp (-c * (r / 10)))) *
        (|spinEigenvalue n l| / 2) ≤ spinNoise b ^ 5 := by
    have h' := htail r a hr hαa
    have h'' := htail r (c / 10) hr hαc
    rw [show -(c / 10) * r = -c * (r / 10) by ring] at h''
    calc
      _ ≤ (Real.exp (-α * r) * V * (1 + 2 * C) ^ 2 +
        2 * V * (1 + 3 * C) * (C * Real.exp (-α * r))) * (|spinEigenvalue n l| / 2) := by gcongr
      _ = ((V * (1 + 2 * C) ^ 2 + 2 * V * (1 + 3 * C) * C) *
            (|spinEigenvalue n l| / 2)) * Real.exp (-α * r) := by ring
      _ ≤ N * σ ^ 20 * Real.exp (-α * r) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        refine le_trans ?_ (le_mul_of_one_le_right hN (one_le_pow₀ hσ₁))
        dsimp only [N]
        linarith [show 0 ≤ 2 * R * B * C + 2 * B * C by positivity]
      _ ≤ _ := H.1
  constructor
  · refine (add_le_add (add_le_add h1 h2') h3').trans ?_
    calc
      _ = (3 * spinNoise b) * spinNoise b ^ 4 := by ring
      _ ≤ 1 * spinNoise b ^ 4 := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hg.le 4)
      _ = _ := one_mul _
  · exact hvar.trans (pow_le_pow_of_le_one hg.le (by linarith) (by decide))

end SigmaModel.SpinSource
