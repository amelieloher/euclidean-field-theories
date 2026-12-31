module

public import SigmaModel.Proofs.Step.Nominal.Family
public import SigmaModel.Proofs.Step.Nominal.Strength

/-! Summing the five polynomial budgets at the nominal strengths (L2086–L2092, L2130). -/

public section

namespace SigmaModel.Nominal

open Classical

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {X : StepData}

/-- The two budgets for each unscaled polynomial family. -/
structure PolyTested (R : Restoration 𝕜 n) (s C σ : ℝ) : Prop where
  locality : ∀ p ∈ polyOrders, (polyType R p).IsLocal Periods.plane 8 R.u
  bound : ∀ p ∈ polyOrders, (polyType R p).NormLe Periods.plane 8 R.M R.u s
    (C*R.u^(2*p.2))
  away : ∀ p ∈ polyOrders, ((polyType R p).away Periods.plane R.M).NormLe
    Periods.plane 8 R.M R.u s (C*R.u^(2*p.2)*Real.exp (-σ*R.M/128))

private theorem prefactor_le_b {b : ℝ} (hb : 1 ≤ b) (B : 𝕜)
    (hB : ‖B-(b:𝕜)‖ ≤ b/4) (p : ℕ × ℕ) (hp : p ∈ polyOrders) :
    ‖B ^ ((p.2 : ℤ)-p.1)‖ ≤ 2*b := by
  refine (prefactor_norm (zero_lt_one.trans_le hb) hB p hp).trans ?_
  simp only [polyOrders, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl <;> norm_num
  all_goals try linarith
  have hi : b⁻¹ ≤ b := (inv_le_one_of_one_le₀ hb).trans hb
  nlinarith only [hi]

theorem poly_at_strength (R : Restoration 𝕜 n) {s C σ K : ℝ} (hC : 0 ≤ C)
    (h : PolyTested R s C σ) {r : ℕ} (hX : X.IsLarge r K)
    (hu : R.u = X.u') (B : 𝕜)
    (hB : ‖B-(X.b:𝕜)‖ ≤ X.b/4) :
    (R.polyRaw B).IsLocal Periods.plane 8 R.u ∧
      (R.polyRaw B).NormLe Periods.plane 8 R.M R.u s
        (5*12288*C*X.eps^2*X.big^6) := by
  rw [polyRaw_eq]
  have he p hp := scale_tested (B ^ ((p.2 : ℤ)-p.1))
    (cast_tested (h.locality p hp) (h.bound p hp))
  obtain ⟨hl, hn⟩ := sum_tested polyOrders _ _ he
  refine ⟨hl, hn.mono ?_⟩
  calc
    _ ≤ ∑ p ∈ polyOrders, (12288*C*X.eps^2*X.big^6) := by
      apply Finset.sum_le_sum
      intro p hp
      rw [hu, show ‖B^((p.2 : ℤ)-p.1)‖*(C*X.u'^(2*p.2)) =
        C*(‖B^((p.2 : ℤ)-p.1)‖*X.u'^(2*p.2)) by ring]
      exact (mul_le_mul_of_nonneg_left (polynomial_strength_budget X hX hB p hp) hC)
        |>.trans_eq (by ring)
    _ = _ := by simp [polyOrders]; ring

theorem poly_away_at_strength (R : Restoration 𝕜 n) {s C σ K : ℝ} (hC : 0 ≤ C)
    (h : PolyTested R s C σ) (hX : X.IsLarge 4 K) (hK : 1 ≤ K)
    (hu : R.u = X.u') (hM : R.M = X.M') (hu₁ : R.u ≤ 1)
    (hσ : 0 < σ) (hKσ : 256/σ ≤ K) (B : 𝕜)
    (hB : ‖B-(X.b:𝕜)‖ ≤ X.b/4) :
    ((R.polyRaw B).away Periods.plane R.M).IsLocal Periods.plane 8 R.u ∧
      ((R.polyRaw B).away Periods.plane R.M).NormLe Periods.plane 8 R.M R.u s
        (10*C*X.eps^6) := by
  rw [polyRaw_eq, sum_away]
  simp only [scale_away, cast_away]
  have he p hp := scale_tested (B ^ ((p.2 : ℤ)-p.1))
    (cast_tested (h.locality p hp).away (h.away p hp))
  obtain ⟨hl, hn⟩ := sum_tested polyOrders _ _ he
  refine ⟨hl, hn.mono ?_⟩
  have hb := zero_lt_one.trans_le hX.normal.strength
  have hKσ' : 2 / (σ/128) ≤ K := by
    convert hKσ using 1
    ring
  have htail := large_tail hK hX (show 0 < σ/128 by positivity) hKσ'
  have heps := eps_sq_eq_inv X hb
  have hu₀ : 0 ≤ R.u := by rw [hu]; exact hX.ratioU.1.le.trans hX.ratioU.2.1
  calc
    _ ≤ ∑ p ∈ polyOrders, (2*C*X.eps^6) := by
      apply Finset.sum_le_sum
      intro p hp
      have hpow : R.u^(2*p.2) ≤ 1 := pow_le_one₀ hu₀ hu₁
      have hpref := prefactor_le_b hX.normal.strength B hB p hp
      calc
        _ ≤ (2*X.b)*(C*1*X.b⁻¹^4) := by
          gcongr
          · rw [hM]
            convert htail using 1; ring
        _ = _ := by
          rw [show X.eps^6 = (X.eps^2)^3 by ring, heps]
          field_simp [hb.ne']
    _ = _ := by simp [polyOrders]; ring

theorem poly_strength_difference (R : Restoration 𝕜 n) {s C σ K : ℝ} (hC : 0 ≤ C)
    (h : PolyTested R s C σ) (hX : X.IsLarge 4 K)
    (hu : R.u = X.u') (hu₁ : R.u ≤ 1) (hsmall : 5*C*(R.u^2+4*X.b⁻¹^2) ≤ X.eps)
    (B B' : 𝕜) (hB : ‖B-(X.b:𝕜)‖ ≤ X.b/4) (hB' : ‖B'-(X.b:𝕜)‖ ≤ X.b/4) :
    (R.polyRaw B-R.polyRaw B').NormLe Periods.plane 8 R.M R.u s
      (X.eps*X.u'^2*‖B-B'‖) := by
  rw [polyRaw_sub_eq]
  have he p hp := scale_tested
    (B ^ ((p.2 : ℤ)-p.1) - B' ^ ((p.2 : ℤ)-p.1))
    (cast_tested (h.locality p hp) (h.bound p hp))
  obtain ⟨_, hn⟩ := sum_tested polyOrders _ _ he
  apply hn.mono
  have hb := zero_lt_one.trans_le hX.normal.strength
  have hu₀ : 0 ≤ R.u := by rw [hu]; exact hX.ratioU.1.le.trans hX.ratioU.2.1
  calc
    _ ≤ ∑ p ∈ polyOrders, (C*(R.u^2+4*X.b⁻¹^2)*R.u^2*‖B-B'‖) := by
      apply Finset.sum_le_sum
      intro p hp
      have hd := polynomial_lipschitz_budget hb hu₀ hu₁ B B' hB hB' p hp
      nlinarith only [mul_le_mul_of_nonneg_left hd hC]
    _ = 5*C*(R.u^2+4*X.b⁻¹^2)*R.u^2*‖B-B'‖ := by simp [polyOrders]; ring
    _ ≤ _ := by rw [← hu]; gcongr

end SigmaModel.Nominal


