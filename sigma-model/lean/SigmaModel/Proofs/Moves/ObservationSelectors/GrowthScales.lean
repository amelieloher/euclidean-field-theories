module

public import SigmaModel.Proofs.Moves.ObservationSelectors.NearbyBounds
public import SigmaModel.Proofs.Moves.ObservationSelectors.Scales

/-!
# Logarithmic read scales for CompactObservationSelectors
P2:L1726–1740.

The finite-difference step is comparable to the reciprocal of the coupling.
The cap radius is a fixed positive constant times the fifth reciprocal power.
-/

public section

open SigmaModel.Compact

namespace SigmaModel.CompactObservationSelectors.SpinParameters

noncomputable section

@[expose] def depth (s₀ : ℕ) (agr b : ℝ) : ℕ := s₀ + ⌈3 / agr * (1 + Real.log b)⌉₊

@[expose] def margin (P : SpinParameters) (κ s : ℕ) : ℕ := κ * (s + P.k + 1)

@[expose] def extraRead (P : SpinParameters) (d : Tests) (Dsw : ℕ) : ℕ :=
  P.k + Dsw + d.rcut + 4 * P.squareSide + 2

theorem retraction_affine {agr : ℝ} (ha : 0 < agr) {b : ℝ} (hb : 1 ≤ b)
    (κ s₀ k : ℕ) :
    ((κ * (depth s₀ agr b + k + 1) : ℕ) : ℝ) ≤
      (κ : ℝ) * (s₀ + 3 / agr + k + 2) * (1 + Real.log b) := by
  have hlog : 0 ≤ Real.log b := Real.log_nonneg hb
  have hu : 0 ≤ 3 / agr * (1 + Real.log b) := by positivity
  have hva := (Nat.ceil_lt_add_one hu).le
  change ((κ * (s₀ + ⌈3 / agr * (1 + Real.log b)⌉₊ + k + 1) : ℕ) : ℝ) ≤ _
  push_cast
  calc
    _ ≤ (κ : ℝ) * (s₀ + (3 / agr * (1 + Real.log b) + 1) + k + 1) := by gcongr
    _ ≤ _ := by
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      nlinarith [mul_nonneg (show 0 ≤ (s₀ : ℝ) + k + 2 by positivity) hlog]

/-- The reciprocal step is smaller than the precision allowed for the slope. -/
theorem step_mul_le_slope {b step K : ℝ} (hb : 1 ≤ b) (hK : 0 ≤ K) (hs : step ≤ b⁻¹)
    (hd : (2 * K) ^ 2 ≤ b) : K * step ≤ b ^ (-1 / 2 : ℝ) / 2 := by
  have hb' : 0 < b := zero_lt_one.trans_le hb
  have hsq : 2 * K ≤ Real.sqrt b := by
    have h := Real.sqrt_le_sqrt hd
    rwa [Real.sqrt_sq (by positivity)] at h
  have hB : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb'
  have he : b ^ (-1 / 2 : ℝ) = (Real.sqrt b)⁻¹ := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.rpow_neg hb'.le, Real.sqrt_eq_rpow]
  refine (mul_le_mul_of_nonneg_left hs hK).trans ?_
  rw [he, ← div_eq_mul_inv, inv_eq_one_div, div_div,
    div_le_div_iff₀ hb' (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right hsq hB.le, Real.sq_sqrt hb'.le]

/-- The bounds at one coupling, including the logarithmic read radius. -/
structure AtScale (P : SpinParameters) (d : Tests) (A : AccuracyBounds)
    (κ s₀ Dsw : ℕ) (agr b w₀ : ℝ) : Prop where
  strength : 1 ≤ b
  flow_strength : P.minStrength ≤ b
  small_w : w₀ / b ^ 5 ≤ A.wmax
  w_le_one : w₀ / b ^ 5 ≤ 1
  small_step : Real.exp (-agr * depth s₀ agr b / 3) < d.τ / 64
  slope : A.derivative * Real.exp (-agr * depth s₀ agr b / 3) ≤ b ^ (-1 / 2 : ℝ) / 2
  curvature : A.derivative * Real.exp (-agr * depth s₀ agr b / 3) ≤ P.slopeFloor / 12
  energy : A.energy * (2 * ((P.k : ℝ) + P.margin κ (depth s₀ agr b)) + 1) ^ 2 *
    (w₀ / b ^ 5) ≤ Real.exp (-agr * depth s₀ agr b)

/-- The finite-difference, smoothing and energy inequalities hold for all large couplings. -/
theorem exists_scale (P : SpinParameters) (hP : P.Valid) (d : Tests) (hτ : 0 < d.τ)
    (A : AccuracyBounds) (hw : 0 < A.wmax) (hE : 0 < A.energy) (hB : 0 < A.derivative)
    (κ s₀ Dsw : ℕ) {agr : ℝ} (ha : 0 < agr) :
    ∃ w₀ b₀ : ℝ, 0 < w₀ ∧ 1 ≤ b₀ ∧
      ∀ b, b₀ ≤ b → AtScale P d A κ s₀ Dsw agr b w₀ := by
  let R₀ : ℝ := (κ : ℝ) * (s₀ + 3 / agr + P.k + 2) + P.k
  have hR₀ : 0 ≤ R₀ := by dsimp [R₀]; positivity
  let M := (2 * R₀ + 1) ^ 2
  have hM : 0 < M := by dsimp [M]; positivity
  let θ := Real.exp (-(agr * ((s₀ : ℝ) + 1) / 3 + 1))
  let w₀ := min 1 (min A.wmax (θ ^ 3 / (A.energy * M)))
  have hθ : 0 < θ := Real.exp_pos _
  have hw₀ : 0 < w₀ := lt_min one_pos (lt_min hw (by positivity))
  let b₀ := max P.minStrength (max (128 / d.τ) (max ((2 * A.derivative) ^ 2)
    (12 * A.derivative / P.slopeFloor)))
  have hb₀ : 1 ≤ b₀ := hP.strength_one.trans (le_max_left _ _)
  refine ⟨w₀, b₀, hw₀, hb₀, fun b hb => ?_⟩
  have hb₁ := hb₀.trans hb
  have hbpos : 0 < b := zero_lt_one.trans_le hb₁
  let s := depth s₀ agr b
  let step := Real.exp (-agr * s / 3)
  obtain ⟨_, hlow, hhi⟩ := difference_step ha s₀ hb₁
  change θ / b ≤ step at hlow
  change step ≤ b⁻¹ at hhi
  have hpow : 1 ≤ b ^ 5 := one_le_pow₀ hb₁
  have hsmall : w₀ / b ^ 5 ≤ w₀ := div_le_self hw₀.le hpow
  have hstep : step < d.τ / 64 := by
    have h := ((le_max_left _ _).trans (le_max_right _ _)).trans hb
    have h₁ := (div_le_iff₀ hτ).mp h
    have h₂ : b⁻¹ ≤ d.τ / 128 := by
      rw [inv_eq_one_div, div_le_div_iff₀ hbpos (by norm_num)]
      nlinarith
    exact hhi.trans_lt (h₂.trans_lt (by linarith))
  refine ⟨hb₁, (le_max_left _ _).trans hb, hsmall.trans
    ((min_le_left _ _).trans' (min_le_right _ _)), hsmall.trans (min_le_left _ _), hstep,
    step_mul_le_slope hb₁ hB.le hhi (((le_max_left _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _))).trans hb), ?_, ?_⟩
  · have h := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hb
    have hh := (div_le_iff₀ (P.slopeFloor_pos hP)).mp h
    refine (mul_le_mul_of_nonneg_left hhi hB.le).trans ?_
    rw [← div_eq_mul_inv, div_le_div_iff₀ hbpos (by norm_num)]
    nlinarith
  have hR : (P.k : ℝ) + P.margin κ s ≤ R₀ * b := by
    have h₁ := retraction_affine ha hb₁ κ s₀ P.k
    have h₂ : 1 + Real.log b ≤ b := by linarith [Real.log_le_sub_one_of_pos hbpos]
    have h₃ : (P.k : ℝ) ≤ P.k * (1 + Real.log b) :=
      le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith [Real.log_nonneg hb₁])
    calc
      _ ≤ R₀ * (1 + Real.log b) := by dsimp [margin, R₀, s]; rw [add_mul]; linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left h₂ hR₀
  have hN : (2 * ((P.k : ℝ) + P.margin κ s) + 1) ^ 2 ≤ M * b ^ 2 := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    nlinarith
  have hwC : A.energy * M * w₀ ≤ θ ^ 3 := by
    have h : w₀ ≤ θ ^ 3 / (A.energy * M) := (min_le_right _ _).trans (min_le_right _ _)
    have h' := (le_div_iff₀ (mul_pos hE hM)).mp h
    linarith [show w₀ * (A.energy * M) = A.energy * M * w₀ by ring]
  have hExp : step ^ 3 = Real.exp (-agr * s) := by
    dsimp [step]
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  change A.energy * (2 * ((P.k : ℝ) + P.margin κ s) + 1) ^ 2 * (w₀ / b ^ 5) ≤ _
  calc
    _ ≤ A.energy * (M * b ^ 2) * (w₀ / b ^ 5) := by gcongr
    _ = A.energy * M * w₀ / b ^ 3 := by field_simp
    _ ≤ θ ^ 3 / b ^ 3 := div_le_div_of_nonneg_right hwC (by positivity)
    _ = (θ / b) ^ 3 := by rw [div_pow]
    _ ≤ step ^ 3 := pow_le_pow_left₀ (by positivity) hlow 3
    _ = _ := hExp

end
end SigmaModel.CompactObservationSelectors.SpinParameters
