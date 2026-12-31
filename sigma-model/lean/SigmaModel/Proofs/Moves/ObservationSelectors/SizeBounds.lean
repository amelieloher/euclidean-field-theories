module

public import SigmaModel.Proofs.Moves.ObservationSelectors.GrowthScales

/-!
# Uniform size bounds for the selectors
P2:L1708–1714, L1736–1740, L1746–1754, L1769.

The spin weights require an order-nine bound at the scale b. The read radius
is logarithmic, and the normalization in the zonal average is polynomial.
-/

public section

open SigmaModel.Compact SigmaModel.MovesMixture

namespace SigmaModel.CompactObservationSelectors.SpinParameters

noncomputable section

variable {P : SpinParameters} (hP : P.Valid) (d : Tests) (κ s₀ Dsw : ℕ) {agr : ℝ}

/-- A common coefficient bounds every spin read square by its logarithmic scale. -/
@[expose] def readCoefficient (P : SpinParameters) (d : Tests) (κ s₀ Dsw : ℕ) (agr : ℝ) : ℝ :=
  (κ : ℝ) * (s₀ + 3 / agr + P.k + 2) + P.extraRead d Dsw

theorem readCoefficient_nonneg (ha : 0 < agr) : 0 ≤ P.readCoefficient d κ s₀ Dsw agr := by
  unfold readCoefficient
  positivity

include hP in
theorem readRadius_le_affine (ha : 0 < agr) {b : ℝ} (hb : 1 ≤ b) (high : Bool) :
    (P.readSize d (P.margin κ (depth s₀ agr b)) Dsw high : ℝ) ≤
      P.readCoefficient d κ s₀ Dsw agr * (1 + Real.log b) := by
  have hR := P.radius_le hP high
  have h₁ : P.readSize d (P.margin κ (depth s₀ agr b)) Dsw high ≤
      P.margin κ (depth s₀ agr b) + P.extraRead d Dsw := by
    unfold readSize extraRead
    omega
  have h₂ := retraction_affine ha hb κ s₀ P.k
  have h₃ : ((P.extraRead d Dsw : ℕ) : ℝ) ≤ P.extraRead d Dsw * (1 + Real.log b) :=
    le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith [Real.log_nonneg hb])
  refine (Nat.cast_le.mpr h₁).trans ?_
  rw [Nat.cast_add, readCoefficient, add_mul]
  exact add_le_add h₂ h₃

theorem readEnlargement_le (ha : 0 < agr) {b : ℝ} (hb : 1 ≤ b)
    (extra m : ℕ) {B : ℝ}
    (hB : m * P.readCoefficient d κ s₀ Dsw agr + extra ≤ B) :
    m * (P.margin κ (depth s₀ agr b) + P.extraRead d Dsw) + extra
      ≤ ⌈B * (1 + Real.log b)⌉₊ := by
  have hlog : 1 ≤ 1 + Real.log b := by linarith [Real.log_nonneg hb]
  have h₁ := retraction_affine ha hb κ s₀ P.k
  have h₂ : ((P.extraRead d Dsw : ℕ) : ℝ) ≤ P.extraRead d Dsw * (1 + Real.log b) :=
    le_mul_of_one_le_right (Nat.cast_nonneg _) hlog
  have h₃ : (extra : ℝ) ≤ extra * (1 + Real.log b) :=
    le_mul_of_one_le_right (Nat.cast_nonneg _) hlog
  apply (Nat.cast_le (α := ℝ)).mp
  push_cast
  refine le_trans ?_ (Nat.le_ceil _)
  calc
    _ ≤ (m * P.readCoefficient d κ s₀ Dsw agr + extra) * (1 + Real.log b) := by
      rw [add_mul, mul_assoc, readCoefficient, add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (Nat.cast_nonneg _)) h₃
    _ ≤ _ := mul_le_mul_of_nonneg_right hB (zero_le_one.trans hlog)

include hP in
/-- Order-nine jets of every weight are bounded by a constant times the 63rd power. -/
theorem exists_nine_bound {n : ℕ} (hn : 3 ≤ n) (ha : 0 < agr) {w₀ : ℝ} (hw : 0 < w₀) :
    ∃ J₉ : ℝ, 0 < J₉ ∧
      ∀ (b : ℝ), 1 ≤ b → let ε := w₀ / b ^ 5 / 2
      ε ≤ 1 / 2 →
      ∀ (R : ℕ) [NeZero R] (Δ : Finset (Site R R) → Config (Site R R) n → Config (Site R R) n → ℝ)
        (step : ℝ) (high : Bool) (y : Site R R) (o : Sph n),
      let W := P.weightData d b step (P.margin κ (depth s₀ agr b)) Dsw Δ high y
      IsClosed (W.rawSet hn o) →
      ∀ (Z : Type) [Fintype Z] (i : Site R R → Z) (z : Sph n),
      smoothBound (fun q : Config Z n => W.weight hn ε o (q ∘ i) z) 9 (J₉ * b ^ (63 : ℝ)) := by
  obtain ⟨J, hJ, hj⟩ := WeightData.exists_weight_jets hn 9
  let R₀ := P.readCoefficient d κ s₀ Dsw agr
  have hR₀ : 0 ≤ R₀ := readCoefficient_nonneg d κ s₀ Dsw ha
  let M := 1 + (2 * R₀ + 1) ^ 2
  have hM : 0 < M := by dsimp [M]; positivity
  let J₉ := J * M ^ 9 * (2 / w₀) ^ 9
  refine ⟨J₉, by dsimp [J₉]; positivity, ?_⟩
  intro b hb ε hε' R _ Δ step high y o W hc Z _ i z
  have hb' : 0 < b := zero_lt_one.trans_le hb
  have hε : 0 < ε := by dsimp [ε]; positivity
  have h₁ : (W.readRadius : ℝ) ≤ R₀ * b :=
    (readRadius_le_affine hP d κ s₀ Dsw ha hb high).trans
      (mul_le_mul_of_nonneg_left (by linarith [Real.log_le_sub_one_of_pos hb']) hR₀)
  have hcard : (W.readSet.card : ℝ) ≤ (2 * (W.readRadius : ℝ) + 1) ^ 2 := by
    exact_mod_cast MovesMixture.card_ball_le y W.readRadius
  have hc' : 1 + (W.readSet.card : ℝ) ≤ M * b ^ 2 := by
    have h₂ : (2 * (W.readRadius : ℝ) + 1) ^ 2 ≤ (2 * R₀ + 1) ^ 2 * b ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by nlinarith) _
    dsimp [M]
    nlinarith [show 1 ≤ b ^ 2 from one_le_pow₀ hb]
  refine (hj R W o hc ε hε hε' Z i z).mono ?_
  have he : J * (M * b ^ 2) ^ 9 / ε ^ 9 = J₉ * b ^ (63 : ℝ) := by
    rw [show (63 : ℝ) = ((63 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    dsimp [ε, J₉]
    field_simp
  refine (div_le_div_of_nonneg_right ?_ (by positivity)).trans_eq he
  gcongr

end
end SigmaModel.CompactObservationSelectors.SpinParameters
