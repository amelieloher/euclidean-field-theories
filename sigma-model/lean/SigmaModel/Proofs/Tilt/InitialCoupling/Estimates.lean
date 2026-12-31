module

public import SigmaModel.Statements.Bg.Laws.Basic
public import SigmaModel.Defs.Euclid.Basic
public import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Averaged moments of a three-term bound under couplings

General lemmas for `TiltInitialCoupling` (P2:L5626–5633): a `p`-th moment bound as an integral,
the average over a finite set of anchors of the `p`-th moment of a quantity bounded by the sum of
a term on each side and a transport term, and the norm of a slice of a Euclidean product vector.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace SigmaModel.TiltInitialCoupling

/-- A guarded `Lp` bound as a bound for the integral of the `p`-th power. -/
theorem lintegral_enorm_rpow_le_of_euclidLp {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] {μ : Measure Ω} {p : ℝ≥0} (hp : 1 ≤ p) {f : Ω → E} {c : ℝ}
    (hf : MemLp f (p : ℝ≥0∞) μ) (h : euclidLp μ p f ≤ c) :
    ∫⁻ ω, ‖f ω‖ₑ^(p : ℝ) ∂μ ≤ ENNReal.ofReal c ^ (p : ℝ) := by
  have hp0 : (p : ℝ≥0∞) ≠ 0 := by
    rw [ne_eq, ENNReal.coe_eq_zero]
    exact (zero_lt_one.trans_le hp).ne'
  have hpr : (0 : ℝ) < (p : ℝ) := NNReal.coe_pos.mpr (zero_lt_one.trans_le hp)
  have he : eLpNorm f (p : ℝ≥0∞) μ ≤ ENNReal.ofReal c := by
    rw [← ENNReal.ofReal_toReal hf.ne]
    exact ENNReal.ofReal_le_ofReal h
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 ENNReal.coe_ne_top hf.aestronglyMeasurable,
    ENNReal.coe_toReal] at he
  have h' := ENNReal.rpow_le_rpow he hpr.le
  rwa [← ENNReal.rpow_mul, one_div_mul_cancel hpr.ne', ENNReal.rpow_one] at h'

private theorem add_three_rpow_le (a b c : ℝ≥0∞) {p : ℝ} (hp : 1 ≤ p) :
    (a + b + c)^p ≤ (4 : ℝ≥0∞)^(p-1) * (a^p + b^p + c^p) := by
  have h4 : (4 : ℝ≥0∞)^(p-1) = (2 : ℝ≥0∞)^(p-1) * (2 : ℝ≥0∞)^(p-1) := by
    rw [← ENNReal.mul_rpow_of_nonneg _ _ (by linarith)]
    norm_num
  have h1 : (1 : ℝ≥0∞) ≤ (2 : ℝ≥0∞)^(p-1) :=
    (ENNReal.one_rpow (p-1)).symm.le.trans (ENNReal.rpow_le_rpow one_le_two (by linarith))
  calc (a + b + c)^p
      ≤ (2 : ℝ≥0∞)^(p-1) * ((a + b)^p + c^p) := ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp
    _ ≤ (2 : ℝ≥0∞)^(p-1) *
        ((2 : ℝ≥0∞)^(p-1) * (a^p + b^p) + (2 : ℝ≥0∞)^(p-1) * c^p) := by
        gcongr
        · exact ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp
        · exact le_mul_of_one_le_left (zero_le) h1
    _ = (4 : ℝ≥0∞)^(p-1) * (a^p + b^p + c^p) := by
        rw [h4]
        ring

/-- The average over a finite set of anchors of the `p`-th moment of a quantity bounded by a
term on each side of the coupling and a transport term. -/
theorem average_lintegral_rpow_le {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {μ ν : Measure Ω} (π : ι → Measure (Ω × Ω)) (hπ : ∀ x, Bg.IsCoupling μ ν (π x))
    {p : ℝ} (hp : 1 ≤ p) (c A τ : ℝ≥0∞) (Φ T : ι → Ω × Ω → ℝ≥0∞) (F G : ι → Ω → ℝ≥0∞)
    (hF : ∀ x, Measurable (F x)) (hG : ∀ x, Measurable (G x)) (hT : ∀ x, Measurable (T x))
    (hΦ : ∀ x z, Φ x z ≤ c * (F x z.1 + T x z + G x z.2))
    (hFp : ∀ x, ∫⁻ ω, F x ω ^ p ∂μ ≤ A^p) (hGp : ∀ x, ∫⁻ ω, G x ω ^ p ∂ν ≤ A^p)
    (hTp : (∑ x, ∫⁻ z, T x z ^ p ∂π x) / (Fintype.card ι : ℝ≥0∞) ≤ τ) :
    (∑ x, ∫⁻ z, Φ x z ^ p ∂π x) / (Fintype.card ι : ℝ≥0∞) ≤
      c^p * (4 : ℝ≥0∞)^(p-1) * (2 * A^p + τ) := by
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  set K : ℝ≥0∞ := c^p * (4 : ℝ≥0∞)^(p-1) with hK
  have key : ∀ x, ∫⁻ z, Φ x z ^ p ∂π x ≤ K * (2 * A^p + ∫⁻ z, T x z ^ p ∂π x) := by
    intro x
    have hF1 : Measurable fun z : Ω × Ω => F x z.1 ^ p :=
      ((hF x).comp measurable_fst).pow_const p
    have hG2 : Measurable fun z : Ω × Ω => G x z.2 ^ p :=
      ((hG x).comp measurable_snd).pow_const p
    have hTm : Measurable fun z : Ω × Ω => T x z ^ p := (hT x).pow_const p
    have h1 : ∫⁻ z, F x z.1 ^ p ∂π x = ∫⁻ ω, F x ω ^ p ∂μ := by
      rw [← (hπ x).1, lintegral_map ((hF x).pow_const p) measurable_fst]
    have h2 : ∫⁻ z, G x z.2 ^ p ∂π x = ∫⁻ ω, G x ω ^ p ∂ν := by
      rw [← (hπ x).2, lintegral_map ((hG x).pow_const p) measurable_snd]
    have hpt : ∀ z, Φ x z ^ p ≤ K * (F x z.1 ^ p + T x z ^ p + G x z.2 ^ p) := by
      intro z
      refine (ENNReal.rpow_le_rpow (hΦ x z) hp0).trans ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp0, hK, mul_assoc]
      exact mul_le_mul_right (add_three_rpow_le _ _ _ hp) _
    refine (lintegral_mono hpt).trans ?_
    have hsum : Measurable fun z : Ω × Ω => F x z.1 ^ p + T x z ^ p + G x z.2 ^ p :=
      (hF1.add hTm).add hG2
    rw [lintegral_const_mul K hsum, lintegral_add_right _ hG2, lintegral_add_left hF1, h1, h2]
    refine mul_le_mul_right ?_ K
    calc (∫⁻ ω, F x ω ^ p ∂μ) + (∫⁻ z, T x z ^ p ∂π x) + ∫⁻ ω, G x ω ^ p ∂ν
        ≤ A^p + (∫⁻ z, T x z ^ p ∂π x) + A^p :=
          add_le_add (add_le_add (hFp x) le_rfl) (hGp x)
      _ = 2 * A^p + ∫⁻ z, T x z ^ p ∂π x := by ring
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  have hc0 : (Fintype.card ι : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hct : (Fintype.card ι : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [ENNReal.div_le_iff hc0 hct]
  rw [ENNReal.div_le_iff hc0 hct] at hTp
  calc ∑ x, ∫⁻ z, Φ x z ^ p ∂π x
      ≤ ∑ x, K * (2 * A^p + ∫⁻ z, T x z ^ p ∂π x) := Finset.sum_le_sum fun x _ => key x
    _ = K * ((Fintype.card ι : ℝ≥0∞) * (2 * A^p) + ∑ x, ∫⁻ z, T x z ^ p ∂π x) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul]
    _ ≤ K * ((Fintype.card ι : ℝ≥0∞) * (2 * A^p) + τ * (Fintype.card ι : ℝ≥0∞)) := by
        gcongr
    _ = K * (2 * A^p + τ) * (Fintype.card ι : ℝ≥0∞) := by ring

/-- The constants of the averaged bound: the reference part is absorbed in `(C g)^p` and the
transport part in the tolerance. -/
theorem constant_le {p c A B δ : ℝ} (hp : 1 ≤ p) (hc0 : 0 ≤ c) (hc : c ≤ 2) (hA : 0 ≤ A)
    (hAB : 4 * c * A ≤ B) (hδ : 0 ≤ δ) :
    ENNReal.ofReal c ^ p * (4 : ℝ≥0∞)^(p-1) *
        (2 * ENNReal.ofReal A ^ p + ENNReal.ofReal (δ / ((2 : ℝ)^p * (4 : ℝ)^(p-1)))) ≤
      ENNReal.ofReal (B^p + δ) := by
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  have h4 : (0 : ℝ) < (4 : ℝ)^(p-1) := Real.rpow_pos_of_pos (by norm_num) _
  have h2 : (0 : ℝ) < (2 : ℝ)^p := Real.rpow_pos_of_pos (by norm_num) _
  set τ := δ / ((2 : ℝ)^p * (4 : ℝ)^(p-1)) with hτ
  have hτ0 : 0 ≤ τ := by positivity
  have hB : 0 ≤ B := le_trans (by positivity) hAB
  have e4 : (4 : ℝ≥0∞)^(p-1) = ENNReal.ofReal ((4 : ℝ)^(p-1)) := by
    rw [← ENNReal.ofReal_rpow_of_pos (by norm_num : (0 : ℝ) < 4)]
    norm_num
  have e2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
  have hcp : 0 ≤ c^p := Real.rpow_nonneg hc0 _
  have hAp : 0 ≤ A^p := Real.rpow_nonneg hA _
  rw [e4, e2, ENNReal.ofReal_rpow_of_nonneg hc0 hp0, ENNReal.ofReal_rpow_of_nonneg hA hp0,
    ← ENNReal.ofReal_mul (show (0 : ℝ) ≤ 2 by norm_num),
    ← ENNReal.ofReal_add (mul_nonneg zero_le_two hAp) hτ0, ← ENNReal.ofReal_mul hcp,
    ← ENNReal.ofReal_mul (mul_nonneg hcp h4.le)]
  refine ENNReal.ofReal_le_ofReal ?_
  have first : c^p * (4 : ℝ)^(p-1) * (2 * A^p) ≤ B^p := by
    have e : (4 : ℝ)^p = (4 : ℝ)^(p-1) * 4 := by
      conv_lhs => rw [show p = (p-1) + 1 by ring]
      rw [Real.rpow_add_one (by norm_num)]
    have hle : (4 : ℝ)^(p-1) * 2 ≤ (4 : ℝ)^p := by
      rw [e]
      exact mul_le_mul_of_nonneg_left (by norm_num) h4.le
    calc c^p * (4 : ℝ)^(p-1) * (2 * A^p) = ((4 : ℝ)^(p-1) * 2) * (c^p * A^p) := by ring
      _ ≤ (4 : ℝ)^p * (c^p * A^p) := mul_le_mul_of_nonneg_right hle (by positivity)
      _ = (4 * c * A)^p := by
          rw [Real.mul_rpow (by positivity) hA, Real.mul_rpow (by norm_num) hc0]
          ring
      _ ≤ B^p := Real.rpow_le_rpow (by positivity) hAB hp0
  have second : c^p * (4 : ℝ)^(p-1) * τ ≤ δ := by
    have hcp : c^p ≤ (2 : ℝ)^p := Real.rpow_le_rpow hc0 hc hp0
    calc c^p * (4 : ℝ)^(p-1) * τ ≤ (2 : ℝ)^p * (4 : ℝ)^(p-1) * τ := by gcongr
      _ = δ := by
          rw [hτ]
          exact mul_div_cancel₀ _ (mul_pos h2 h4).ne'
  rw [mul_add]
  exact add_le_add first second

/-- A slice of a vector of the Euclidean product space has at most its norm. -/
theorem norm_le_of_slice {ι κ : Type*} [Fintype ι] [Fintype κ]
    (w : EuclideanSpace ℝ (ι × κ)) (u : EuclideanSpace ℝ κ) (a : ι)
    (h : ∀ c, u c = w (a, c)) : ‖u‖ ≤ ‖w‖ := by
  classical
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  rw [Fintype.sum_prod_type]
  refine le_trans (le_of_eq ?_) (Finset.single_le_sum
    (f := fun i => ∑ c, ‖w (i, c)‖^2) (fun i _ => by positivity) (Finset.mem_univ a))
  exact Finset.sum_congr rfl fun c _ => by rw [h]

end SigmaModel.TiltInitialCoupling
