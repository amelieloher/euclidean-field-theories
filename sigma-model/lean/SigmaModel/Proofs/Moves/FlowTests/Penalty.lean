module

public import SigmaModel.Proofs.Moves.FlowTests.NormPow
public import SigmaModel.Proofs.Compact.Profiles.Growth
public import SigmaModel.Proofs.Compact.Truncation.PenaltyBasics

/-!
# The penalty of a bond against the chord power (CompactRegularFlowTests)

P2:L1627–1634. After a scale of order `δ ^ (1/4)` the first two derivatives of the penalized bond
energy agree with those of the chord power for chords above `2 √δ`, and both are small below.
-/

public section

open MeasureTheory SigmaModel.Compact SigmaModel.CompactProfiles
open scoped InnerProductSpace

namespace SigmaModel.CompactRegularFlowTests

/-- The growth factor of the penalty. -/
@[expose] noncomputable def penG (π : PassProfile 1 2) : ℝ → ℝ := growth (fun u => 1 - π.f u)

/-- The penalty plus the pair deficit, as a function of the pair deficit. -/
@[expose] noncomputable def penBeta (π : PassProfile 1 2) (δ s : ℝ) : ℝ :=
  ∫ v in (0 : ℝ)..s, penG π (v / δ)

variable (π : PassProfile 1 2) (δ : ℝ)

theorem penG_continuous : Continuous (penG π) := (Compact.growth_smooth π).continuous

theorem penG_one_le {u : ℝ} (hu : 0 ≤ u) : 1 ≤ penG π u := CompactProfiles.growth_ge_one π hu

theorem penBeta_deriv (s : ℝ) : HasDerivAt (penBeta π δ) (penG π (s / δ)) s := by
  have hc : Continuous fun v => penG π (v / δ) :=
    (penG_continuous π).comp (continuous_id.div_const δ)
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem penG_div_deriv (hδ : δ ≠ 0) (s : ℝ) :
    HasDerivAt (fun s => penG π (s / δ))
      (penG π (s / δ) * (1 - π.f (s / δ)) / (4 * s)) s := by
  have hg : HasDerivAt (penG π) (deriv (penG π) (s / δ)) (s / δ) :=
    ((Compact.growth_smooth π).differentiable (by simp) _).hasDerivAt
  have h := hg.comp s ((hasDerivAt_id s).div_const δ)
  refine h.congr_deriv ?_
  unfold penG
  rw [CompactProfiles.growth_deriv]
  by_cases hs : s = 0
  · simp [hs]
  · field_simp

theorem penalty_eq (d : Tests) (s : ℝ) (t : ℝ) :
    d.B s t = penBeta d.penProfile s (t ^ 2 / 2) - t ^ 2 / 2 := by
  have hc : Continuous fun v => penG d.penProfile (v / s) :=
    (penG_continuous d.penProfile).comp (continuous_id.div_const s)
  unfold Tests.B penalty penBeta
  change (∫ v in (0 : ℝ)..t ^ 2 / 2, (penG d.penProfile (v / s) - 1)) = _
  rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _) intervalIntegrable_const]
  simp

/-- The scale which matches the penalty to the chord power. -/
@[expose] noncomputable def penScale : ℝ := 5 / 2 * √(√(4 * δ)) / penG π 2

theorem penScale_pos (hδ : 0 < δ) : 0 < penScale π δ := by
  have h := penG_one_le π (u := 2) (by norm_num)
  have h4 : 0 < √(√(4 * δ)) := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by linarith))
  exact div_pos (by positivity) (by linarith)

theorem penScale_le : penScale π δ ≤ 5 / 2 * √(√(4 * δ)) := by
  have h := penG_one_le π (u := 2) (by norm_num)
  exact div_le_self (by positivity) h

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The first derivative of the scaled `penBeta (‖d‖² / 2)`. -/
@[expose] noncomputable def penK1 (a a1 : E) : ℝ :=
  penScale π δ * (penG π (‖a‖ ^ 2 / 2 / δ) * ⟪a, a1⟫_ℝ)

/-- The second derivative of the scaled `penBeta (‖d‖² / 2)`. -/
@[expose] noncomputable def penK2 (a a1 a2 : E) : ℝ :=
  penScale π δ * (penG π (‖a‖ ^ 2 / 2 / δ) * (‖a1‖ ^ 2 + ⟪a, a2⟫_ℝ) +
    penG π (‖a‖ ^ 2 / 2 / δ) * (1 - π.f (‖a‖ ^ 2 / 2 / δ)) / (4 * (‖a‖ ^ 2 / 2)) *
      ⟪a, a1⟫_ℝ ^ 2)

private theorem half_sq_deriv {d : ℝ → E} {d1 : E} {t : ℝ} (h : HasDerivAt d d1 t) :
    HasDerivAt (fun t => ‖d t‖ ^ 2 / 2) ⟪d t, d1⟫_ℝ t := by
  refine (h.norm_sq.div_const 2).congr_deriv ?_
  ring

theorem penK_deriv {d : ℝ → E} {d1 : E} {t : ℝ} (h : HasDerivAt d d1 t) :
    HasDerivAt (fun t => penScale π δ * penBeta π δ (‖d t‖ ^ 2 / 2)) (penK1 π δ (d t) d1) t :=
  ((penBeta_deriv π δ _).comp t (half_sq_deriv h)).const_mul _

theorem penK1_deriv (hδ : δ ≠ 0) {d d1 : ℝ → E} {a2 : E} {t : ℝ} (h : HasDerivAt d (d1 t) t)
    (h1 : HasDerivAt d1 a2 t) :
    HasDerivAt (fun t => penK1 π δ (d t) (d1 t)) (penK2 π δ (d t) (d1 t) a2) t := by
  have hg := (penG_div_deriv π δ hδ _).comp t (half_sq_deriv h)
  have hi := h.inner ℝ h1
  have hh := (hg.mul hi).const_mul (penScale π δ)
  refine hh.congr_deriv ?_
  simp only [penK2, Function.comp_apply, real_inner_self_eq_norm_sq]
  ring

omit [InnerProductSpace ℝ E] in
private theorem large_eq (hδ : 0 < δ) {a : E} (h : 4 * δ ≤ ‖a‖ ^ 2) :
    penScale π δ * penG π (‖a‖ ^ 2 / 2 / δ) = 5 / 2 * √‖a‖ ∧ π.f (‖a‖ ^ 2 / 2 / δ) = 0 := by
  have h2 : 2 ≤ ‖a‖ ^ 2 / 2 / δ := by
    rw [le_div_iff₀ hδ]
    linarith
  refine ⟨?_, π.zero _ h2⟩
  have hg := CompactProfiles.growth_power π h2
  change penG π _ = penG π 2 / (2 : ℝ) ^ (1 / 4 : ℝ) * _ at hg
  have h4 (x : ℝ) (hx : 0 ≤ x) : x ^ (1 / 4 : ℝ) = √(√x) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hx]
    norm_num
  have he : ‖a‖ ^ 2 / 2 / δ = 2 * (‖a‖ ^ 2 / (4 * δ)) := by
    field_simp
    ring
  have hq : (‖a‖ ^ 2 / 2 / δ) ^ (1 / 4 : ℝ) =
      (2 : ℝ) ^ (1 / 4 : ℝ) * (√‖a‖ / √(√(4 * δ))) := by
    rw [he, Real.mul_rpow (by norm_num) (by positivity)]
    congr 1
    rw [h4 _ (by positivity), Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg _),
      Real.sqrt_div (norm_nonneg _)]
  have hg2 : 0 < penG π 2 := zero_lt_one.trans_le (penG_one_le π (by norm_num))
  have h40 : 0 < √(√(4 * δ)) := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by linarith))
  have h2' : (0 : ℝ) < 2 ^ (1 / 4 : ℝ) := by positivity
  rw [hg, hq, penScale]
  field_simp

/-- The two bond energies have the same derivatives for large chords and small ones below. -/
theorem pen_error (hδ : 0 < δ) {a a1 a2 : E} (ha : ‖a‖ ≤ 2) (ha1 : ‖a1‖ ≤ 4)
    (ha2 : ‖a2‖ ≤ 8) :
    |penK1 π δ a a1 - normPow1 a a1| ≤ 200 * √(√(4 * δ)) ∧
      |penK2 π δ a a1 a2 - normPow2 a a1 a2| ≤ 200 * √(√(4 * δ)) := by
  set q := √(√(4 * δ)) with hq
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  by_cases h : 4 * δ ≤ ‖a‖ ^ 2
  · obtain ⟨hg, hf⟩ := large_eq π δ hδ h
    have h1 : penK1 π δ a a1 = normPow1 a a1 := by
      rw [penK1, ← mul_assoc, hg, normPow1]
      ring
    have h2 : penK2 π δ a a1 a2 = normPow2 a a1 a2 := by
      have ha0 : 0 < ‖a‖ := by
        rcases (norm_nonneg a).eq_or_lt with h0 | h0
        · rw [← h0] at h
          nlinarith
        · exact h0
      have hr : 0 < √‖a‖ := Real.sqrt_pos.mpr ha0
      have hrr : √‖a‖ * √‖a‖ = ‖a‖ := Real.mul_self_sqrt ha0.le
      have e : penK2 π δ a a1 a2 = (penScale π δ * penG π (‖a‖ ^ 2 / 2 / δ)) *
          ((‖a1‖ ^ 2 + ⟪a, a2⟫_ℝ) + (1 - π.f (‖a‖ ^ 2 / 2 / δ)) / (4 * (‖a‖ ^ 2 / 2)) *
            ⟪a, a1⟫_ℝ ^ 2) := by
        unfold penK2
        ring
      rw [e, hg, hf, normPow2]
      set r := √‖a‖ with hrd
      rw [← hrr]
      field_simp
      ring
    rw [h1, h2, sub_self, sub_self, abs_zero]
    exact ⟨by positivity, by positivity⟩
  have hsmall : √‖a‖ ≤ q := by
    refine Real.sqrt_le_sqrt (Real.le_sqrt_of_sq_le ?_)
    linarith
  have hg2 : 0 < penG π 2 := zero_lt_one.trans_le (penG_one_le π (by norm_num))
  set s := ‖a‖ ^ 2 / 2 / δ with hs
  have hs0 : 0 ≤ s := by positivity
  have hs2 : s ≤ 2 := by
    rw [hs, div_le_iff₀ hδ]
    linarith
  have hgs : penG π s ≤ penG π 2 :=
    CompactProfiles.growth_monotone π hs0 (by norm_num : (0 : ℝ) ≤ 2) hs2
  have hg0 : 0 ≤ penG π s := zero_le_one.trans (penG_one_le π hs0)
  have hlam : penScale π δ * penG π s ≤ 5 / 2 * q := by
    have e : penScale π δ * penG π 2 = 5 / 2 * q := by
      rw [penScale, hq]
      field_simp
    exact (mul_le_mul_of_nonneg_left hgs (penScale_pos π δ hδ).le).trans_eq e
  have hlam0 : 0 ≤ penScale π δ * penG π s := mul_nonneg (penScale_pos π δ hδ).le hg0
  have hin : |⟪a, a1⟫_ℝ| ≤ 8 := (abs_real_inner_le_norm _ _).trans
    ((mul_le_mul ha ha1 (norm_nonneg _) (by norm_num)).trans_eq (by norm_num))
  have hin2 : |⟪a, a2⟫_ℝ| ≤ 16 := (abs_real_inner_le_norm _ _).trans
    ((mul_le_mul ha ha2 (norm_nonneg _) (by norm_num)).trans_eq (by norm_num))
  have h11 : ‖a1‖ ^ 2 ≤ 16 := (pow_le_pow_left₀ (norm_nonneg _) ha1 2).trans_eq (by norm_num)
  have hK1 : |penK1 π δ a a1| ≤ 20 * q := by
    have e : penK1 π δ a a1 = (penScale π δ * penG π s) * ⟪a, a1⟫_ℝ := by
      rw [penK1, ← hs]
      ring
    rw [e, abs_mul, abs_of_nonneg hlam0]
    exact (mul_le_mul hlam hin (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hP1 : |normPow1 a a1| ≤ 20 * q := by
    refine (abs_normPow1_le _ _).trans ?_
    have h8 : ‖a‖ * ‖a1‖ ≤ 8 :=
      (mul_le_mul ha ha1 (norm_nonneg _) (by norm_num)).trans_eq (by norm_num)
    have := mul_le_mul hsmall h8 (by positivity) hq0
    linarith
  have hK2 : |penK2 π δ a a1 a2| ≤ 100 * q := by
    have hquot : |(1 - π.f s) / (4 * (‖a‖ ^ 2 / 2)) * ⟪a, a1⟫_ℝ ^ 2| ≤ 8 := by
      have hf := π.bounds s
      have h1 : ⟪a, a1⟫_ℝ ^ 2 ≤ ‖a‖ ^ 2 * ‖a1‖ ^ 2 := by
        have := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm a a1) 2
        rwa [sq_abs, mul_pow] at this
      have h2 : 0 ≤ (1 - π.f s) / (4 * (‖a‖ ^ 2 / 2)) :=
        div_nonneg (by linarith [hf.2]) (by positivity)
      rw [abs_of_nonneg (mul_nonneg h2 (sq_nonneg _))]
      by_cases ha0 : ‖a‖ = 0
      · simp [ha0]
      have ha0' : 0 < ‖a‖ ^ 2 := by positivity
      calc (1 - π.f s) / (4 * (‖a‖ ^ 2 / 2)) * ⟪a, a1⟫_ℝ ^ 2
          ≤ 1 / (4 * (‖a‖ ^ 2 / 2)) * (‖a‖ ^ 2 * ‖a1‖ ^ 2) := by
            gcongr
            linarith [hf.1]
        _ = ‖a1‖ ^ 2 / 2 := by
            field_simp
            ring
        _ ≤ 8 := by linarith
    have e : penK2 π δ a a1 a2 = (penScale π δ * penG π s) *
        ((‖a1‖ ^ 2 + ⟪a, a2⟫_ℝ) +
          (1 - π.f s) / (4 * (‖a‖ ^ 2 / 2)) * ⟪a, a1⟫_ℝ ^ 2) := by
      unfold penK2
      rw [← hs]
      ring
    have hsum : |(‖a1‖ ^ 2 + ⟪a, a2⟫_ℝ) +
        (1 - π.f s) / (4 * (‖a‖ ^ 2 / 2)) * ⟪a, a1⟫_ℝ ^ 2| ≤ 40 := by
      refine (abs_add_le _ _).trans ?_
      have := abs_add_le (‖a1‖ ^ 2) ⟪a, a2⟫_ℝ
      rw [abs_of_nonneg (sq_nonneg ‖a1‖)] at this
      linarith
    rw [e, abs_mul, abs_of_nonneg hlam0]
    exact (mul_le_mul hlam hsum (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hP2 : |normPow2 a a1 a2| ≤ 100 * q := by
    refine (abs_normPow2_le _ _ _).trans ?_
    have h40 : 3 / 2 * ‖a1‖ ^ 2 + ‖a‖ * ‖a2‖ ≤ 40 := by
      have h16 : ‖a‖ * ‖a2‖ ≤ 16 :=
        (mul_le_mul ha ha2 (norm_nonneg _) (by norm_num)).trans_eq (by norm_num)
      linarith
    have := mul_le_mul hsmall h40 (by positivity) hq0
    linarith
  exact ⟨(abs_sub _ _).trans (by linarith), (abs_sub _ _).trans (by linarith)⟩

end SigmaModel.CompactRegularFlowTests
