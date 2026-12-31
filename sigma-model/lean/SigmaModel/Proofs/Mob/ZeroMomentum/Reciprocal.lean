module

public import SigmaModel.Proofs.FormCalc.Response.Response
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Two-time comparison of response and mobility, L5684–L5695. -/

public section

namespace SigmaModel.MobZeroMomentumBounds

open MeasureTheory
open scoped ComplexConjugate

/-- The constrained minimum increases with the penalty parameter. -/
theorem mobility_mono {ι : Type*} [MeasurableSpace ι] {n : ℕ}
    {μ : Measure (Config ι n)} {X : Config ι n → ℂ}
    {z w : ℝ} (hz : 0 ≤ z) (hzw : z ≤ w) :
    mobilityMin μ X z ≤ mobilityMin μ X w := by
  classical
  let S := {v ∈ gradGraph μ | ∫ q, conj (X q) * (v.fst q - X q) ∂μ = 0}
  let E (t : ℝ) (v : WithLp 2 (FunL2 μ × FormL2 μ)) :=
    ‖v.snd‖ ^ 2 + t * ∫ q, ‖v.fst q - X q‖ ^ 2 ∂μ
  have hset (t : ℝ) : mobilityMin μ X t = sInf (E t '' S) := by
    unfold mobilityMin
    congr 1
    ext e
    change (∃ v ∈ gradGraph μ, _ ∧ e = E t v) ↔ ∃ v ∈ S, E t v = e
    constructor
    · rintro ⟨v, hv, ho, rfl⟩
      exact ⟨v, ⟨hv, ho⟩, rfl⟩
    · rintro ⟨v, ⟨hv, ho⟩, rfl⟩
      exact ⟨v, hv, ho, rfl⟩
  rw [hset, hset]
  by_cases hs : S.Nonempty
  · apply le_csInf (hs.image _)
    rintro _ ⟨v, hv, rfl⟩
    calc
      sInf (E z '' S) ≤ E z v := by
        apply csInf_le
        · refine ⟨0, ?_⟩
          rintro _ ⟨u, _, rfl⟩
          dsimp [E]
          positivity
        · exact ⟨v, hv, rfl⟩
      _ ≤ E w v := by
        exact add_le_add_right (mul_le_mul_of_nonneg_right hzw
          (integral_nonneg fun _ => sq_nonneg _)) _
  · rw [Set.not_nonempty_iff_eq_empty.mp hs, Set.image_empty, Set.image_empty]

private theorem inverse_bounds {x y q e : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hq : 0 < q) (he : 0 ≤ e) (hes : e ≤ 1 / 4)
    (hxl : 1 - e ≤ x) (hxu : x ≤ 1 + e) (hyl : 1 - e ≤ y)
    (hxq : x ≤ q) (hinv : 4 * x⁻¹ - y⁻¹ ≤ 3 * q⁻¹) :
    |q - 1| ≤ 4 * e := by
  have hxi : 1 - e ≤ x⁻¹ := by
    rw [← one_div]
    apply (le_div_iff₀ hx).2
    calc
      (1 - e) * x ≤ (1 - e) * (1 + e) :=
        mul_le_mul_of_nonneg_left hxu (by linarith)
      _ ≤ 1 := by nlinarith [sq_nonneg e]
  have hyi : y⁻¹ ≤ 1 + 2 * e := by
    rw [← one_div]
    apply (div_le_iff₀ hy).2
    calc
      1 ≤ (1 + 2 * e) * (1 - e) := by nlinarith [mul_nonneg he (show 0 ≤ 1 - 2 * e by linarith)]
      _ ≤ (1 + 2 * e) * y := mul_le_mul_of_nonneg_left hyl (by linarith)
  have hqi : 1 - 2 * e ≤ q⁻¹ := by linarith
  rw [← one_div] at hqi
  have hqmul := (le_div_iff₀ hq).1 hqi
  have hqu : q ≤ 1 + 4 * e := by
    apply (le_of_mul_le_mul_left ?_ (show 0 < 1 - 2 * e by linarith))
    calc
      (1 - 2 * e) * q ≤ 1 := hqmul
      _ ≤ (1 - 2 * e) * (1 + 4 * e) := by
        nlinarith [mul_nonneg he (show 0 ≤ 1 - 4 * e by linarith)]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Two response estimates at penalties in ratio four control the mobility at
the larger penalty. The proof uses the reciprocal relation and monotonicity. -/
theorem mobility_of_two_responses {ι : Type*} [MeasurableSpace ι] {n : ℕ}
    {μ : Measure (Config ι n)} {X : Config ι n → ℂ}
    (p : WithLp 2 (FunL2 μ × FormL2 μ)) (hp : p ∈ gradGraph μ)
    (hclosed : ∀ d, WithLp.toLp 2 ((0 : FunL2 μ), d) ∈ gradGraph μ → d = 0)
    (hu : p.fst ≠ 0) (hd : p.snd ≠ 0) (hX : p.fst =ᵐ[μ] X)
    {z θ e : ℝ} (hz : 0 < z) (hθ : 0 < θ) (he : 0 ≤ e) (hes : e ≤ 1 / 4)
    (hlo : 1 - e ≤ responseMin μ X z / θ)
    (hhi : responseMin μ X z / θ ≤ 1 + e)
    (hlo₂ : 1 - e ≤ responseMin μ X (z / 4) / θ) :
    |mobilityMin μ X z / θ - 1| ≤ 4 * e := by
  obtain ⟨hm, hb, h₁⟩ := FormCalc.ResponseReciprocal.proof μ p hclosed hp hu hd X hX z hz
  obtain ⟨hm₂, hb₂, h₂⟩ := FormCalc.ResponseReciprocal.proof μ p hclosed hp hu hd X hX
    (z / 4) (by positivity)
  have hmono := mobility_mono (μ := μ) (X := X) (by positivity : 0 ≤ z / 4)
    (by linarith : z / 4 ≤ z)
  have hi := inv_anti₀ hb₂ hmono
  have ha : 0 < z * ‖p.fst‖ ^ 2 := by positivity
  have hadd : (responseMin μ X (z / 4))⁻¹ =
      4 * (z * ‖p.fst‖ ^ 2)⁻¹ + (mobilityMin μ X (z / 4))⁻¹ := by
    rw [h₂]
    congr 1
    rw [show z / 4 * ‖p.fst‖ ^ 2 = (z * ‖p.fst‖ ^ 2) / 4 by ring, inv_div]
    rfl
  apply inverse_bounds (div_pos hm hθ) (div_pos hm₂ hθ) (div_pos hb hθ)
    he hes hlo hhi hlo₂
  · apply div_le_div_of_nonneg_right _ hθ.le
    apply (inv_le_inv₀ hb hm).mp
    linarith only [h₁, inv_nonneg.mpr ha.le]
  · rw [inv_div, inv_div, inv_div]
    have h : 4 * (responseMin μ X z)⁻¹ - (responseMin μ X (z / 4))⁻¹ ≤
        3 * (mobilityMin μ X z)⁻¹ := by linarith only [h₁, hadd, hi]
    have hm' := mul_le_mul_of_nonneg_left h hθ.le
    simpa only [div_eq_mul_inv] using (show
      4 * (θ * (responseMin μ X z)⁻¹) - θ * (responseMin μ X (z / 4))⁻¹ ≤
      3 * (θ * (mobilityMin μ X z)⁻¹) by linarith only [hm'])

end SigmaModel.MobZeroMomentumBounds
