module

import KPZ.Proofs.Common.Covariance
public import KPZ.Statements.Sec10.BoundedInput
public import KPZ.Statements.Sec10.Defs.Covariance
import KPZ.Proofs.Common.Localisation
import KPZ.Proofs.Common.HeightMoments
import KPZ.Proofs.Sec08.Decay.Upper
import KPZ.Proofs.Foundations.Flow.Stationary.Tools

/-! The two distance regimes of Lemma 8.12 in units with period at least eight.
The large-distance estimate uses a clipped logarithm of each local mass. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.Decay

open Foundations

public theorem scaled_bound (h : BoundedStationaryInput.Stmt) (η : Mollifier) (C₀ p : ℝ)
    (hC₀ : 1 ≤ C₀) (hp : 0 < p) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (l : ℝ≥0∞), 8 ≤ l → l < ⊤ →
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
      ∀ d v : ℝ, Window C₀ d v → d ≤ 8 → ENNReal.ofReal d ≤ l →
      ∀ μ : Measure Height, IsStationaryLaw η d v l μ →
      ∀ t b : ℝ, t ∈ Ioc 0 64 → b ∈ Icc 1 64 → ∀ z : Plane,
      |stationaryMeanCovariance η d v μ P ξ t b 0 z| ≤ C * (1 + torusNorm l z) ^ (-p) := by
  obtain ⟨_, _, h₄⟩ := h η C₀ 4 hC₀ (by norm_num)
  obtain ⟨_, _, htail⟩ := h η C₀ (4 * p) hC₀ (by positivity)
  obtain ⟨A, hA, h₄⟩ := h₄ 128 (by norm_num)
  obtain ⟨D, hD, htail⟩ := htail 128 (by norm_num)
  let B := A ^ 4 + 1
  let R := 2 * A ^ 4 + 16 * D
  refine ⟨(2 * B + (3 * B + 4 * R)) * 9 ^ p, by dsimp [B, R]; positivity, ?_⟩
  intro l hl hlt Ω _ P _ ξ hξ d v hw hd₈ hdl μ hμ t b ht hb z
  let : IsProbabilityMeasure μ := hμ.1
  let Q := μ.prod P
  let ζ (f : NoiseSpace l) (q : Height × Ω) := ξ f q.2
  have hζ := StationaryProof.product_noise hξ μ
  have hind := StationaryProof.product_indep hξ μ (Ici (0 : ℝ) ×ˢ (univ : Set Plane))
  have hfst : Q.map Prod.fst = μ := measurePreserving_fst.map_eq
  have h₄ := (h₄ l hl hlt _ Q ζ hζ d v hw hdl μ hμ Prod.fst measurable_fst hfst hind).2
  have htail := (htail l hl hlt _ Q ζ hζ d v hw hdl μ hμ Prod.fst measurable_fst hfst hind).2
  have ht' : t ∈ Icc (0 : ℝ) 128 := ⟨ht.1.le, by linarith [ht.2]⟩
  have hb' : b ∈ Icc (1 : ℝ) 128 := ⟨hb.1, by linarith [hb.2]⟩
  let W (x : Plane) (q : Height × Ω) :=
    smoothedHeight b (flow η d v ξ 0 t q.1 q.2) x - smoothedHeight 1 q.1 x - 0
  have hW (x : Plane) : MemLp (W x) 4 Q ∧ eLpNorm (W x) 4 Q ≤ ENNReal.ofReal A := by
    have H := h₄ t b ht' hb' x
    have he (q : Height × Ω) : flow η d v ζ 0 t q.1 q = flow η d v ξ 0 t q.1 q.2 := by
      rfl
    simpa only [he, W, sub_zero, ENNReal.ofReal_ofNat] using And.intro H.1 H.2.1
  have hW₂ (x : Plane) : MemLp (W x) 2 Q :=
    (hW x).1.mono_exponent (by norm_num)
  have hV (x : Plane) :
      MemLp (fun q : Height × Ω => smoothedHeight b (flow η d v ξ 0 t q.1 q.2) x) 2 Q :=
    future_memLp hw.d_pos hw.v_pos.le hdl hlt hμ x (hW₂ x)
  have hB (x : Plane) : (∫ q, W x q ^ 2 ∂Q) ≤ B := by
    simpa only [B, mul_one, one_pow] using
      KPZ.second_moment_from_fourth (A := 1) one_pos (hW x).1
        (by simpa only [mul_one] using (hW x).2) hA.le
  let r := torusNorm l z
  have hr : 0 ≤ r := Metric.infDist_nonneg
  have hweight : 0 ≤ (1 + r) ^ (-p) := Real.rpow_nonneg (by positivity) _
  by_cases hs : r < 8
  · have hs' : 1 + r ≤ 9 := by linarith
    have hc := covariance_crude_upper (m := 0) z B hV (fun x => ⟨hW₂ x, hB x⟩)
    have hwgt := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < 1 + r) hs' (neg_nonpos.mpr hp.le)
    have he : (9 : ℝ) ^ p * 9 ^ (-p) = 1 := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 9), add_neg_cancel, Real.rpow_zero]
    calc
      _ ≤ 2 * B := hc
      _ = (2 * B * 9 ^ p) * 9 ^ (-p) := by rw [mul_assoc, he, mul_one]
      _ ≤ (2 * B * 9 ^ p) * (1 + r) ^ (-p) :=
        mul_le_mul_of_nonneg_left hwgt (by dsimp [B]; positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by dsimp [B, R]; positivity))
          (by positivity)) hweight
  have hs₈ : 8 ≤ r := le_of_not_gt hs
  let ρ := r / 4
  have hρ : 1 ≤ ρ := by dsimp [ρ]; linarith
  have hsep : 2 * (ρ + d / 8) < torusNorm l z := by change _ < r; dsimp [ρ]; linarith
  let δ := ρ ^ (-p)
  have hδ : 0 < δ := Real.rpow_pos_of_pos (zero_lt_one.trans_le hρ) _
  have hδ₁ : δ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hρ (neg_nonpos.mpr hp.le)
  have hpow : ρ ^ (-(4 * p)) = δ ^ 4 := by
    change ρ ^ (-(4 * p)) = (ρ ^ (-p)) ^ (4 : ℕ)
    rw [← Real.rpow_mul_natCast (zero_le_one.trans hρ)]
    congr 1
    push_cast
    ring
  have hlocal (x : Plane) :
      ∃ f : Height × Ω → ℝ, Measurable[(inferInstance : MeasurableSpace Height).prod
        (noiseSigma ξ {q : ℝ × Plane | q.1 ∈ Icc 0 t ∧ torusNorm l (q.2 - x) ≤ ρ + d / 8})] f ∧
        MemLp f 2 Q ∧ (∫ q, (W x q - f q) ^ 2 ∂Q) ≤ R * 1 ^ 2 * δ ^ 2 := by
    obtain ⟨ν, hν, hνeq, _, hpath⟩ := (htail t b ht' hb' x).2.2
    let : IsMarkovKernel ν := hν
    have hp' := hpath ρ hρ
    rw [hpow] at hp'
    obtain ⟨f, hfm, hf, he⟩ := local_log_approximation hw.d_pos hw.v_pos.le hdl hlt hξ hμ
      ht.1 (zero_lt_one.trans_le hb.1) x (inv_pos.mpr hδ)
      (mul_nonneg hD.le (by positivity)) ν hνeq 0 hp' (hW x).1
    refine ⟨f, hfm, hf, he.trans ?_⟩
    change (2 / δ⁻¹ ^ 2) * (∫ q, W x q ^ 4 ∂Q) +
      (8 * (1 + δ⁻¹ ^ 2)) * (D * δ ^ 4) ≤ _
    have h4 := KPZ.fourth_moment_bound hA.le (hW x).1 (hW x).2
    have hδ₂ : δ ^ 2 ≤ 1 := by simpa only [one_pow] using pow_le_pow_left₀ hδ.le hδ₁ 2
    have hfirst : 2 / δ⁻¹ ^ 2 = 2 * δ ^ 2 := by field_simp
    have hsecond : (8 * (1 + δ⁻¹ ^ 2)) * (D * δ ^ 4) = 8 * D * δ ^ 2 * (1 + δ ^ 2) := by
      field_simp
      ring
    rw [hfirst, hsecond]
    calc
      _ ≤ (2 * δ ^ 2) * A ^ 4 + (8 * D * δ ^ 2) * (1 + 1) :=
        add_le_add (mul_le_mul_of_nonneg_left h4 (by positivity))
          (mul_le_mul_of_nonneg_left (add_le_add le_rfl hδ₂) (by positivity))
      _ = _ := by dsimp [R]; ring
  have hc := covariance_upper_by_approximation (m := 0) (A := 1) hξ.toIsWhiteNoise hsep hV
    one_pos (show 0 ≤ B by dsimp [B]; positivity) (show 0 ≤ R by dsimp [R]; positivity)
    hδ hδ₁ (fun x => ⟨hW₂ x, by simpa only [one_pow, mul_one] using hB x⟩) hlocal
  have hrρ : 1 + r ≤ 9 * ρ := by dsimp [ρ]; linarith
  have hδw : δ ≤ 9 ^ p * (1 + r) ^ (-p) := by
    have hx := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < 1 + r) hrρ (neg_nonpos.mpr hp.le)
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 9) (by positivity : 0 ≤ ρ)] at hx
    have he : (9 : ℝ) ^ p * 9 ^ (-p) = 1 := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 9), add_neg_cancel, Real.rpow_zero]
    have hx' := mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ (9 : ℝ) ^ p)
    rwa [← mul_assoc, he, one_mul] at hx'
  simp only [one_pow, mul_one] at hc
  calc
    _ ≤ (3 * B + 4 * R) * δ := hc
    _ ≤ (3 * B + 4 * R) * (9 ^ p * (1 + r) ^ (-p)) :=
      mul_le_mul_of_nonneg_left hδw (by dsimp [B, R]; positivity)
    _ = ((3 * B + 4 * R) * 9 ^ p) * (1 + r) ^ (-p) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by dsimp [B]; positivity))
        (by positivity)) hweight

end KPZ.Decay
