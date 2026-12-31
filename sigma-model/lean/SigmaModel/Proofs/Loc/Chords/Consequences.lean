module

public import SigmaModel.Statements.Loc.Chords
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! The tail and fixed-order estimates of `LocChordConsequences` (L3032-L3033, L3108). -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel

private theorem evenOrderInWindow (s : ℝ) (hs : 4 ≤ s) :
    ∃ p : ℕ, Even p ∧ 2 ≤ p ∧ s ^ (3 / 2 : ℝ) / 2 ≤ (p : ℝ) ∧
      (p : ℝ) ≤ s ^ (3 / 2 : ℝ) := by
  let u := s ^ (3 / 2 : ℝ)
  have hu : 4 ≤ u := hs.trans (by
    dsimp [u]
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (show 1 ≤ s by linarith) (by norm_num : (1 : ℝ) ≤ 3 / 2))
  let k := ⌊u / 2⌋₊
  have hk : (k : ℝ) ≤ u / 2 := Nat.floor_le (by linarith)
  have hk' : u / 2 < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hk₁ : 1 ≤ k := by
    by_contra! h
    have : k = 0 := by omega
    simp [this] at hk'
    linarith
  refine ⟨k + k, ⟨k, rfl⟩, by omega, ?_, ?_⟩ <;> push_cast
  · change u / 2 ≤ (k : ℝ) + k
    linarith
  · change (k : ℝ) + k ≤ u
    linarith

private theorem chordTailMomentAbsorb {s c C : ℝ} {p : ℕ}
    (hs : 4 ≤ s) (hlarge : (12 * C) ^ 4 ≤ s) (hc : 0 < c) (hC : 1 ≤ C)
    (hp : 2 ≤ p) (hpu : (p : ℝ) ≤ s ^ (3 / 2 : ℝ)) :
    C * Real.sqrt p + C * Real.exp (-c * s ^ 8 / p) ≤ s / 6 := by
  have hs₀ : 0 < s := by linarith
  have hs₁ : 1 ≤ s := by linarith
  have hp₀ : 0 < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hquarter : 12 * C ≤ s ^ (1 / 4 : ℝ) := by
    have h := Real.rpow_le_rpow (show 0 ≤ (12 * C) ^ 4 by positivity) hlarge
      (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (show 0 ≤ 12 * C by positivity)] at h
    norm_num at h
    exact h
  have hsqrt : Real.sqrt p ≤ s ^ (3 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    calc
      _ ≤ (s ^ (3 / 2 : ℝ)) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) hpu
        (by norm_num)
      _ = _ := by rw [← Real.rpow_mul hs₀.le]; norm_num
  have hpow : 1 ≤ s ^ (3 / 4 : ℝ) := Real.one_le_rpow hs₁ (by norm_num)
  have hExp : Real.exp (-c * s ^ 8 / p) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (by positivity)) hp₀.le)
  have hsplit : s ^ (1 / 4 : ℝ) * s ^ (3 / 4 : ℝ) = s := by
    rw [← Real.rpow_add hs₀]
    norm_num
  calc
    _ ≤ C * s ^ (3 / 4 : ℝ) + C * s ^ (3 / 4 : ℝ) := by
      gcongr
      exact hExp.trans hpow
    _ = (12 * C) * s ^ (3 / 4 : ℝ) / 6 := by ring
    _ ≤ s ^ (1 / 4 : ℝ) * s ^ (3 / 4 : ℝ) / 6 := by gcongr
    _ = _ := by rw [hsplit]


private theorem chordMarkov {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p T : ℝ} (hp : 0 < p) (hT : 0 < T) {Y : Ω → ℝ} (hY : Measurable Y)
    (hm : locMoment μ p (fun _ => 1) Y ≤ ENNReal.ofReal (T / 2)) :
    μ {q | T < |Y q|} ≤ ENNReal.ofReal (Real.exp (-Real.log 2 * p)) := by
  let f := fun q => ENNReal.ofReal |Y q| ^ p
  let t := ENNReal.ofReal T ^ p
  have ht' : t = ENNReal.ofReal (T ^ p) :=
    ENNReal.ofReal_rpow_of_nonneg hT.le hp.le
  have ht₀ : t ≠ 0 := by
    rw [ht']
    exact (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hT _)).ne'
  have htTop : t ≠ ∞ := by rw [ht']; exact ENNReal.ofReal_ne_top
  have hf : Measurable f := ((continuous_abs.measurable.comp hY).ennreal_ofReal).pow_const _
  have hm' : (∫⁻ q, f q ∂μ) ≤ ENNReal.ofReal (T / 2) ^ p := by
    have hh := ENNReal.rpow_le_rpow hm hp.le
    simpa only [locMoment, ENNReal.ofReal_one, one_mul, ENNReal.rpow_inv_rpow hp.ne'] using hh
  calc
    μ {q | T < |Y q|} ≤ μ {q | t ≤ f q} := measure_mono fun q hq =>
      ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (le_of_lt hq)) hp.le
    _ ≤ (∫⁻ q, f q ∂μ) / t := meas_ge_le_lintegral_div hf.aemeasurable ht₀ htTop
    _ ≤ ENNReal.ofReal (T / 2) ^ p / t := by gcongr
    _ = ENNReal.ofReal (Real.exp (-Real.log 2 * p)) := by
      dsimp [t]
      rw [← ENNReal.div_rpow_of_nonneg _ _ hp.le, ← ENNReal.ofReal_div_of_pos hT,
        ENNReal.ofReal_rpow_of_nonneg (by positivity) hp.le]
      congr 1
      rw [show T / 2 / T = (2 : ℝ)⁻¹ by field_simp,
        Real.rpow_def_of_pos (by norm_num), Real.log_inv]


private theorem chordTail {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {b c C : ℝ} {Y : Ω → ℝ}
    (hc : 0 < c) (hC : 1 ≤ C) (hb : Real.exp (max 4 ((12 * C) ^ 4)) ≤ b)
    (hY : Measurable Y)
    (hm : ∀ p : ℕ, Even p → 2 ≤ p → (p : ℝ) ≤ Real.log b ^ (3 / 2 : ℝ) →
      locMoment μ p (fun _ => 1) Y ≤
        ENNReal.ofReal (C * Real.sqrt p + C * Real.exp (-c * Real.log b ^ 8 / p))) :
    μ {q | Real.log b / 3 < |Y q|} ≤
      ENNReal.ofReal (Real.exp (-(Real.log 2 / 2) * Real.log b ^ (3 / 2 : ℝ))) := by
  have hb₀ := (Real.exp_pos _).trans_le hb
  have hs := (Real.le_log_iff_exp_le hb₀).mpr hb
  obtain ⟨p, he, hp, hpl, hpu⟩ := evenOrderInWindow (Real.log b) ((le_max_left _ _).trans hs)
  have hpm := chordTailMomentAbsorb ((le_max_left _ _).trans hs)
    ((le_max_right _ _).trans hs) hc hC hp hpu
  have hT : 0 < Real.log b / 3 := by linarith [le_max_left (4 : ℝ) ((12 * C) ^ 4)]
  have hp₀ : 0 < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  refine (chordMarkov hp₀ hT hY ((hm p he hp hpu).trans
    (ENNReal.ofReal_le_ofReal (hpm.trans_eq (by ring))))).trans ?_
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  nlinarith only [mul_le_mul_of_nonneg_left hpl (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))]


private theorem addNatPowLe (x y : ℝ≥0∞) (p : ℕ) :
    (x + y) ^ p ≤ (2 * x) ^ p + (2 * y) ^ p := by
  rcases le_total x y with h | h
  · exact (pow_le_pow_left' (by simpa only [two_mul] using add_le_add_left h y) p).trans
      (le_add_of_nonneg_left (by positivity))
  · exact (pow_le_pow_left' (by simpa only [two_mul] using add_le_add_right h x) p).trans
      (le_add_of_nonneg_right (by positivity))

private theorem chordMomentRaise {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {W Y : Ω → ℝ} {p : ℕ} {A E : ℝ} (hp : 0 < p)
    (hA : 0 ≤ A) (hE : 0 ≤ E)
    (hm : locMoment μ p W Y ≤ ENNReal.ofReal A * locMoment μ p W (fun _ => 1) +
      ENNReal.ofReal E * eLpNorm W 2 μ ^ (p : ℝ)⁻¹) :
    (∫⁻ q, ENNReal.ofReal (W q) * ENNReal.ofReal |Y q| ^ (p : ℝ) ∂μ) ≤
      ENNReal.ofReal ((2 * A) ^ p) * (∫⁻ q, ENNReal.ofReal (W q) ∂μ) +
      ENNReal.ofReal ((2 * E) ^ p) * eLpNorm W 2 μ := by
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have h := (pow_le_pow_left' hm p).trans (addNatPowLe _ _ p)
  simp only [locMoment, ENNReal.ofReal_one, abs_one, ENNReal.one_rpow, mul_one] at h
  rw [← ENNReal.rpow_natCast, ENNReal.rpow_inv_rpow hp'] at h
  refine h.trans_eq ?_
  simp only [← mul_assoc]
  simp only [mul_pow, ← ENNReal.rpow_natCast (_ ^ (p : ℝ)⁻¹), ENNReal.rpow_inv_rpow hp']
  simp only [ENNReal.ofReal_mul (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _),
    ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_pow hA,
    ENNReal.ofReal_pow hE, ENNReal.ofReal_ofNat]


private theorem fixedOrderCompare {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W Y : Ω → ℝ} (hW : AEMeasurable W μ) {a : ℝ} {p : ℕ} (ha : 0 ≤ a) (hap : a ≤ p) :
    (∫⁻ q, ENNReal.ofReal (W q) * ENNReal.ofReal |Y q| ^ a ∂μ) ≤
      (∫⁻ q, ENNReal.ofReal (W q) ∂μ) +
      (∫⁻ q, ENNReal.ofReal (W q) * ENNReal.ofReal |Y q| ^ (p : ℝ) ∂μ) := by
  rw [← lintegral_add_left' hW.ennreal_ofReal]
  apply lintegral_mono
  intro q
  change ENNReal.ofReal (W q) * ENNReal.ofReal |Y q| ^ a ≤ _
  calc
    _ ≤ ENNReal.ofReal (W q) * (1 + ENNReal.ofReal |Y q| ^ (p : ℝ)) := by
      gcongr
      rcases le_total (ENNReal.ofReal |Y q|) 1 with ht | ht
      · exact (by simpa using ENNReal.rpow_le_rpow ht ha : _ ≤ (1 : ℝ≥0∞)).trans
          (le_add_of_nonneg_right (by positivity))
      · exact (ENNReal.rpow_le_rpow_of_exponent_le ht hap).trans
          (le_add_of_nonneg_left (by positivity))
    _ = _ := by rw [mul_add, mul_one]


private theorem fixedOrderBound {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {W Y : Ω → ℝ} {a c C b : ℝ} {p : ℕ}
    (hW : MemLp W 2 μ) (ha : 0 ≤ a) (hpc : a ≤ p) (hp : 0 < p) (hc : 0 < c)
    (hC : 1 ≤ C) (hs : 1 ≤ Real.log b)
    (hm : locMoment μ p W Y ≤
      ENNReal.ofReal (C * Real.sqrt p) * locMoment μ p W (fun _ => 1) +
        ENNReal.ofReal (C * Real.exp (-c * Real.log b ^ 8 / p)) *
          eLpNorm W 2 μ ^ (p : ℝ)⁻¹) :
    (∫⁻ q, ENNReal.ofReal (W q) * ENNReal.ofReal |Y q| ^ a ∂μ) ≤
      ENNReal.ofReal (1 + (2 * C * Real.sqrt p) ^ p + (2 * C) ^ p) *
          (∫⁻ q, ENNReal.ofReal (W q) ∂μ) +
      ENNReal.ofReal ((1 + (2 * C * Real.sqrt p) ^ p + (2 * C) ^ p) *
        Real.exp (-c * Real.log b ^ 5)) * eLpNorm W 2 μ := by
  let A := (2 * C * Real.sqrt p) ^ p
  let B := (2 * C) ^ p
  let m := ∫⁻ q, ENNReal.ofReal (W q) ∂μ
  have hp₀ : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hpow : Real.log b ^ 5 ≤ Real.log b ^ 8 := pow_le_pow_right₀ hs (by omega)
  have hE : (2 * (C * Real.exp (-c * Real.log b ^ 8 / p))) ^ p ≤
      B * Real.exp (-c * Real.log b ^ 5) := by
    rw [← mul_assoc, mul_pow, ← Real.exp_nat_mul]
    rw [show (p : ℝ) * (-c * Real.log b ^ 8 / p) = -c * Real.log b ^ 8 by field_simp]
    dsimp [B]
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hB
    exact mul_le_mul_of_nonpos_left hpow (neg_nonpos.mpr hc.le)
  have hm' := chordMomentRaise hp (by positivity) (by positivity) hm
  calc
    _ ≤ m + (ENNReal.ofReal A * m +
        ENNReal.ofReal (B * Real.exp (-c * Real.log b ^ 5)) * eLpNorm W 2 μ) := by
      refine (fixedOrderCompare hW.aemeasurable ha hpc).trans (add_le_add_right
        (hm'.trans ?_) m)
      apply add_le_add
      · rw [← mul_assoc]
      · exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hE) _
    _ = ENNReal.ofReal (1 + A) * m +
        ENNReal.ofReal (B * Real.exp (-c * Real.log b ^ 5)) * eLpNorm W 2 μ := by
      rw [ENNReal.ofReal_add zero_le_one hA, ENNReal.ofReal_one, add_mul, one_mul, add_assoc]
    _ ≤ _ := by
      apply add_le_add
      · exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right hB)) _
      · exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right (show B ≤ 1 + A + B by linarith)
            (Real.exp_nonneg _))) _


theorem LocChordConsequences.proof : LocChordConsequences.Stmt := by
  intro c C hc hC
  have hlog₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨Real.log 2 / 2, 1, Real.exp (max 4 ((12 * C) ^ 4)),
    by positivity, zero_lt_one, Real.one_lt_exp_iff.mpr (by positivity), ?_, ?_⟩
  · intro Ω _ μ _ b Y hb hY hm
    simpa only [one_mul] using chordTail μ hc hC hb hY hm
  · intro a ha
    let k := ⌈a⌉₊
    let p := k + k
    have hk : a ≤ (k : ℝ) := Nat.le_ceil _
    have hk₁ : 1 ≤ k := by exact_mod_cast (ha.trans hk)
    have hp : 2 ≤ p := by dsimp [p]; omega
    have hp₂ : (2 : ℝ) ≤ p := by exact_mod_cast hp
    have hap : a ≤ (p : ℝ) := by
      dsimp [p]
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) k]
    let Cₐ := (1 : ℝ) + (2 * C * Real.sqrt p) ^ p + (2 * C) ^ p
    have hCₐ : 0 < Cₐ := by dsimp [Cₐ]; positivity
    refine ⟨c, Cₐ, Real.exp p, hc, hCₐ, Real.one_lt_exp_iff.mpr (by positivity), ?_⟩
    intro Ω _ μ _ b W Y hb _ hW hm
    have hs : (p : ℝ) ≤ Real.log b :=
      (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le hb)).mpr hb
    have hs₁ : 1 ≤ Real.log b := by linarith
    have hsl : Real.log b ≤ Real.log b ^ (3 / 2 : ℝ) := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hs₁ (by norm_num : (1 : ℝ) ≤ 3 / 2)
    exact fixedOrderBound hW (by linarith) hap (by omega) hc hC hs₁
      (hm p ⟨k, rfl⟩ hp (hs.trans hsl))

end SigmaModel
