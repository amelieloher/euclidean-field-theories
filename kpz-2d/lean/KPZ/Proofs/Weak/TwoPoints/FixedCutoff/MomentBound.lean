module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Paper 1, Remark 6.7, step 1: the moment algebra of the error

With `s = √v` and the sup norms `a = ‖L‖`, `b = ‖Q‖`, `c = ‖E‖` of the terms of Lemma 7.1, the
height is bounded by `S_V = s a + s² b + c` and `V - s L` by `D = s² b + c`. If
`E a^k, E b^k ≤ C^k` and `E c^k ≤ (C s³)^k` for `k = 2, 3`, the error of the Taylor expansion,
`E[300 S_V³ + 12 D (S_V + s a)]`, is at most `(8100 C³ + 132 C²) s³`.
-/

@[expose] public noncomputable section

open MeasureTheory

namespace KPZ.Weak.TwoPoints.FixedCutoff

theorem cube_sum_le {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (a + b + c) ^ 3 ≤ 9 * (a ^ 3 + b ^ 3 + c ^ 3) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (a - c), mul_nonneg ha hb,
    mul_nonneg hb hc, mul_nonneg ha hc, mul_nonneg (mul_nonneg ha hb) hc,
    mul_nonneg ha (sq_nonneg (b - c)), mul_nonneg hb (sq_nonneg (a - c)),
    mul_nonneg hc (sq_nonneg (a - b)), mul_nonneg (add_nonneg ha hb) (sq_nonneg (a - b)),
    mul_nonneg (add_nonneg hb hc) (sq_nonneg (b - c)),
    mul_nonneg (add_nonneg ha hc) (sq_nonneg (a - c))]

theorem sq_sum_le (a b c : ℝ) : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (a - c)]

theorem mul_le_amgm {x y s : ℝ} (hs : 0 < s) : x * y ≤ (x ^ 2 / s + s * y ^ 2) / 2 := by
  have h0 : 0 ≤ (x - s * y) ^ 2 / s := div_nonneg (sq_nonneg _) hs.le
  have e : (x - s * y) ^ 2 / s = x ^ 2 / s + s * y ^ 2 - 2 * (x * y) := by
    field_simp
    ring
  linarith

/-- The pointwise bound of the error by the moments. -/
theorem error_le {s a b c : ℝ} (hs : 0 < s) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    300 * (s * a + s ^ 2 * b + c) ^ 3 + 12 * (s ^ 2 * b + c) * ((s * a + s ^ 2 * b + c) + s * a) ≤
      2700 * s ^ 3 * a ^ 3 + 2700 * s ^ 6 * b ^ 3 + 2700 * c ^ 3 + 72 * s ^ 3 * a ^ 2 +
        (12 * s ^ 3 + 18 * s ^ 5) * b ^ 2 + (12 / s + 18 * s) * c ^ 2 := by
  have h1 := cube_sum_le (mul_nonneg hs.le ha) (mul_nonneg (sq_nonneg s) hb) hc
  have h2 := mul_le_amgm (x := s ^ 2 * b + c) (y := 2 * (s * a) + s ^ 2 * b + c) hs
  have h3 : (s ^ 2 * b + c) ^ 2 ≤ 2 * (s ^ 4 * b ^ 2 + c ^ 2) := by
    nlinarith [sq_nonneg (s ^ 2 * b - c)]
  have h4 := sq_sum_le (2 * (s * a)) (s ^ 2 * b) c
  have h3' : (s ^ 2 * b + c) ^ 2 / s ≤ 2 * (s ^ 4 * b ^ 2 + c ^ 2) / s :=
    div_le_div_of_nonneg_right h3 hs.le
  have h4' : s * (2 * (s * a) + s ^ 2 * b + c) ^ 2 ≤
      s * (3 * ((2 * (s * a)) ^ 2 + (s ^ 2 * b) ^ 2 + c ^ 2)) :=
    mul_le_mul_of_nonneg_left h4 hs.le
  have e1 : 2 * (s ^ 4 * b ^ 2 + c ^ 2) / s = 2 * s ^ 3 * b ^ 2 + 2 / s * c ^ 2 := by
    field_simp
  have e2 : (s * a + s ^ 2 * b + c) + s * a = 2 * (s * a) + s ^ 2 * b + c := by ring
  rw [e2]
  rw [e1] at h3'
  have e3 : (s * a) ^ 3 + (s ^ 2 * b) ^ 3 + c ^ 3 = s ^ 3 * a ^ 3 + s ^ 6 * b ^ 3 + c ^ 3 := by ring
  rw [e3] at h1
  have e4 : 12 / s * c ^ 2 = 6 * (2 / s * c ^ 2) := by ring
  nlinarith [e4]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **The expected error.** -/
theorem integral_error_le [IsProbabilityMeasure P] {a b c : Ω → ℝ} (ha : ∀ ω, 0 ≤ a ω)
    (hb : ∀ ω, 0 ≤ b ω) (hc : ∀ ω, 0 ≤ c ω) (ham : AEStronglyMeasurable a P)
    (hbm : AEStronglyMeasurable b P) (hcm : AEStronglyMeasurable c P)
    (ia2 : Integrable (fun ω => a ω ^ 2) P) (ia3 : Integrable (fun ω => a ω ^ 3) P)
    (ib2 : Integrable (fun ω => b ω ^ 2) P) (ib3 : Integrable (fun ω => b ω ^ 3) P)
    (ic2 : Integrable (fun ω => c ω ^ 2) P) (ic3 : Integrable (fun ω => c ω ^ 3) P)
    {C s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (hC : 0 ≤ C)
    (ja2 : ∫ ω, a ω ^ 2 ∂P ≤ C ^ 2) (ja3 : ∫ ω, a ω ^ 3 ∂P ≤ C ^ 3)
    (jb2 : ∫ ω, b ω ^ 2 ∂P ≤ C ^ 2) (jb3 : ∫ ω, b ω ^ 3 ∂P ≤ C ^ 3)
    (jc2 : ∫ ω, c ω ^ 2 ∂P ≤ (C * s ^ 3) ^ 2) (jc3 : ∫ ω, c ω ^ 3 ∂P ≤ (C * s ^ 3) ^ 3) :
    Integrable (fun ω => 300 * (s * a ω + s ^ 2 * b ω + c ω) ^ 3 +
        12 * (s ^ 2 * b ω + c ω) * ((s * a ω + s ^ 2 * b ω + c ω) + s * a ω)) P ∧
      ∫ ω, (300 * (s * a ω + s ^ 2 * b ω + c ω) ^ 3 +
        12 * (s ^ 2 * b ω + c ω) * ((s * a ω + s ^ 2 * b ω + c ω) + s * a ω)) ∂P ≤
        (8100 * C ^ 3 + 132 * C ^ 2) * s ^ 3 := by
  let G : Ω → ℝ := fun ω => 2700 * s ^ 3 * a ω ^ 3 + 2700 * s ^ 6 * b ω ^ 3 + 2700 * c ω ^ 3 +
    72 * s ^ 3 * a ω ^ 2 + (12 * s ^ 3 + 18 * s ^ 5) * b ω ^ 2 + (12 / s + 18 * s) * c ω ^ 2
  have g1 : Integrable (fun ω => 2700 * s ^ 3 * a ω ^ 3) P := ia3.const_mul _
  have g2 : Integrable (fun ω => 2700 * s ^ 6 * b ω ^ 3) P := ib3.const_mul _
  have g3 : Integrable (fun ω => 2700 * c ω ^ 3) P := ic3.const_mul _
  have g4 : Integrable (fun ω => 72 * s ^ 3 * a ω ^ 2) P := ia2.const_mul _
  have g5 : Integrable (fun ω => (12 * s ^ 3 + 18 * s ^ 5) * b ω ^ 2) P := ib2.const_mul _
  have g6 : Integrable (fun ω => (12 / s + 18 * s) * c ω ^ 2) P := ic2.const_mul _
  have g12 : Integrable (fun ω => 2700 * s ^ 3 * a ω ^ 3 + 2700 * s ^ 6 * b ω ^ 3) P := g1.add g2
  have g123 : Integrable (fun ω => 2700 * s ^ 3 * a ω ^ 3 + 2700 * s ^ 6 * b ω ^ 3 +
      2700 * c ω ^ 3) P := g12.add g3
  have g1234 : Integrable (fun ω => 2700 * s ^ 3 * a ω ^ 3 + 2700 * s ^ 6 * b ω ^ 3 +
      2700 * c ω ^ 3 + 72 * s ^ 3 * a ω ^ 2) P := g123.add g4
  have g12345 : Integrable (fun ω => 2700 * s ^ 3 * a ω ^ 3 + 2700 * s ^ 6 * b ω ^ 3 +
      2700 * c ω ^ 3 + 72 * s ^ 3 * a ω ^ 2 + (12 * s ^ 3 + 18 * s ^ 5) * b ω ^ 2) P :=
    g1234.add g5
  have hG : Integrable G P := g12345.add g6
  have hle (ω : Ω) : 300 * (s * a ω + s ^ 2 * b ω + c ω) ^ 3 +
      12 * (s ^ 2 * b ω + c ω) * ((s * a ω + s ^ 2 * b ω + c ω) + s * a ω) ≤ G ω :=
    error_le hs (ha ω) (hb ω) (hc ω)
  have hnn (ω : Ω) : 0 ≤ 300 * (s * a ω + s ^ 2 * b ω + c ω) ^ 3 +
      12 * (s ^ 2 * b ω + c ω) * ((s * a ω + s ^ 2 * b ω + c ω) + s * a ω) := by
    have := ha ω; have := hb ω; have := hc ω; positivity
  have hmeas : AEStronglyMeasurable (fun ω => 300 * (s * a ω + s ^ 2 * b ω + c ω) ^ 3 +
      12 * (s ^ 2 * b ω + c ω) * ((s * a ω + s ^ 2 * b ω + c ω) + s * a ω)) P := by
    have hV : AEStronglyMeasurable (fun ω => s * a ω + s ^ 2 * b ω + c ω) P :=
      ((ham.const_mul s).add (hbm.const_mul _)).add hcm
    have hD : AEStronglyMeasurable (fun ω => s ^ 2 * b ω + c ω) P := (hbm.const_mul _).add hcm
    exact ((hV.pow 3).const_mul 300).add (((hD.const_mul 12)).mul (hV.add (ham.const_mul s)))
  have hint : Integrable (fun ω => 300 * (s * a ω + s ^ 2 * b ω + c ω) ^ 3 +
      12 * (s ^ 2 * b ω + c ω) * ((s * a ω + s ^ 2 * b ω + c ω) + s * a ω)) P :=
    hG.mono' hmeas (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hnn ω)]
      exact hle ω)
  refine ⟨hint, (integral_mono hint hG hle).trans ?_⟩
  have hGe : ∫ ω, G ω ∂P = 2700 * s ^ 3 * ∫ ω, a ω ^ 3 ∂P + 2700 * s ^ 6 * ∫ ω, b ω ^ 3 ∂P +
      2700 * ∫ ω, c ω ^ 3 ∂P + 72 * s ^ 3 * ∫ ω, a ω ^ 2 ∂P +
      (12 * s ^ 3 + 18 * s ^ 5) * ∫ ω, b ω ^ 2 ∂P + (12 / s + 18 * s) * ∫ ω, c ω ^ 2 ∂P := by
    simp only [G]
    rw [integral_add g12345 g6, integral_add g1234 g5, integral_add g123 g4, integral_add g12 g3,
      integral_add g1 g2, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const_mul, integral_const_mul, integral_const_mul]
  rw [hGe]
  have hs0 := hs.le
  have hs3 : s ^ 3 ≤ 1 := pow_le_one₀ hs0 hs1
  have hs2 : s ^ 2 ≤ 1 := pow_le_one₀ hs0 hs1
  have hs4 : s ^ 4 ≤ 1 := pow_le_one₀ hs0 hs1
  have hs6 : s ^ 6 ≤ 1 := pow_le_one₀ hs0 hs1
  have k1 : 2700 * s ^ 3 * ∫ ω, a ω ^ 3 ∂P ≤ 2700 * s ^ 3 * C ^ 3 :=
    mul_le_mul_of_nonneg_left ja3 (by positivity)
  have k2 : 2700 * s ^ 6 * ∫ ω, b ω ^ 3 ∂P ≤ 2700 * s ^ 6 * C ^ 3 :=
    mul_le_mul_of_nonneg_left jb3 (by positivity)
  have k3 : 2700 * ∫ ω, c ω ^ 3 ∂P ≤ 2700 * (C * s ^ 3) ^ 3 :=
    mul_le_mul_of_nonneg_left jc3 (by positivity)
  have k4 : 72 * s ^ 3 * ∫ ω, a ω ^ 2 ∂P ≤ 72 * s ^ 3 * C ^ 2 :=
    mul_le_mul_of_nonneg_left ja2 (by positivity)
  have k5 : (12 * s ^ 3 + 18 * s ^ 5) * ∫ ω, b ω ^ 2 ∂P ≤ (12 * s ^ 3 + 18 * s ^ 5) * C ^ 2 :=
    mul_le_mul_of_nonneg_left jb2 (by positivity)
  have k6 : (12 / s + 18 * s) * ∫ ω, c ω ^ 2 ∂P ≤ (12 / s + 18 * s) * (C * s ^ 3) ^ 2 :=
    mul_le_mul_of_nonneg_left jc2 (by positivity)
  have e6 : (12 / s + 18 * s) * (C * s ^ 3) ^ 2 = (12 * s ^ 2 + 18 * s ^ 4) * C ^ 2 * s ^ 3 := by
    field_simp
  rw [e6] at k6
  have hC2 : 0 ≤ C ^ 2 := sq_nonneg C
  have hC3 : 0 ≤ C ^ 3 := pow_nonneg hC 3
  have t1 : 2700 * s ^ 6 * C ^ 3 ≤ 2700 * s ^ 3 * C ^ 3 := by
    have : s ^ 6 = s ^ 3 * s ^ 3 := by ring
    rw [this]; nlinarith [mul_nonneg (pow_nonneg hs0 3) hC3]
  have t2 : 2700 * (C * s ^ 3) ^ 3 ≤ 2700 * s ^ 3 * C ^ 3 := by
    have : (C * s ^ 3) ^ 3 = s ^ 3 * C ^ 3 * s ^ 6 := by ring
    rw [this]; nlinarith [mul_nonneg (pow_nonneg hs0 3) hC3]
  have t3 : (12 * s ^ 3 + 18 * s ^ 5) * C ^ 2 ≤ 30 * s ^ 3 * C ^ 2 := by
    have : s ^ 5 = s ^ 3 * s ^ 2 := by ring
    rw [this]; nlinarith [mul_nonneg (pow_nonneg hs0 3) hC2]
  have t4 : (12 * s ^ 2 + 18 * s ^ 4) * C ^ 2 * s ^ 3 ≤ 30 * s ^ 3 * C ^ 2 := by
    nlinarith [mul_nonneg (pow_nonneg hs0 3) hC2]
  nlinarith

end KPZ.Weak.TwoPoints.FixedCutoff
