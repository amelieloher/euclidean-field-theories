module
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-! Averaged Young inequalities in L6074–L6077. -/

public section
open MeasureTheory

namespace SigmaModel.ScreenDecrease

/-- The estimate of the discarded terms is carried out before exterior integration.
The only extra pairing that must be integrated is the strip term. -/
theorem average_decay {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (m b e u t w : Ω → ℝ) (hm : Integrable m μ) (hb : Integrable b μ)
    (he : Integrable e μ) (hu : Integrable u μ) (ht : Integrable t μ) (hw : Integrable w μ)
    (M a C D : ℝ) (hM : 0 ≤ M) (ha : 0 < a) (hC : 0 ≤ C)
    (hm₀ : ∀ x, 0 ≤ m x)
    (hb₀ : |∫ x, b x ∂μ| ≤ D * √((∫ x, m x ∂μ) * (M/a)))
    (he₀ : (∫ x, e x ∂μ) ≤ D*M) (hu₀ : (∫ x, u x ∂μ) ≤ D*M)
    (ht₀ : (∫ x, t x ∂μ) ≤ D*M) (hw₀ : (∫ x, w x ∂μ) ≤ D*M/a)
    (hpoint : ∀ x, m x ≤ b x + (m x)/4 +
      C*((e x + u x + t x + M)/a + w x)) :
    (∫ x, m x ∂μ) ≤ (2*(D^2+C*(4*D+1)))*(M/a) := by
  let m₀ := ∫ x, m x ∂μ
  have hmnon : 0 ≤ m₀ := integral_nonneg hm₀
  have h₀₀ : Integrable (fun x => e x+u x) μ := he.add hu
  have h₀ : Integrable (fun x => e x+u x+t x) μ := (he.add hu).add ht
  have h₁ : Integrable (fun x => e x+u x+t x+M) μ := h₀.add (integrable_const M)
  have h₂ : Integrable (fun x => (e x+u x+t x+M)/a+w x) μ := (h₁.div_const a).add hw
  have h₃ : Integrable (fun x => C*((e x+u x+t x+M)/a+w x)) μ := h₂.const_mul C
  have h₄ : Integrable (fun x => b x + m x/4) μ := hb.add (hm.div_const 4)
  have hi : Integrable (fun x => b x + m x/4 + C*((e x+u x+t x+M)/a+w x)) μ :=
    h₄.add h₃
  have hh := integral_mono hm hi hpoint
  rw [integral_add h₄ h₃, integral_add hb (hm.div_const 4),
    integral_const_mul, integral_add (h₁.div_const a) hw, integral_div, integral_div,
    integral_add h₀ (integrable_const M), integral_add h₀₀ ht,
    integral_add he hu, integral_const] at hh
  have hvol : μ.real Set.univ = 1 := by simp
  rw [hvol, one_smul] at hh
  have hroot : 0 ≤ m₀ * (M/a) := mul_nonneg hmnon (div_nonneg hM ha.le)
  have hyoung : D * √(m₀ * (M/a)) ≤ m₀/4 + D^2*(M/a) := by
    have hs := Real.sq_sqrt hroot
    have h₁ := sq_nonneg (√m₀/2 - D*√(M/a))
    rw [Real.sqrt_mul hmnon] at hs ⊢
    nlinarith [Real.sq_sqrt hmnon, Real.sq_sqrt (div_nonneg hM ha.le)]
  have hb' : (∫ x, b x ∂μ) ≤ m₀/4 + D^2*(M/a) :=
    (le_abs_self _).trans (hb₀.trans hyoung)
  have hrest : ((∫ x, e x ∂μ) + (∫ x, u x ∂μ) + (∫ x, t x ∂μ) + M)/a +
      (∫ x, w x ∂μ) ≤ (4*D+1)*(M/a) := by
    calc
      _ ≤ (D*M + D*M + D*M + M)/a + D*M/a :=
        add_le_add (div_le_div_of_nonneg_right (by linarith) ha.le) hw₀
      _ = _ := by ring
  have hrest' := mul_le_mul_of_nonneg_left hrest hC
  change m₀ ≤ _ at hh ⊢
  nlinarith


/-- Pointwise Young inequalities for the four filtered pairings.
The first two coefficients gain one logarithm, and the last two absorb a quarter of the cost. -/
theorem pointwise_young {a C M G p d u t w q e b s l : ℝ}
    (ha : 0 < a) (hC : 0 ≤ C) (hM : 0 ≤ M) (hG : 0 ≤ G)
    (hd : 0 ≤ d) (hu : 0 ≤ u) (ht : 0 ≤ t)
    (hs : s ≤ 1/a) (hl : l ≤ 1/a) (he : d^2 ≤ e)
    (hq : q^2 ≤ G*M/a)
    (hpair : p^2 ≤ b+√C*s*u*d+√C*l*t*d+√C*w*p+q*p) :
    p^2 ≤ b+p^2/4+(1+√C+2*C+2*G)*((e+u^2+t^2+M)/a+w^2) := by
  have h₁ : √C*s*u*d ≤ √C*((u^2+e)/(2*a)) := by
    calc
      _ ≤ √C*(1/a)*u*d := by gcongr
      _ ≤ _ := by
        rw [show √C*(1/a)*u*d = √C*(u*d/a) by ring]
        apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
        rw [show (u^2+e)/(2*a) = ((u^2+e)/2)/a by ring]
        apply div_le_div_of_nonneg_right _ ha.le
        nlinarith [sq_nonneg (u-d)]
  have h₂ : √C*l*t*d ≤ √C*((t^2+e)/(2*a)) := by
    calc
      _ ≤ √C*(1/a)*t*d := by gcongr
      _ ≤ _ := by
        rw [show √C*(1/a)*t*d = √C*(t*d/a) by ring]
        apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
        rw [show (t^2+e)/(2*a) = ((t^2+e)/2)/a by ring]
        apply div_le_div_of_nonneg_right _ ha.le
        nlinarith [sq_nonneg (t-d)]
  have h₃ : √C*w*p ≤ p^2/8+2*C*w^2 := by
    have h := sq_nonneg (p-4*√C*w)
    have hs : (√C)^2*w^2 = C*w^2 := by rw [Real.sq_sqrt hC]
    nlinarith
  have h₄ : q*p ≤ p^2/8+2*G*M/a := by
    have h := mul_le_mul_of_nonneg_left hq (by norm_num : (0:ℝ) ≤ 2)
    rw [show 2*G*M/a = 2*(G*M/a) by ring]
    nlinarith [sq_nonneg (p-4*q)]
  have he' : 0 ≤ e := (sq_nonneg d).trans he
  have h₅ : √C*((u^2+e)/(2*a)) + √C*((t^2+e)/(2*a)) + 2*C*w^2 + 2*G*M/a ≤
      (1+√C+2*C+2*G)*((e+u^2+t^2+M)/a+w^2) := by
    have hD : 0 ≤ (e+u^2+t^2+M)/a+w^2 := by positivity
    have hA : (u^2+e)/(2*a)+(t^2+e)/(2*a) ≤ (e+u^2+t^2+M)/a+w^2 := by
      rw [show (u^2+e)/(2*a)+(t^2+e)/(2*a) = ((u^2+t^2)/2+e)/a by ring]
      exact (div_le_div_of_nonneg_right (by nlinarith [sq_nonneg u, sq_nonneg t]) ha.le).trans
        (le_add_of_nonneg_right (sq_nonneg w))
    have hW : w^2 ≤ (e+u^2+t^2+M)/a+w^2 := le_add_of_nonneg_left (by positivity)
    have hM' : M/a ≤ (e+u^2+t^2+M)/a+w^2 :=
      (div_le_div_of_nonneg_right (by linarith [sq_nonneg u, sq_nonneg t]) ha.le).trans
        (le_add_of_nonneg_right (sq_nonneg w))
    have hAA := mul_le_mul_of_nonneg_left hA (Real.sqrt_nonneg C)
    have hWW := mul_le_mul_of_nonneg_left hW (show 0 ≤ 2*C by positivity)
    have hMM := mul_le_mul_of_nonneg_left hM' (show 0 ≤ 2*G by positivity)
    ring_nf at hAA hWW hMM hD ⊢
    linarith
  linarith

end SigmaModel.ScreenDecrease
