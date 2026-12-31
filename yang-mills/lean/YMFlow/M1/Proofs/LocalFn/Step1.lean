module

public import YMFlow.M1.Statements.Local
public import YMFlow.Defs.Correlation
public import YMFlow.M1.Defs.Gauge
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import YMFlow.M1.Defs.Cstar
public import YMFlow.M1.Defs.Common
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
import YMFlow.Lib.Misc.Misc09
import YMFlow.Lib.Poly.Poly01
import YMFlow.Lib.Taylor.PJ1

/-!
# LocalFn, helper: Step 1 of the note (Taylor's formula at the level `M`, in expectation)

For `b = β_M`, `B = B_M(U)` and `s = b^{-1/2}`: on `|B| ≤ (log b)^9`,
`|b^m G(Ũ) - P(B)| ≤ C_t s (log b)^{9(2m+1)}` (`m = k/2`); off that event both terms are `O(b²)`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.LocalFn

open YMFlow MeasureTheory
open scoped ENNReal

variable {N : ℕ} {L : ℕ+}

theorem le_of_not_bad {B : Field ℤ (Lie N)} {Lb : ℝ} (hLb : 0 ≤ Lb)
    (h : ¬ ENNReal.ofReal Lb < supNormE B) (e : Link ℤ) : ‖B e‖ ≤ Lb := by
  have h1 : ‖B e‖ₑ ≤ supNormE B := le_iSup (fun e => ‖B e‖ₑ) e
  have h2 : ‖B e‖ₑ ≤ ENNReal.ofReal Lb := h1.trans (not_lt.1 h)
  rw [← ofReal_norm] at h2
  exact (ENNReal.ofReal_le_ofReal_iff hLb).1 h2

theorem measurableSet_bad {Lb : ℝ} {Bf : Field (Torus L) (SU N) → Field ℤ (Lie N)}
    (hBm : Measurable Bf) :
    MeasurableSet {U | ENNReal.ofReal Lb < supNormE (Bf U)} := by
  have : Measurable fun U => supNormE (Bf U) := by
    unfold supNormE
    exact Measurable.iSup fun e => ((measurable_pi_apply e).comp hBm).enorm
  exact measurableSet_lt measurable_const this

theorem pointwise_good {c₁ : ℝ} (hc : LogRadius N c₁) {G : Field ℤ (SU N) → ℝ} {X : Finset (Link ℤ)}
    (hD : DependsOn G (X : Set (Link ℤ))) (hinv : GaugeInv G) {R : ℕ} (hX : ∀ e ∈ X, InBox R e)
    {m : ℕ} (P : Poly N 4)
    (hhom : ∀ (ϱ : ℝ) (B : Field ℤ (Lie N)), P.eval (ϱ • B) = ϱ ^ (2 * m) * P.eval B)
    (hPX : ∀ A A' : Field ℤ (Lie N), (∀ e ∈ X, A e = A' e) → P.eval A = P.eval A')
    {δ Ct : ℝ}
    (htay : ∀ A : Field ℤ (Lie N), (∀ e, e ∉ X → A e = 0) → ∀ r : ℝ, 0 ≤ r → r ≤ δ →
      (∀ e, ‖A e‖ ≤ r) → |G (expField A) - P.eval A| ≤ Ct * r ^ (2 * m + 1))
    {X₀ : Lie N} (hX₀ : ‖X₀‖ = 1) {b : ℝ} (hb : 1 < b)
    (hL1 : Real.log b ^ 9 < Real.sqrt b) (hL2 : (Real.sqrt b)⁻¹ * Real.log b ^ 9 ≤ δ)
    (U : Field (Torus L) (SU N)) (hU : ∀ e, ‖Bfield b c₁ X₀ R U e‖ ≤ Real.log b ^ 9) :
    |b ^ m * G (periodic L U) - P.eval (Bfield b c₁ X₀ R U)| ≤
      Ct * (Real.sqrt b)⁻¹ * Real.log b ^ (9 * (2 * m + 1)) := by
  have hb0 : 0 < b := by linarith
  have hsq : 0 < Real.sqrt b := Real.sqrt_pos.2 hb0
  have hlog : 0 < Real.log b := Real.log_pos hb
  set B := Bfield b c₁ X₀ R U with hB
  set Lb := Real.log b ^ 9 with hLb
  set s := (Real.sqrt b)⁻¹ with hs
  have hs0 : 0 < s := inv_pos.2 hsq
  have hG := Lib.Taylor.G_periodic_eq hc hD hinv hX hb0 hX₀ hL1 U hU
  rw [← hs] at hG
  set A : Field ℤ (Lie N) := s • B with hA
  set A' : Field ℤ (Lie N) := fun e => if e ∈ X then A e else 0 with hA'
  have hGA : G (expField A) = G (expField A') := hD _ _ fun e he => by
    simp [hA', expField, Finset.mem_coe.1 he]
  have hr0 : 0 ≤ s * Lb := by positivity
  have hAn : ∀ e, ‖A' e‖ ≤ s * Lb := fun e => by
    by_cases he : e ∈ X
    · simp only [hA', if_pos he, hA, Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos hs0]
      exact mul_le_mul_of_nonneg_left (hU e) hs0.le
    · simp [hA', he, hr0]
  have hT := htay A' (fun e he => by simp [hA', he]) (s * Lb) hr0 hL2 hAn
  have hPA : P.eval A' = s ^ (2 * m) * P.eval B := by
    rw [← hPX A A' (fun e he => by simp [hA', he]), hA, hhom]
  rw [hG, hGA]
  have hbm : b ^ m * s ^ (2 * m) = 1 := by
    rw [hs, inv_pow, pow_mul, Real.sq_sqrt hb0.le, mul_inv_cancel₀ (by positivity)]
  have hbs : b ^ m = (Real.sqrt b) ^ (2 * m) := by
    rw [pow_mul, Real.sq_sqrt hb0.le]
  rw [hPA] at hT
  have e1 : b ^ m * G (expField A') - P.eval B =
      b ^ m * (G (expField A') - s ^ (2 * m) * P.eval B) := by
    have : b ^ m * (s ^ (2 * m) * P.eval B) = P.eval B := by rw [← mul_assoc, hbm, one_mul]
    rw [mul_sub, this]
  rw [e1, abs_mul, abs_of_pos (by positivity : 0 < b ^ m)]
  calc b ^ m * |G (expField A') - s ^ (2 * m) * P.eval B|
      ≤ b ^ m * (Ct * (s * Lb) ^ (2 * m + 1)) := by gcongr
    _ = Ct * s * Lb ^ (2 * m + 1) * (b ^ m * s ^ (2 * m)) := by ring
    _ = Ct * s * Real.log b ^ (9 * (2 * m + 1)) := by rw [hbm, mul_one, hLb, ← pow_mul]

theorem step1_bound {c₁ : ℝ} (hc : LogRadius N c₁) {G : Field ℤ (SU N) → ℝ} {X : Finset (Link ℤ)}
    (hD : DependsOn G (X : Set (Link ℤ))) (hinv : GaugeInv G) (hGc : Continuous G) {CG : ℝ}
    (hCG : ∀ U, |G U| ≤ CG) {R : ℕ} (hX : ∀ e ∈ X, InBox R e)
    {m : ℕ} (hm : m ≤ 2) (P : Poly N 4) (hP0 : P.wnorm 0 ≠ ⊤)
    (hhom : ∀ (ϱ : ℝ) (B : Field ℤ (Lie N)), P.eval (ϱ • B) = ϱ ^ (2 * m) * P.eval B)
    (hPX : ∀ A A' : Field ℤ (Lie N), (∀ e ∈ X, A e = A' e) → P.eval A = P.eval A')
    {δ Ct : ℝ} (hCt : 0 ≤ Ct)
    (htay : ∀ A : Field ℤ (Lie N), (∀ e, e ∉ X → A e = 0) → ∀ r : ℝ, 0 ≤ r → r ≤ δ →
      (∀ e, ‖A e‖ ≤ r) → |G (expField A) - P.eval A| ≤ Ct * r ^ (2 * m + 1))
    {X₀ : Lie N} (hX₀ : ‖X₀‖ = 1) {b C₀ c : ℝ} (hb : 1 < b) (hC₀ : 0 ≤ C₀)
    (hL1 : Real.log b ^ 9 < Real.sqrt b) (hL2 : (Real.sqrt b)⁻¹ * Real.log b ^ 9 ≤ δ)
    (μ : Measure (Field (Torus L) (SU N))) [IsProbabilityMeasure μ]
    (hBm : Measurable (Bfield b c₁ X₀ R : Field (Torus L) (SU N) → Field ℤ (Lie N)))
    (hBb : ∀ (U : Field (Torus L) (SU N)) (e : Link ℤ), ‖Bfield b c₁ X₀ R U e‖ ≤ C₀ * Real.sqrt b)
    (hbad : μ {U | ENNReal.ofReal (Real.log b ^ 9) < supNormE (Bfield b c₁ X₀ R U)} ≤
      ENNReal.ofReal (Real.exp (-(c * Real.log b ^ 4)))) :
    |b ^ m * ∫ U, G (periodic L U) ∂μ - ∫ U, P.eval (Bfield b c₁ X₀ R U) ∂μ| ≤
      Ct * (Real.sqrt b)⁻¹ * Real.log b ^ (9 * (2 * m + 1)) +
        (b ^ 2 * CG + (P.wnorm 0).toReal * ((1 + C₀) ^ 4 * b ^ 2)) * Real.exp (-(c * Real.log b ^ 4)) := by
  have hb0 : 0 < b := by linarith
  have hsq : 1 ≤ Real.sqrt b := by rw [Real.one_le_sqrt]; exact hb.le
  have hlog : 0 < Real.log b := Real.log_pos hb
  have hCG0 : 0 ≤ CG := (abs_nonneg _).trans (hCG 1)
  set Bf : Field (Torus L) (SU N) → Field ℤ (Lie N) := Bfield b c₁ X₀ R with hBf
  set bad : Set (Field (Torus L) (SU N)) :=
    {U | ENNReal.ofReal (Real.log b ^ 9) < supNormE (Bf U)} with hbad_def
  have hbadm : MeasurableSet bad := measurableSet_bad hBm
  set T1 : ℝ := Ct * (Real.sqrt b)⁻¹ * Real.log b ^ (9 * (2 * m + 1)) with hT1
  set wn : ℝ := (P.wnorm 0).toReal with hwn
  have hwn0 : 0 ≤ wn := ENNReal.toReal_nonneg
  set T2 : ℝ := b ^ 2 * CG + wn * ((1 + C₀) ^ 4 * b ^ 2) with hT2
  have hT1p : 0 ≤ T1 := by positivity
  have hT2p : 0 ≤ T2 := by positivity
  have hbm : b ^ m ≤ b ^ 2 := pow_le_pow_right₀ hb.le hm
  -- integrability
  have hGm : Measurable fun U : Field (Torus L) (SU N) => G (periodic L U) :=
    hGc.measurable.comp (measurable_periodic L)
  have hi1 : Integrable (fun U : Field (Torus L) (SU N) => G (periodic L U)) μ :=
    Integrable.of_bound hGm.aestronglyMeasurable CG
      (Filter.Eventually.of_forall fun U => by simpa using hCG _)
  have hPb : ∀ U, |P.eval (Bf U)| ≤ wn * ((1 + C₀) ^ 4 * b ^ 2) := by
    intro U
    refine (Lib.Poly.abs_eval_le hP0 (hBb U)).trans ?_
    have h1 : 1 + C₀ * Real.sqrt b ≤ (1 + C₀) * Real.sqrt b := by nlinarith
    have h2 : (1 + C₀ * Real.sqrt b) ^ 4 ≤ (1 + C₀) ^ 4 * b ^ 2 := by
      calc (1 + C₀ * Real.sqrt b) ^ 4 ≤ ((1 + C₀) * Real.sqrt b) ^ 4 := by gcongr
        _ = (1 + C₀) ^ 4 * (Real.sqrt b ^ 2) ^ 2 := by ring
        _ = _ := by rw [Real.sq_sqrt hb0.le]
    gcongr
  have hPm : Measurable fun U : Field (Torus L) (SU N) => P.eval (Bf U) :=
    (Lib.Misc.measurable_eval P).comp hBm
  have hi2 : Integrable (fun U : Field (Torus L) (SU N) => P.eval (Bf U)) μ :=
    Integrable.of_bound hPm.aestronglyMeasurable _
      (Filter.Eventually.of_forall fun U => by simpa using hPb U)
  set f : Field (Torus L) (SU N) → ℝ := fun U => b ^ m * G (periodic L U) - P.eval (Bf U) with hf
  have hfi : Integrable f μ := (hi1.const_mul _).sub hi2
  have hsplit : b ^ m * ∫ U, G (periodic L U) ∂μ - ∫ U, P.eval (Bf U) ∂μ = ∫ U, f U ∂μ := by
    rw [hf, integral_sub (hi1.const_mul _) hi2, integral_const_mul]
  rw [hsplit]
  -- pointwise bounds
  have hfb : ∀ U, ‖f U‖ ≤ T1 + bad.indicator (fun _ => T2) U := by
    intro U
    by_cases hU : U ∈ bad
    · rw [Set.indicator_of_mem hU, Real.norm_eq_abs]
      have h1 : |b ^ m * G (periodic L U)| ≤ b ^ 2 * CG := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < b ^ m)]
        exact mul_le_mul hbm (hCG _) (abs_nonneg _) (by positivity)
      have h3 := (abs_sub (b ^ m * G (periodic L U)) (P.eval (Bf U))).trans
        (add_le_add h1 (hPb U))
      linarith
    · rw [Set.indicator_of_notMem hU, add_zero, Real.norm_eq_abs]
      exact pointwise_good hc hD hinv hX P hhom hPX htay hX₀ hb hL1 hL2 U
        (le_of_not_bad (by positivity) hU)
  have hgi : Integrable (fun U : Field (Torus L) (SU N) => T1 + bad.indicator (fun _ => T2) U) μ :=
    (integrable_const _).add ((integrable_const T2).indicator hbadm)
  calc |∫ U, f U ∂μ| = ‖∫ U, f U ∂μ‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ U, ‖f U‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ U, (T1 + bad.indicator (fun _ => T2) U) ∂μ := integral_mono hfi.norm hgi hfb
    _ = T1 + μ.real bad * T2 := by
        rw [integral_add (integrable_const _) ((integrable_const T2).indicator hbadm),
          integral_const, integral_indicator_const _ hbadm]
        simp
    _ ≤ T1 + Real.exp (-(c * Real.log b ^ 4)) * T2 := by
        gcongr
        have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbad
        rw [ENNReal.toReal_ofReal (Real.exp_pos _).le] at h1
        exact h1
    _ = _ := by ring

end YMFlow.M1.LocalFn
