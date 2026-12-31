module

public import YMFlow.M456.Proofs.LinearSolution.PtBound
public import YMFlow.M456.Proofs.LinearSolution.Point
public import YMFlow.Lib.Torus.PA1
public import YMFlow.Lib.Misc.Misc01
public import YMFlow.Lib.Misc.Misc11
public import YMFlow.M456.Proofs.LinearSolution.Integral
public import YMFlow.M456.Statements.Common
public import YMFlow.Lib.SUChart.SUChart01
public import YMFlow.Lib.Misc.Misc09
public import YMFlow.M456.Proofs.LinearSolution.Four
public import YMFlow.M456.Proofs.LinearSolution.Spec
public import YMFlow.Lib.Misc.PF1
public import YMFlow.Lib.Torus.PF1

/-!
# The two integrated bounds for one kernel (x.linearsolution, step 6 of the notes)

For a kernel `K` with the clauses of l.km at every `k ≠ 0` of `[-π,π]⁴` (`KData`), `F = curl* 1_q`,
`G = ψ(K)F`, `G̃` its restriction to `Y_r`, `T = G - G̃` with `Σ|T| ≤ τ`, and `|χ(μ)| ≤ C_P(1 + Jμ)⁻³` on
`[0, ‖K‖]`:
`⟨F, C F⟩ - 2⟨F, G̃⟩ + ⟨G̃, K G̃⟩ ≤ (2π)⁻⁴ · 512(16C_K + 1)C_P² · 8I₀/(Jcb)² + 32C_Kτ²`, and
`|⟨F', G̃ - C F⟩| ≤ (2π)⁻⁴ · 256(16C_K + 1)C_P · 8I₀/(Jcb)² + 8τ`, `b = 4/π²`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Matrix Polynomial YMFlow.Lib.Torus YMFlow.Lib.Misc

namespace YMFlow.M456.Proofs.LinearSolution

theorem rho_le_one {a : ℝ} (ha : 0 ≤ a) (k : Dir → ℝ) : Lib.Misc.rho a k ≤ 1 := by
  have := hsq_nonneg k
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (by nlinarith))

theorem chi_at {χ : ℝ[X]} {L CP J c : ℝ} (hJ : 0 ≤ J) (hc : 0 < c)
    (hχ : ∀ μ : ℝ, 0 ≤ μ → μ ≤ L → |χ.eval μ| ≤ CP * ((1 + J * μ) ^ 3)⁻¹) (hCP : 0 ≤ CP)
    (k : Dir → ℝ) : ∀ μ : ℝ, c * hsq k ≤ μ → μ ≤ L → |χ.eval μ| ≤ CP * Lib.Misc.rho (J * c) k := by
  intro μ h1 h2
  have h0 : 0 ≤ c * hsq k := mul_nonneg hc.le (hsq_nonneg k)
  refine (hχ μ (h0.trans h1) h2).trans (mul_le_mul_of_nonneg_left ?_ hCP)
  unfold Lib.Misc.rho
  have hp : 0 < 1 + J * c * hsq k := by
    have := mul_nonneg (mul_nonneg hJ hc.le) (hsq_nonneg k); linarith
  refine inv_anti₀ (pow_pos hp 3) (pow_le_pow_left₀ hp.le ?_ 3)
  have := mul_le_mul_of_nonneg_left h1 hJ
  linarith [mul_assoc J c (hsq k)]

/-- `ψ(K) curl* 1_q`. -/
def Gq (K : Kern) (ψ : ℝ[X]) (q : Plaq ℤ) : Field ℤ ℝ := polyApply ψ (K.act (M := ℝ)) (curlTest q)

/-- The part of `ψ(K) curl* 1_q` outside `Y_r`. -/
def Tq (K : Kern) (ψ : ℝ[X]) (q : Plaq ℤ) (r : ℕ) : Field ℤ ℝ := Gq K ψ q - restrictBox r (Gq K ψ q)

theorem summable_curlTest_mul (q : Plaq ℤ) (g : Link ℤ → ℝ) : Summable fun e => curlTest q e * g e :=
  summable_of_ne_finset_zero (s := Finset.univ.image q.links) fun e he => by
    rw [curlTest_support q e he, zero_mul]

theorem l2inner_cov (Y : (Dir → ℝ) → Matrix Dir Dir ℂ) (q q' : Plaq ℤ) :
    l2inner (curlTest q') ((covKernel Y).act (curlTest q)) = curlCov (covKernel Y) q' q := by
  unfold l2inner curlCov
  rw [tsum_curlTest_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  have e : (covKernel Y).act (curlTest q) (q'.links s) =
      ∑ s', plaqSign s' * covKernel Y (q'.links s) (q.links s') := by
    unfold Kern.act
    simp only [smul_eq_mul]
    simp_rw [mul_comm (covKernel Y _ _)]
    exact tsum_curlTest_mul q _
  rw [e, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s' _ => ?_
  ring

theorem re_integral {f : (Dir → ℝ) → ℂ} (hf : IntegrableOn f kbox) :
    (∫ k in kbox, f k).re = ∫ k in kbox, (f k).re := by
  have := integral_re hf
  simpa using this.symm

variable {K : Kern} {c CK S : ℝ}

theorem KData.L1_G (KD : Lib.Torus.KData K c CK S) (ψ : ℝ[X]) (q : Plaq ℤ) : Lib.Torus.L1 (Gq K ψ q) :=
  (YMFlow.M456.Proofs.LinearSolution.KGood.polyApply_L1 KD.good) (Lib.Torus.L1_curlTest q) ψ

theorem KData.L1_Gt (KD : Lib.Torus.KData K c CK S) {ψ : ℝ[X]} {q : Plaq ℤ} {r : ℕ} (hT : Lib.Torus.L1 (Tq K ψ q r)) :
    Lib.Torus.L1 (restrictBox r (Gq K ψ q)) := by
  have e : restrictBox r (Gq K ψ q) = Gq K ψ q - Tq K ψ q r := by simp [Tq]
  rw [e]; exact ((YMFlow.M456.Proofs.LinearSolution.KData.L1_G KD) ψ q).sub hT

theorem KData.ff_Gt (KD : Lib.Torus.KData K c CK S) {ψ : ℝ[X]} {q : Plaq ℤ} {r : ℕ} (hT : Lib.Torus.L1 (Tq K ψ q r))
    (k : Dir → ℝ) : fourierField (restrictBox r (Gq K ψ q)) k =
      aeval (K.symbolK k) ψ *ᵥ fourierField (curlTest q) k - fourierField (Tq K ψ q r) k := by
  have e : restrictBox r (Gq K ψ q) = Gq K ψ q - Tq K ψ q r := by simp [Tq]
  rw [e, ff_sub ((YMFlow.M456.Proofs.LinearSolution.KData.L1_G KD) ψ q) hT, Gq, (YMFlow.M456.Proofs.LinearSolution.KGood.ff_polyApply KD.good) (Lib.Torus.L1_curlTest q)]

theorem KData.integrable_cov (KD : Lib.Torus.KData K c CK S) (q q' : Plaq ℤ) :
    IntegrableOn (fun k => star (fourierField (curlTest q') k) ⬝ᵥ
      (K.transInv k *ᵥ fourierField (curlTest q) k)) kbox := by
  simp_rw [star_fourier_dot]
  exact integrable_finsetSum _ fun s _ => integrable_finsetSum _ fun s' _ =>
    integrable_term (fun k => K.transInv k) KD.integ _ _ _ _ _

theorem KData.l2inner_C (KD : Lib.Torus.KData K c CK S) (q q' : Plaq ℤ) :
    l2inner (curlTest q') ((covKernel fun k => K.transInv k).act (curlTest q)) =
      ((2 * Real.pi) ^ 4)⁻¹ * ∫ k in kbox, (star (fourierField (curlTest q') k) ⬝ᵥ
        (K.transInv k *ᵥ fourierField (curlTest q) k)).re := by
  rw [l2inner_cov, curlCov_eq_fourierPair _ KD.integ, fourierPair, re_integral ((YMFlow.M456.Proofs.LinearSolution.KData.integrable_cov KD) q q')]

theorem integrableOn_rho_add {a : ℝ} (ha : 0 ≤ a) (B1 B2 : ℝ) :
    IntegrableOn (fun k => B1 * Lib.Misc.rho a k + B2) kbox :=
  Lib.Torus.integrableOn_of_continuous ((continuous_const.mul (Lib.Misc.continuous_rho ha)).add continuous_const)

theorem integral_rho_add {a : ℝ} (ha : 0 < a) {B1 : ℝ} (hB1 : 0 ≤ B1) (B2 : ℝ) :
    ((2 * Real.pi) ^ 4)⁻¹ * ∫ k in kbox, (B1 * Lib.Misc.rho a k + B2) ≤
      ((2 * Real.pi) ^ 4)⁻¹ * (B1 * (8 * Lib.Misc.I0 / (a * (4 / Real.pi ^ 2)) ^ 2)) + B2 := by
  have h0 : IntegrableOn (fun k => B1 * Lib.Misc.rho a k) kbox :=
    Lib.Torus.integrableOn_of_continuous (continuous_const.mul (Lib.Misc.continuous_rho ha.le))
  rw [integral_add h0 (Lib.Torus.integrableOn_of_continuous continuous_const), integral_const_mul, setIntegral_const,
    volume_real_kbox, smul_eq_mul]
  have hP : 0 < (2 * Real.pi) ^ 4 := by positivity
  have h1 := mul_le_mul_of_nonneg_left (Lib.Misc.integral_rho_le ha) hB1
  have e : ((2 * Real.pi) ^ 4)⁻¹ * ((2 * Real.pi) ^ 4 * B2) = B2 := by field_simp
  rw [mul_add, e]
  exact add_le_add_left (mul_le_mul_of_nonneg_left h1 (by positivity)) _

end YMFlow.M456.Proofs.LinearSolution
