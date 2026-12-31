module

public import YMFlow.M456.Proofs.LinearSolution.Bound
public import YMFlow.Lib.Misc.PF1
public import YMFlow.Lib.Torus.PF1

/-!
# (e.linearresidual) and (e.lineartransfer) for one kernel, real fields (x.linearsolution, step 6)

`resid_le`, `transfer_le`: the bounds of `Bound` for `F = curl* 1_q`, `F' = curl* 1_q'`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Matrix Polynomial YMFlow.Lib.Torus YMFlow.Lib.Misc

namespace YMFlow.M456.Proofs.LinearSolution

variable {K : Kern} {c CK S : ℝ}

theorem integrableOn_comb {f1 f2 f3 : (Dir → ℝ) → ℝ} (h1 : IntegrableOn f1 kbox)
    (h2 : IntegrableOn f2 kbox) (h3 : IntegrableOn f3 kbox) :
    IntegrableOn (fun k => f1 k - 2 * f2 k + f3 k) kbox :=
  (h1.sub (h2.const_mul 2)).add h3

theorem integral_comb {f1 f2 f3 : (Dir → ℝ) → ℝ} (h1 : IntegrableOn f1 kbox)
    (h2 : IntegrableOn f2 kbox) (h3 : IntegrableOn f3 kbox) (P : ℝ) :
    P * (∫ k in kbox, f1 k) - 2 * (P * ∫ k in kbox, f2 k) + P * (∫ k in kbox, f3 k) =
      P * ∫ k in kbox, (f1 k - 2 * f2 k + f3 k) := by
  have h12 : IntegrableOn (fun k => f1 k - 2 * f2 k) kbox := h1.sub (h2.const_mul 2)
  rw [integral_add h12 h3, integral_sub h1 (h2.const_mul 2), integral_const_mul]
  ring

/-- The bound of the residual integrand at almost every `k`. -/
theorem KData.ae_resid (KD : Lib.Torus.KData K c CK S) {ψ χ : ℝ[X]} (hpol : X * ψ = 1 - χ) {CP J : ℝ}
    (hCP : 0 ≤ CP) (hJ : 0 < J)
    (hχ : ∀ μ : ℝ, 0 ≤ μ → μ ≤ K.opNormL2.toReal → |χ.eval μ| ≤ CP * ((1 + J * μ) ^ 3)⁻¹)
    (q : Plaq ℤ) (r : ℕ) {τ : ℝ} (hT : Lib.Torus.L1 (Tq K ψ q r)) (hτ : ∑' e, |Tq K ψ q r e| ≤ τ) :
    ∀ᵐ k ∂(volume.restrict kbox),
      (star (fourierField (curlTest q) k) ⬝ᵥ (K.transInv k *ᵥ fourierField (curlTest q) k)).re -
        2 * (star (fourierField (curlTest q) k) ⬝ᵥ fourierField (restrictBox r (Gq K ψ q)) k).re +
        (star (fourierField (restrictBox r (Gq K ψ q)) k) ⬝ᵥ
          fourierField (K.act (restrictBox r (Gq K ψ q))) k).re ≤
      512 * (16 * CK + 1) * CP ^ 2 * Lib.Misc.rho (J * c) k + 32 * CK * τ ^ 2 := by
  filter_upwards [ae_ne_zero_kbox, Lib.Torus.ae_eig_le KD.good KD.op, ae_restrict_mem measurableSet_kbox]
    with k hk0 heig hkb
  obtain ⟨Gk, H⟩ := KD.pt k hkb hk0
  rw [KD.good.ff_act ((YMFlow.M456.Proofs.LinearSolution.KData.L1_Gt KD) hT), (YMFlow.M456.Proofs.LinearSolution.KData.ff_Gt KD) hT]
  have ht : ∀ i, ‖fourierField (Tq K ψ q r) k i‖ ≤ τ := fun i =>
    (YMFlow.Lib.Haar.norm_fourierField_le _ hT k i).trans hτ
  have h := (YMFlow.M456.Proofs.LinearSolution.PtHyp.pt_resid H) (Lib.Torus.dot_ff_curlTest q k) (Lib.Torus.vsq_ff_curlTest_le q k) ht heig hpol
    (chi_at hJ.le KD.c_pos hχ hCP k)
  have hρ0 := Lib.Misc.rho_nonneg (mul_nonneg hJ.le KD.c_pos.le) k
  have hρ1 := rho_le_one (mul_nonneg hJ.le KD.c_pos.le) k
  have hsq' : (CP * Lib.Misc.rho (J * c) k) ^ 2 ≤ CP ^ 2 * Lib.Misc.rho (J * c) k := by
    rw [mul_pow]; exact mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg CP)
  have hK := KD.CK_nonneg
  have := mul_le_mul_of_nonneg_left hsq' (by positivity : (0 : ℝ) ≤ 512 * (16 * CK + 1))
  linarith

theorem resid_le (KD : Lib.Torus.KData K c CK S) {ψ χ : ℝ[X]} (hpol : X * ψ = 1 - χ) {CP J : ℝ}
    (hCP : 0 ≤ CP) (hJ : 0 < J)
    (hχ : ∀ μ : ℝ, 0 ≤ μ → μ ≤ K.opNormL2.toReal → |χ.eval μ| ≤ CP * ((1 + J * μ) ^ 3)⁻¹)
    (q : Plaq ℤ) (r : ℕ) {τ : ℝ} (hT : Lib.Torus.L1 (Tq K ψ q r)) (hτ : ∑' e, |Tq K ψ q r e| ≤ τ) :
    l2inner (curlTest q) ((covKernel fun k => K.transInv k).act (curlTest q)) -
        2 * l2inner (curlTest q) (restrictBox r (Gq K ψ q)) +
        l2inner (restrictBox r (Gq K ψ q)) (K.act (restrictBox r (Gq K ψ q))) ≤
      ((2 * Real.pi) ^ 4)⁻¹ * (512 * (16 * CK + 1) * CP ^ 2 *
        (8 * Lib.Misc.I0 / (J * c * (4 / Real.pi ^ 2)) ^ 2)) + 32 * CK * τ ^ 2 := by
  have hF := Lib.Torus.L1_curlTest q
  have hGt := (YMFlow.M456.Proofs.LinearSolution.KData.L1_Gt KD) hT
  have hKGt := KD.good.act_L1 hGt
  have i1 := (YMFlow.M456.Proofs.LinearSolution.KData.integrable_cov KD) q q
  have i2 := Lib.Torus.integrableOn_of_continuous (continuous_dot hF hGt)
  have i3 := Lib.Torus.integrableOn_of_continuous (continuous_dot hGt hKGt)
  rw [(YMFlow.M456.Proofs.LinearSolution.KData.l2inner_C KD), l2inner_fourier hF hGt, l2inner_fourier hGt hKGt, re_integral i2, re_integral i3]
  have j1 : IntegrableOn (fun k => (star (fourierField (curlTest q) k) ⬝ᵥ
      (K.transInv k *ᵥ fourierField (curlTest q) k)).re) kbox := i1.re
  have j2 : IntegrableOn (fun k => (star (fourierField (curlTest q) k) ⬝ᵥ
      fourierField (restrictBox r (Gq K ψ q)) k).re) kbox := i2.re
  have j3 : IntegrableOn (fun k => (star (fourierField (restrictBox r (Gq K ψ q)) k) ⬝ᵥ
      fourierField (K.act (restrictBox r (Gq K ψ q))) k).re) kbox := i3.re
  rw [integral_comb j1 j2 j3]
  refine le_trans (mul_le_mul_of_nonneg_left (integral_mono_ae (integrableOn_comb j1 j2 j3)
    (integrableOn_rho_add (mul_nonneg hJ.le KD.c_pos.le) _ _)
    ((YMFlow.M456.Proofs.LinearSolution.KData.ae_resid KD) hpol hCP hJ hχ q r hT hτ)) (by positivity)) ?_
  exact integral_rho_add (mul_pos hJ KD.c_pos) (by have := KD.CK_nonneg; positivity) _

/-- The bound of the transfer integrand at almost every `k`. -/
theorem KData.ae_transfer (KD : Lib.Torus.KData K c CK S) {ψ χ : ℝ[X]} (hpol : X * ψ = 1 - χ) {CP J : ℝ}
    (hCP : 0 ≤ CP) (hJ : 0 < J)
    (hχ : ∀ μ : ℝ, 0 ≤ μ → μ ≤ K.opNormL2.toReal → |χ.eval μ| ≤ CP * ((1 + J * μ) ^ 3)⁻¹)
    (q q' : Plaq ℤ) (r : ℕ) {τ : ℝ} (hT : Lib.Torus.L1 (Tq K ψ q r)) (hτ : ∑' e, |Tq K ψ q r e| ≤ τ) :
    ∀ᵐ k ∂(volume.restrict kbox),
      ‖star (fourierField (curlTest q') k) ⬝ᵥ fourierField (restrictBox r (Gq K ψ q)) k -
          star (fourierField (curlTest q') k) ⬝ᵥ (K.transInv k *ᵥ fourierField (curlTest q) k)‖ ≤
        256 * (16 * CK + 1) * CP * Lib.Misc.rho (J * c) k + 8 * τ := by
  filter_upwards [ae_ne_zero_kbox, Lib.Torus.ae_eig_le KD.good KD.op, ae_restrict_mem measurableSet_kbox]
    with k hk0 heig hkb
  obtain ⟨Gk, H⟩ := KD.pt k hkb hk0
  rw [(YMFlow.M456.Proofs.LinearSolution.KData.ff_Gt KD) hT, ← dotProduct_sub]
  have ht : ∀ i, ‖fourierField (Tq K ψ q r) k i‖ ≤ τ := fun i =>
    (YMFlow.Lib.Haar.norm_fourierField_le _ hT k i).trans hτ
  have h := (YMFlow.M456.Proofs.LinearSolution.PtHyp.pt_transfer H) (Lib.Torus.dot_ff_curlTest q k) (Lib.Torus.vsq_ff_curlTest_le q k) (Lib.Torus.dot_ff_curlTest q' k)
    (Lib.Torus.vsq_ff_curlTest_le q' k) ht heig hpol
    (mul_nonneg hCP (Lib.Misc.rho_nonneg (mul_nonneg hJ.le KD.c_pos.le) k)) (chi_at hJ.le KD.c_pos hχ hCP k)
  linarith

theorem transfer_le (KD : Lib.Torus.KData K c CK S) {ψ χ : ℝ[X]} (hpol : X * ψ = 1 - χ) {CP J : ℝ}
    (hCP : 0 ≤ CP) (hJ : 0 < J)
    (hχ : ∀ μ : ℝ, 0 ≤ μ → μ ≤ K.opNormL2.toReal → |χ.eval μ| ≤ CP * ((1 + J * μ) ^ 3)⁻¹)
    (q q' : Plaq ℤ) (r : ℕ) {τ : ℝ} (hT : Lib.Torus.L1 (Tq K ψ q r)) (hτ : ∑' e, |Tq K ψ q r e| ≤ τ) :
    |l2inner (curlTest q') (restrictBox r (Gq K ψ q) -
        (covKernel fun k => K.transInv k).act (curlTest q))| ≤
      ((2 * Real.pi) ^ 4)⁻¹ * (256 * (16 * CK + 1) * CP *
        (8 * Lib.Misc.I0 / (J * c * (4 / Real.pi ^ 2)) ^ 2)) + 8 * τ := by
  have hF := Lib.Torus.L1_curlTest q'
  have hGt := (YMFlow.M456.Proofs.LinearSolution.KData.L1_Gt KD) hT
  have e0 : l2inner (curlTest q') (restrictBox r (Gq K ψ q) -
      (covKernel fun k => K.transInv k).act (curlTest q)) =
      l2inner (curlTest q') (restrictBox r (Gq K ψ q)) -
        l2inner (curlTest q') ((covKernel fun k => K.transInv k).act (curlTest q)) := by
    unfold l2inner
    rw [← (summable_curlTest_mul q' _).tsum_sub (summable_curlTest_mul q' _)]
    exact tsum_congr fun e => by simp only [Pi.sub_apply]; ring
  have i1 := (YMFlow.M456.Proofs.LinearSolution.KData.integrable_cov KD) q q'
  have i2 := Lib.Torus.integrableOn_of_continuous (continuous_dot hF hGt)
  rw [e0, (YMFlow.M456.Proofs.LinearSolution.KData.l2inner_C KD), l2inner_fourier hF hGt, ← re_integral i1, ← mul_sub, ← Complex.sub_re,
    ← integral_sub i2 i1, abs_mul, abs_of_pos (by positivity)]
  refine le_trans (mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans
    (norm_integral_le_integral_norm _)) (by positivity)) ?_
  refine le_trans (mul_le_mul_of_nonneg_left (integral_mono_ae (i2.sub i1).norm
    (integrableOn_rho_add (mul_nonneg hJ.le KD.c_pos.le) _ _)
    ((YMFlow.M456.Proofs.LinearSolution.KData.ae_transfer KD) hpol hCP hJ hχ q q' r hT hτ)) (by positivity)) ?_
  exact integral_rho_add (mul_pos hJ KD.c_pos) (by have := KD.CK_nonneg; positivity) _

end YMFlow.M456.Proofs.LinearSolution
