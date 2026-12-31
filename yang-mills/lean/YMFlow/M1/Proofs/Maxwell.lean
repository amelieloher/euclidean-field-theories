module

public import YMFlow.M1.Proofs.Maxwell.Step1
public import YMFlow.M1.Statements.Covariance
public import YMFlow.M1.Statements.Facts
public import YMFlow.M1.Statements.Gauss
import YMFlow.Lib.Misc.XU4
import YMFlow.Lib.Torus.Torus02

/-!
# Statement 4.18 (Maxwell, note:976-1038)

`⟨curl*1_p, C_m curl*1_{p+Re₄}⟩ = 1/(π²R⁴) + O(R⁻⁵)` uniformly in `m`. The proof differs from the
note: instead of the periodisation and the dyadic decomposition, `I_m = χ Q e^{-q} + T + Φ` is
integrated by parts five times in `k₄` on each line `x ↦ (y, x)` (helper files `Maxwell/*.lean`):
the Gaussian model gives `16π²/R⁴ + O(R⁻⁶)` (Fact 2.3(c), `ModelIntegralStmt`), the tail
`(1-χ) Q e^{-q}`, the part `T = χ(S - Q e^{-q})` (Step 3; `|∂⁵T| ≤ C‖k‖⁻³`, integrable) and the
smooth part `Φ` (Statement 4.11(a),(e),(o)) give `O(R⁻⁵)`; the derivative bounds come from Cauchy's
estimate in one complex variable (Mathlib) and Leibniz's rule. Step 1 (the Fourier form of the
covariance) uses `C_m = Π Ĝ_m Π` (Statement 4.10) and the integrability of `Ĝ_m` (Statement 4.11(o)).
The facts of 2.2 and Statement 4.8 (Legendre) are not used.
-/

public section

noncomputable section

open Set Metric Filter Topology MeasureTheory

namespace YMFlow.M1.Maxwell

open YMFlow

private lemma final_bound {Z : ℂ} {R C0 : ℝ} (hR : 1 ≤ R)
    (h : ‖Z - ((16 * Real.pi ^ 2 / R ^ 4 : ℝ) : ℂ)‖ ≤ C0 / R ^ 5) :
    |((2 * Real.pi) ^ 4)⁻¹ * Z.re - 1 / (Real.pi ^ 2 * R ^ 4)| ≤
      (((2 * Real.pi) ^ 4)⁻¹ * |C0| + 1) / R ^ 5 := by
  have hR0 : 0 < R := by linarith
  have hpi := Real.pi_pos
  have heq : ((2 * Real.pi) ^ 4)⁻¹ * Z.re - 1 / (Real.pi ^ 2 * R ^ 4) =
      ((2 * Real.pi) ^ 4)⁻¹ * (Z - ((16 * Real.pi ^ 2 / R ^ 4 : ℝ) : ℂ)).re := by
    rw [Complex.sub_re, Complex.ofReal_re]
    field_simp
    ring
  rw [heq, abs_mul, abs_of_pos (by positivity)]
  have hre := (Complex.abs_re_le_norm (Z - ((16 * Real.pi ^ 2 / R ^ 4 : ℝ) : ℂ))).trans h
  calc ((2 * Real.pi) ^ 4)⁻¹ * |(Z - ((16 * Real.pi ^ 2 / R ^ 4 : ℝ) : ℂ)).re| ≤
        ((2 * Real.pi) ^ 4)⁻¹ * (|C0| / R ^ 5) := by
        gcongr
        exact hre.trans (by gcongr; exact le_abs_self _)
    _ ≤ (((2 * Real.pi) ^ 4)⁻¹ * |C0| + 1) / R ^ 5 := by
        rw [mul_div_assoc']
        gcongr
        linarith

theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε),
    (_root_.YMFlow.Facts.Holo.CauchyStmt ∧ _root_.YMFlow.Facts.Holo.LimitStmt ∧
      _root_.YMFlow.Facts.Holo.ShiftStmt) →
    (_root_.YMFlow.Facts.Gauss.MomentStmt ∧ _root_.YMFlow.Facts.Gauss.IbpStmt ∧
      _root_.YMFlow.Facts.Gauss.ModelIntegralStmt ∧ _root_.YMFlow.Facts.Gauss.LimitStmt ∧
      _root_.YMFlow.Facts.Gauss.RealizeStmt) →
    (_root_.YMFlow.Legendre.Stmt) → (_root_.YMFlow.Km.Stmt N ε K) →
    (_root_.YMFlow.Analytic.Stmt N ε K) → _root_.YMFlow.Maxwell.Stmt N ε K := by
  intro N ε K _ hGauss _ hKm hA
  obtain ⟨-, -, hModel, -, -⟩ := hGauss
  obtain ⟨-, ck, Ck, -, -, hKmm⟩ := hKm
  obtain ⟨-, hO, w₀, ρA, νA, C, hw0, -, -, -, -, -, hAD, he⟩ := hA
  obtain ⟨Bχ, -, hB⟩ := exists_chi1_bound
  set Cb := |C| with hCb
  have hCb0 : 0 ≤ Cb := abs_nonneg C
  set ρ2 := 1 / (8 * (Cb + 1)) with hρ2def
  obtain ⟨hρ2, hρ21, h8⟩ := Lib.Misc.rho_facts Cb hCb0
  obtain ⟨wa, hwa, -, hfar⟩ := he (ρ2 / 2) (by positivity) (by linarith)
  set CE := Cb * (ρ2 / 2)⁻¹ ^ 2 with hCE
  refine ⟨((2 * Real.pi) ^ 4)⁻¹ * |Ctot Cb CE Cb ρ2 w₀ wa Bχ| + 1, by positivity, ?_⟩
  intro m R hR x
  obtain ⟨-, -, hholo, hbdA, -, -, -, -, -, hb4, -⟩ := hAD m
  have H3 : Hyp3 K.b K.r m Cb ρ2 :=
    ⟨hCb0, hρ2, hρ21, h8, fun z hz => (hb4 z hz).1.trans (by gcongr; exact le_abs_self C),
      fun z hz => (hb4 z hz).2.2.2.trans (by gcongr; exact le_abs_self C)⟩
  have HP : HypP K.b K.r m w₀ Cb ρ2 wa CE :=
    { hb := by linarith [K.three_le_b]
      hw0 := hw0
      hwa := hwa
      hCA := hCb0
      hCE := by positivity
      holo := hholo
      bdA := fun z hz => (hbdA z hz).trans (le_abs_self C)
      far := fun z hz => ⟨(hfar m z hz).1,
        (hfar m z hz).2.trans (by rw [hCE]; gcongr; exact le_abs_self C)⟩
      per := (hO m).2.2.2.2 3 }
  have hCm : ∀ k, hsq k ≠ 0 →
      (Kseq K.params m).transInv k = piK k * Ghat K.b K.r m (realK k) * piK k :=
    fun k hk => ((hKmm m).2.2.2 k hk).1
  have hGint : ∀ i j, IntegrableOn (fun k => Ghat K.b K.r m (realK k) i j) kbox := (hO m).2.1
  have hCint := integrableOn_Cm _ _ hCm hGint
  intro p p' Cm
  refine ⟨Lib.Torus.curlCov_eq_fourierPair _ hCint p p', ?_⟩
  rw [Lib.Torus.curlCov_eq_fourierPair _ hCint p p']
  unfold fourierPair
  rw [integral_eq_Gk K.b K.r m _ hCm x R]
  have hmain := box_main HP H3 hModel hB (R : ℤ) (by exact_mod_cast hR)
    (integrableOn_Gk K.b K.r m hGint _)
  simp only [Int.cast_natCast] at hmain ⊢
  exact final_bound (by exact_mod_cast hR) hmain

end YMFlow.M1.Maxwell
