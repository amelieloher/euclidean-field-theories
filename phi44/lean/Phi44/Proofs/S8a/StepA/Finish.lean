module

public import Phi44.Defs.S8a.Coords
public import Phi44.Defs.S8a.StepObjects
public import Phi44.Defs.S8a.Growth
public import Phi44.Proofs.S7.Convex.Geometry
import Phi44.Proofs.S8a.StepA.Bounds
import Phi44.Proofs.S8a.StepA.FitControl
import Phi44.Proofs.S8a.StepA.Shape
import Phi44.Proofs.S8a.StepA.StiffnessErrors
import Phi44.Proofs.S8a.StepA.TrialMoves

/-!
# Stiffness expansion and moves after fitting

Step 3 of Theorem 8.10, paper lines 2059–2074. Project the four-term
Hessian expansion, compare fitted and reference slopes, and move the
reference averages at fixed mass.
-/

namespace Phi44.Proofs

variable {b m N : ℕ} [NeZero b] [NeZero N]
variable {ν r t T ϱ' gm K' A a CH CB CE CAe CJ' CP CR cR CG E₀ : ℝ} {H' : TorusField N → ℝ}

/-- The conclusions of Step 3 from the averaged Hessian expansion and
the fitting estimates. -/
public theorem stepA_finish (hr : 0 < ϱ') (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2)
    (hg : 0 < gm) (ha : 0 ≤ a) (hag : a ≤ A * gm) (hA : 0 ≤ A) (hK' : 0 ≤ K')
    (hKg : K' * gm^2 ≤ gm) (hCH : 0 < CH) (hCB : 0 ≤ CB) (hCE : 0 < CE)
    (hCAe : 0 < CAe) (hCJ' : 0 < CJ') (hCP : 0 < CP) (hcR : 0 < cR) (hCR : 0 < CR)
    (htEq : T = (b : ℝ)^2 * t) (hT8 : T ∈ Set.Ioc (0 : ℝ) (1 / 8))
    (hsize : 1 ≤ T * (N : ℝ)^2) (hτ : tau b (m + 1) ∈ Set.Icc (0 : ℝ) 2)
    (hTR : CR * (1 + 24 / cR^4) * T^2 ≤ 1 / 2)
    (hBtot : |matrixTotal (coordB b (m + 1) N T H' ν)| ≤ CB * gm)
    (hHc : ContDiff ℝ 8 H')
    (hH₃₄ : ∀ k ∈ ({3, 4} : Finset ℕ), DerivBound (2 * ϱ') k H' (CH * gm))
    (hH₅₈ : ∀ k, 5 ≤ k → k ≤ 8 → DerivBound (2 * ϱ') k H' (CH * K' * gm^2))
    (hRefTot : ∀ u ∈ Set.Icc (1 / 2 : ℝ) 2,
      matrixTotal (refCov b (m + 1) N u T)⁻¹ = T * (1 + T * tau b (m + 1))⁻¹)
    (hReferenceSlope : ∀ u ∈ Set.Icc (1 / 2 : ℝ) 2,
      |secondMoment (refInvDerivNu b (m + 1) N u T) + 2 * ((1 + T * tau b (m + 1))⁻¹)^2| ≤
        CR * (T^2 + Real.exp (-cR * N)))
    (hTotT : matrixTotal (refInvDerivT b (m + 1) N ν T) = ((1 + T * tau b (m + 1))⁻¹)^2)
    (hTS : |secondMoment (refInvDerivT b (m + 1) N ν T)| ≤ CR)
    (hDiag : ∀ u ∈ Set.Icc (1 / 2 : ℝ) 2, ∀ x, refCov b (m + 1) N u T x x ≤ CG)
    (hRefMove : ∀ u ∈ Set.Icc (1 / 2 : ℝ) 2, ∀ x y,
      DifferentiableAt ℝ (fun v => refCov b (m + 1) N v T x y) u ∧
        |deriv (fun v => refCov b (m + 1) N v T x y) u| ≤ CR ∧
        DifferentiableAt ℝ (fun v => (refCov b (m + 1) N v T)⁻¹ x y) u)
    (hEfit : ∀ u ∈ Set.Icc (1 / 2 : ℝ) 2,
      (∀ x y, ∃ d, HasDerivAt (fun v => refAvgHessian b (m + 1) N v T H' x y) d u ∧
        |d| ≤ CE * (CH * gm) * env (2 * ϱ') 1 ![x, y]) ∧
      ∃ du, HasDerivAt (coordPsi b (m + 1) N T H') du u ∧
        |du + secondMoment (refInvDerivNu b (m + 1) N u T)| ≤
          CE * (CH * gm + |matrixTotal (coordB b (m + 1) N T H' u)|))
    (D : ℝ → ℝ) (hDer : ∀ u ∈ Set.Icc (1 / 2 : ℝ) 2,
      HasDerivWithinAt (coordPsi b (m + 1) N T H') (D u) (Set.Icc (1 / 2) 2) u ∧ 1 / 2 ≤ D u)
    {θ : ℝ} (Ea J : Matrix (TorusSite N) (TorusSite N) ℝ)
    (hJ₀ : matrixTotal J = 0) (hJ₂ : |secondMoment J| ≤ CJ' * t^2 * (K' * gm^2)) :
    let S := stepS b m N ν t
    let Rw := (convexExpMass ϱ')^2
    let Av := 2 * Real.exp (CG / 2) * convexExpMass (2 * ϱ')
    let Bp := (2 / ϱ'^2 + 4 * CR) * Rw
    let BR := CR * (1 + 24 / cR^4)
    let BM := CR / 2 * (2 * Real.exp (CG / 2)) * (convexExpMass (2 * ϱ'))^3
    let C₁ := CH * (1 + CE + BM)
    let CS := 96 * CP * Bp
    let CA := CAe + 2 * (CS + Bp * Av * CAe * (1 + A)) + 1
    let CL := CE * (CH + CB + 2 * Rw * CE * CH)
    let C₂ := 2 * (Bp * Av * CAe * (K' + 1) + CJ' * K') +
      4 * CS * (CL + 2 * BR * (b : ℝ)^4) + 1
    E₀ = CAe * (K' * gm^3 + a * gm) →
    (∀ x y, |Ea x y| ≤ (Av * E₀) * env (2 * ϱ') 1 ![x, y]) →
    (∀ x y, |S x y| ≤ CP * env (2 * ϱ') 1 ![x, y]) →
    (coordB b (m + 1) N T H' ν = ((b : ℝ)^2 * ν * r) • refInvDerivT b (m + 1) N ν T + J +
      (-6 * ν^4 * gm^2) • S + Ea) →
    0 < -secondMoment (refInvDerivNu b (m + 1) N ν T) ∧
    ∀ ν' r' g' : ℝ, IsCoords b (m + 1) N θ T H' ν' r' g' →
      |ν' - ν| ≤ CA * (gm^2 + K' * gm^3) + 2 * CJ' * K' * t^2 * gm^2 ∧
      |ν' - (ν + betaPrimeCoef b m N ν t * gm^2)| ≤ C₂ * (gm^3 + t^2 * gm^2 + a * gm) ∧
      (∀ x y, |refAvgHessian b (m + 1) N ν' T H' x y - refAvgHessian b (m + 1) N ν T H' x y| ≤
        C₁ * gm * |ν' - ν| * env (2 * ϱ') 1 ![x, y]) ∧
      (∀ xs : Fin 4 → TorusSite N, |refAvgDeriv b (m + 1) N ν' T 4 H' xs - refAvgDeriv b (m + 1) N ν T 4 H' xs| ≤
        C₁ * K' * gm^2 * |ν' - ν| * env (2 * ϱ') 1 xs) ∧
      ∀ xs : Fin 6 → TorusSite N, |refAvgDeriv b (m + 1) N ν' T 6 H' xs - refAvgDeriv b (m + 1) N ν T 6 H' xs| ≤
        C₁ * K' * gm^2 * |ν' - ν| * env (2 * ϱ') 1 xs := by
  intro S Rw Av Bp BR BM C₁ CS CA CL C₂ hEeq hEavg hSker hB'
  have hRw : 0 ≤ Rw := sq_nonneg _
  have hAv : 0 ≤ Av := by dsimp only [Av]; exact mul_nonneg (by positivity) (convexExpMass_pos (by positivity)).le
  have hBp : 0 ≤ Bp := by dsimp only [Bp]; positivity
  have hBR : 0 < BR := by dsimp only [BR]; positivity
  have hBM : 0 ≤ BM := by
    dsimp only [BM]
    exact mul_nonneg (by positivity) (pow_nonneg (convexExpMass_pos (by positivity)).le _)
  have hCS : 0 ≤ CS := by dsimp only [CS]; positivity
  have hCL : 0 ≤ CL := by dsimp only [CL]; positivity
  have hν₀ : 0 < ν := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hν.1
  have hE₀ : 0 ≤ E₀ := by rw [hEeq]; positivity
  have hTP : (1 / 4 : ℝ) ≤ matrixTotal (refInvDerivT b (m + 1) N ν T) := by
    rw [hTotT]
    exact stepA_mass_total_lower hτ hT8
  have hPSh : |shapeDefect b (m + 1) N ν T S| ≤ Bp * CP :=
    stepA_shape_bound hr hCP.le hCR.le hTP hTS S hSker
  have hPEa : |shapeDefect b (m + 1) N ν T Ea| ≤ Bp * (Av * E₀) :=
    stepA_shape_bound hr (by positivity) hCR.le hTP hTS Ea hEavg
  have hΨ₀ := stepA_shapeEquation (ν := ν) J S Ea
    (show matrixTotal (refInvDerivT b (m + 1) N ν T) ≠ 0 by linarith only [hTP]) hJ₀ hB'
  let d := -secondMoment (refInvDerivNu b (m + 1) N ν T)
  let p := 6 * ν^4 * gm^2 * shapeDefect b (m + 1) N ν T S
  have hp : |p| ≤ CS * gm^2 := by
    have hpow := pow_le_pow_left₀ hν₀.le hν.2 4
    norm_num at hpow
    have hprod : 6 * ν^4 * gm^2 ≤ 96 * gm^2 :=
      mul_le_mul_of_nonneg_right (by linarith only [hpow]) (sq_nonneg _)
    change |6 * ν^4 * gm^2 * shapeDefect b (m + 1) N ν T S| ≤ _
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 6 * ν^4 * gm^2)]
    exact (mul_le_mul hprod hPSh (abs_nonneg _) (by positivity)).trans_eq (by dsimp only [CS]; ring)
  have hΨeq : coordPsi b (m + 1) N T H' ν =
      -p + shapeDefect b (m + 1) N ν T Ea + secondMoment J := by
    rw [hΨ₀]
    dsimp only [p]
    ring
  have ⟨hD₀, hDnear⟩ := stepA_fit_control hr hν hcR hCR hCE.le hCH.le hg.le htEq hT8 hsize
    hτ hTR hBtot hRefTot hReferenceSlope hEfit D hDer
  refine ⟨by linarith only [hD₀], ?_⟩
  intro ν' r' g' hc'
  have hν' := hc'.2.1
  have hroot := hc'.2.2.2.2.1
  have ⟨hfirst, hsecond⟩ := stepA_stiffness_errors htEq hg.le ha hag hA
    hK' hCAe.le hCJ'.le hBp hAv hCS hCL hBR.le H' D Ea J hν hν' hD₀ hroot hDnear hΨeq hp (by simpa only [hEeq] using hPEa) hJ₂
  have hC : CE * CH ≤ C₁ := by
    dsimp only [C₁]
    nlinarith only [mul_nonneg hCH.le hBM, hCH]
  have hM : BM * CH ≤ C₁ := by
    dsimp only [C₁]
    nlinarith only [mul_nonneg hCH.le hCE.le, hCH]
  have henv {k : ℕ} (xs : Fin k → TorusSite N) : 0 ≤ env (2 * ϱ') 1 xs := by
    unfold env
    exact Finset.sum_nonneg fun _ _ => by simp only [Pi.one_apply, one_mul]; positivity
  have hMove (k : ℕ) (hk : k ∈ ({4, 6} : Finset ℕ)) (xs : Fin k → TorusSite N) :
      |refAvgDeriv b (m + 1) N ν' T k H' xs - refAvgDeriv b (m + 1) N ν T k H' xs| ≤
        C₁ * K' * gm^2 * |ν' - ν| * env (2 * ϱ') 1 xs := by
    have hh := stepA_higher_move (by positivity : 0 < 2 * ϱ') hT8.1 hCR.le hCH.le hK' hg.le hKg
      hDiag hRefMove hHc (hH₃₄ 4 (by simp)) hH₅₈ hν hν' k hk xs
    exact hh.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hM hK') (sq_nonneg gm))
      (abs_nonneg _)) (henv xs))
  refine ⟨hfirst, hsecond, ?_, hMove 4 (by simp), hMove 6 (by simp)⟩
  intro x y
  have hh := stepA_hessian_move hν hν' (fun u hu => (hEfit u hu).1) x y
  exact hh.trans ((le_of_eq (by ring : CE * (CH * gm) * |ν' - ν| * env (2 * ϱ') 1 ![x, y] =
    (CE * CH * gm) * |ν' - ν| * env (2 * ϱ') 1 ![x, y])).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC hg.le) (abs_nonneg _)) (henv _)))

end Phi44.Proofs
