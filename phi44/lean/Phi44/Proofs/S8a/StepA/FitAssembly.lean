module

public import Phi44.Defs.S8a.Coords
public import Phi44.Defs.S8a.StepObjects
public import Phi44.Defs.S8a.Growth
public import Phi44.Proofs.S7.Convex.Geometry
import Phi44.Proofs.S8a.StepA.Bounds
import Phi44.Proofs.S8a.StepA.Finish
import Phi44.Proofs.S8a.StepA.GaussianGrowth
import Phi44.Proofs.S8a.StepA.HessianGrowth
import Phi44.Proofs.S8a.StepA.Rows
import Phi44.Proofs.S8a.StepA.Shape

/-!
# Fitting the coordinates and moving the averages

Steps 2 and 3 of Theorem 8.10. The row estimate fits the output energy,
and the stiffness comparison gives the coordinate and average moves.
-/

open MeasureTheory

namespace Phi44.Proofs

variable {b m N : ℕ} [NeZero b] [NeZero N]
variable {ν r t T θ ϱ' gm K' A a CH CB CE CAe CJ' CP CR cR CG E₀ ε : ℝ} {H' : TorusField N → ℝ}

/-- Assemble the fit from the output rows, jets, and the reference
estimates already specialized to the output torus. -/
public theorem stepA_fit_assembly (hr : 0 < ϱ') (hνFit : ν ∈ Set.Icc (3 / 4 : ℝ) (5 / 4))
    (hg : 0 < gm) (ha : 0 ≤ a) (hag : a ≤ A * gm) (hA : 0 ≤ A) (hK' : 0 < K')
    (hKg : K' * gm^2 ≤ gm) (hCH : 0 < CH) (hCB : 0 ≤ CB) (hCE : 0 < CE)
    (hCAe : 0 < CAe) (hCJ' : 0 < CJ') (hCP : 0 < CP) (hcR : 0 < cR) (hCR : 0 < CR)
    (hε : 0 < ε) (hsmallFit : (1 + CB + CH) * gm ≤ ε)
    (htEq : T = (b : ℝ)^2 * t) (htθ : T ∈ Set.Ioc (0 : ℝ) θ)
    (hT1 : T ∈ Set.Ioc (0 : ℝ) 1) (hT8 : T ∈ Set.Ioc (0 : ℝ) (1 / 8))
    (hsize : 1 ≤ T * (N : ℝ)^2) (hτ : tau b (m + 1) ∈ Set.Icc (0 : ℝ) 2)
    (hTR : CR * (1 + 24 / cR^4) * T^2 ≤ 1 / 2)
    (hHc : ContDiff ℝ 8 H') (hEven : ∀ φ, H' (-φ) = H' φ) (hLattice : IsLatticeSymmetric H')
    (hH₃₄ : ∀ k ∈ ({3, 4} : Finset ℕ), DerivBound (2 * ϱ') k H' (CH * gm))
    (hH₅₈ : ∀ k, 5 ≤ k → k ≤ 8 → DerivBound (2 * ϱ') k H' (CH * K' * gm^2))
    (hBrow : ∀ x, ∑ y, Real.exp (ϱ' * torusDist x y) * |coordB b (m + 1) N T H' ν x y| ≤ CB * gm)
    (hRefT : ∀ u ∈ Set.Icc (1 / 2 : ℝ) 2,
      (refCov b (m + 1) N u T).PosDef ∧
      (∀ x y : TorusSite N, DifferentiableAt ℝ (fun ν' => refCov b (m + 1) N ν' T x y) u ∧
        DifferentiableAt ℝ (fun ν' => (refCov b (m + 1) N ν' T)⁻¹ x y) u ∧
        DifferentiableAt ℝ (fun t' => (refCov b (m + 1) N u t')⁻¹ x y) T) ∧
      DifferentiableAt ℝ (fun ν' => secondMoment (refInvDerivT b (m + 1) N ν' T)) u ∧
      matrixTotal (refCov b (m + 1) N u T)⁻¹ = T * (1 + T * tau b (m + 1))⁻¹ ∧
      matrixTotal (refInvDerivT b (m + 1) N u T) = ((1 + T * tau b (m + 1))⁻¹)^2 ∧
      matrixTotal (refInvDerivNu b (m + 1) N u T) = 0 ∧
      tensorTotal (quarticProfile b (m + 1) N u T) = ((1 + T * tau b (m + 1))⁻¹)^4 ∧
      (∀ x y : TorusSite N, |deriv (fun ν' => refCov b (m + 1) N ν' T x y) u| ≤ CR) ∧
      |secondMoment (refInvDerivNu b (m + 1) N u T) + 2 * ((1 + T * tau b (m + 1))⁻¹)^2| ≤
        CR * (T^2 + Real.exp (-cR * N)) ∧
      |secondMoment (refInvDerivT b (m + 1) N u T)| +
        |deriv (fun ν' => secondMoment (refInvDerivT b (m + 1) N ν' T)) u| ≤ CR)
    (hDiag : ∀ u ∈ Set.Icc (1 / 2 : ℝ) 2, ∀ x, refCov b (m + 1) N u T x x ≤ CG)
    (hEn : CoordsSetting b (m + 1) N 1 T H' →
      ∀ ε' : ℝ, 0 ≤ ε' → DerivBound (2 * ϱ') 4 H' ε' → ∀ u ∈ Set.Icc (1 / 2 : ℝ) 2,
      (∀ x y, ∃ d, HasDerivAt (fun v => refAvgHessian b (m + 1) N v T H' x y) d u ∧
        |d| ≤ CE * ε' * env (2 * ϱ') 1 ![x, y]) ∧
      ∃ du, HasDerivAt (coordPsi b (m + 1) N T H') du u ∧
        |du + secondMoment (refInvDerivNu b (m + 1) N u T)| ≤
          CE * (ε' + |matrixTotal (coordB b (m + 1) N T H' u)|))
    (hFit : CoordsSetting b (m + 1) N θ T H' →
      (∀ ν ∈ Set.Icc (1 / 2 : ℝ) 2, coordPsi b (m + 1) N T H' ν = 0 → ∀ xs : Fin 6 → TorusSite N,
        Integrable (fun φ => derivEntry 6 H' φ xs) (refLaw b (m + 1) N ν T)) →
      ∀ u ∈ Set.Icc (3 / 4 : ℝ) (5 / 4), (∀ x y, |coordB b (m + 1) N T H' u x y| ≤ ε * env ϱ' 1 ![x, y]) →
      DerivBound ϱ' 4 H' ε →
      (∃ Ψ' : ℝ → ℝ, ContinuousOn Ψ' (Set.Icc (1 / 2) 2) ∧ ∀ u ∈ Set.Icc (1 / 2 : ℝ) 2,
        HasDerivWithinAt (coordPsi b (m + 1) N T H') (Ψ' u) (Set.Icc (1 / 2) 2) u ∧ 1 / 2 ≤ Ψ' u) ∧
      ∃! c : ℝ × ℝ × ℝ, IsCoords b (m + 1) N θ T H' c.1 c.2.1 c.2.2)
    (Ea J : Matrix (TorusSite N) (TorusSite N) ℝ)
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
    (∀ u ∈ Set.Icc (1 / 2 : ℝ) 2, ∀ k ∈ ({4, 6} : Finset ℕ), ∀ xs : Fin k → TorusSite N,
      Integrable (fun φ => derivEntry k H' φ xs) (refLaw b (m + 1) N u T)) ∧
    (∃! c : ℝ × ℝ × ℝ, IsCoords b (m + 1) N θ T H' c.1 c.2.1 c.2.2) ∧
    (∃ Ψ' : ℝ → ℝ, ContinuousOn Ψ' (Set.Icc (1 / 2) 2) ∧ ∀ u ∈ Set.Icc (1 / 2 : ℝ) 2,
      HasDerivWithinAt (coordPsi b (m + 1) N T H') (Ψ' u) (Set.Icc (1 / 2) 2) u ∧ 1 / 2 ≤ Ψ' u) ∧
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
  have hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2 := Set.Icc_subset_Icc (by norm_num) (by norm_num) hνFit
  have hBtot : |matrixTotal (coordB b (m + 1) N T H' ν)| ≤ CB * gm :=
    (stepA_rowFunctionals hr _ (hBrow 0)).1
  have hSetting : CoordsSetting b (m + 1) N θ T H' :=
    ⟨htθ, hsize, hHc, hEven, hLattice,
      fun u _ xs => stepA_refHessian_integrable (ν := u) hr.le (by positivity) (hHc.of_le (by norm_num))
        (stepA_derivBound_mono (hH₃₄ 3 (by simp)) le_rfl (by positivity) (by linarith only [hr])) xs⟩
  have hAvg46 (u : ℝ) (hu : u ∈ Set.Icc (1 / 2 : ℝ) 2) (k : ℕ) (hk : k ∈ ({4, 6} : Finset ℕ))
      (xs : Fin k → TorusSite N) : Integrable (fun φ => derivEntry k H' φ xs) (refLaw b (m + 1) N u T) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl
    · exact (stepA_refAvgDeriv_le (by positivity) (hRefT u hu).1 (hDiag u hu) (by positivity)
        (hHc.of_le (by norm_num)) (hH₃₄ 4 (by simp)) xs).1
    · exact (stepA_refAvgDeriv_le (by positivity) (hRefT u hu).1 (hDiag u hu) (by positivity)
        (hHc.of_le (by norm_num)) (hH₅₈ 6 (by decide) (by decide)) xs).1
  have hHfit := hFit hSetting
    (fun u hu _ => hAvg46 u hu 6 (by simp)) ν hνFit
    (fun x y => (stepA_entry_le_of_weightedRow _ hBrow x y).trans
      (mul_le_mul_of_nonneg_right (show CB * gm ≤ ε from (mul_le_mul_of_nonneg_right (by linarith only [hCH]) hg.le).trans hsmallFit)
        (by unfold env; exact Finset.sum_nonneg fun _ _ => by simp only [Pi.one_apply, one_mul]; positivity)))
    (stepA_derivBound_mono (hH₃₄ 4 (by simp))
      (show CH * gm ≤ ε from (mul_le_mul_of_nonneg_right (by linarith only [hCB]) hg.le).trans hsmallFit) hε.le (by linarith only [hr]))
  have hSetting1 : CoordsSetting b (m + 1) N 1 T H' :=
    ⟨hT1, hSetting.2⟩
  have hEfit (u : ℝ) (hu : u ∈ Set.Icc (1 / 2 : ℝ) 2) :=
    hEn hSetting1 (CH * gm) (by positivity) (hH₃₄ 4 (by simp)) u hu
  have hRefTot (u : ℝ) (hu : u ∈ Set.Icc (1 / 2 : ℝ) 2) :
      matrixTotal (refCov b (m + 1) N u T)⁻¹ = T * (1 + T * tau b (m + 1))⁻¹ := by
    obtain ⟨_, _, _, htot, _⟩ := hRefT u hu
    exact htot
  have hReferenceSlope (u : ℝ) (hu : u ∈ Set.Icc (1 / 2 : ℝ) 2) :
      |secondMoment (refInvDerivNu b (m + 1) N u T) + 2 * ((1 + T * tau b (m + 1))⁻¹)^2| ≤
        CR * (T^2 + Real.exp (-cR * N)) := by
    obtain ⟨_, _, _, _, _, _, _, _, hS, _⟩ := hRefT u hu
    exact hS
  have hTotT : matrixTotal (refInvDerivT b (m + 1) N ν T) = ((1 + T * tau b (m + 1))⁻¹)^2 :=
    (hRefT ν hν).2.2.2.2.1
  have hTS : |secondMoment (refInvDerivT b (m + 1) N ν T)| ≤ CR := by
    obtain ⟨_, _, _, _, _, _, _, _, _, hS⟩ := hRefT ν hν
    exact (le_add_of_nonneg_right (abs_nonneg _)).trans hS
  have hRefMove (u : ℝ) (hu : u ∈ Set.Icc (1 / 2 : ℝ) 2) (x y : TorusSite N) :
      DifferentiableAt ℝ (fun v => refCov b (m + 1) N v T x y) u ∧
        |deriv (fun v => refCov b (m + 1) N v T x y) u| ≤ CR ∧
        DifferentiableAt ℝ (fun v => (refCov b (m + 1) N v T)⁻¹ x y) u := by
    obtain ⟨_, hd, _, _, _, _, _, hb, _⟩ := hRefT u hu
    exact ⟨(hd x y).1, hb x y, (hd x y).2.1⟩
  obtain ⟨⟨D, hDc, hDer⟩, hCoords⟩ := hHfit
  have ⟨hDen, hShift⟩ := stepA_finish hr hν hg ha hag hA hK'.le hKg hCH hCB
    hCE hCAe hCJ' hCP hcR hCR htEq hT8 hsize hτ hTR hBtot hHc hH₃₄ hH₅₈
    hRefTot hReferenceSlope hTotT hTS hDiag hRefMove hEfit D hDer (θ := θ) Ea J hJ₀ hJ₂
    hEeq hEavg hSker hB'
  exact ⟨hDen, hAvg46, hCoords, ⟨D, hDc, hDer⟩, hShift⟩

end Phi44.Proofs
