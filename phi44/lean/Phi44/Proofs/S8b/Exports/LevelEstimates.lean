module

public import Phi44.Defs.S8a.Growth
public import Phi44.Defs.S8b.Waves
public import Phi44.Statements.S7.ReferenceAlias
import Phi44.Proofs.S8b.Exports.LevelCovariance
import Phi44.Proofs.S8b.Exports.LevelForceEstimate
import Phi44.Proofs.S8b.Exports.ExpansionSymmetry
import Phi44.Proofs.S8b.Exports.ScoreIntegrability
import Phi44.Proofs.S8b.Exports.EnvelopeIntegral
import Phi44.Proofs.S8b.Exports.RemainderIntegral
import Phi44.Proofs.S8b.Exports.ReferenceSymbol
import Phi44.Proofs.S8b.Exports.Dispersion
import Phi44.Proofs.S8b.Exports.Wave

/-!
# Force and inverse variance estimates at a retained level

Collect the local estimates of Proposition 8.22, paper lines
2608–2650, with constants uniform in the retained level.
-/

namespace Phi44.Proofs

open Matrix MeasureTheory
open scoped ENNReal ContDiff

/-- The level's wave estimates, given the upper wave variances from the
observation chain and the local expansion and odd-observable estimates. -/
public theorem exports_retained_level_estimates {r Cmom Codd A B D Wzero Wnonzero : ℝ}
    (hr : 0 < r) (hMom : 0 < Cmom) (hOdd : 0 ≤ Codd) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hD : 0 ≤ D) (_hWz : 0 ≤ Wzero) (_hWn : 0 ≤ Wnonzero) :
    ∃ C > (0 : ℝ), ∃ g₀ > (0 : ℝ),
    ∀ {b N : ℕ} [NeZero b] [NeZero N] (_ha : GaussianReference.alias.Stmt)
      (_hb : 3 ≤ b) (_ho : Odd b) (_hn : Even N) (m : ℕ) {ν t g : ℝ}
      (_hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (_ht : t ∈ Set.Ioc (0 : ℝ) 1)
      (_hg : g ∈ Set.Ioc (0 : ℝ) g₀) (_hsize : ((N : ℝ) ^ 4)⁻¹ ≤ t ^ 2)
      (_hcov : (refCov b m N ν t).PosDef) {H : TorusField N → ℝ} (_hH : IsRegularEnergy H)
      (_hμ : HasGibbsDensity H),
      let μ := gibbsLaw H
      let V := fun j => (sqNorm μ (wave j)).toReal
      (∀ x : TorusSite N, ∀ s : ℝ, 2 ≤ s →
        (∫⁻ φ, ‖φ x‖ₑ ^ s ∂μ) ^ (1 / s) ≤ ENNReal.ofReal (Cmom * Real.sqrt s)) →
      (∀ x, ∑ y, |condMean b 0 m N ν t x y| ≤ D * ((b : ℝ) ^ m)⁻¹) →
      DerivBound r 2 (expandRemainder b m N ν t g H) (A * g ^ 2) →
      DerivBound r 4 (expandRemainder b m N ν t g H) (A * g ^ 2) →
      (∀ j φ xs, ‖derivEntryC 3 (wickCube b m N ν t j) φ xs‖ ≤
        B * ((N : ℝ) ^ 2)⁻¹ * envGrowth (r / 2) 1 xs φ) →
      (∀ j K F, IsOddObservable j (r / 2) 1 K F →
        MemLp F 2 μ ∧ sqNorm μ (perpPart μ (wave j) F) ≤ ENNReal.ofReal ((Codd * K) ^ 2)) →
      V 0 ≤ Wzero / t →
      (∀ j ≠ 0, V j ≤ Wnonzero * (momNorm j ^ 2)⁻¹) →
      ∀ j, MemLp (wave j) 2 μ ∧ 0 < sqNorm μ (wave j) ∧
        sqNorm μ (perpPart μ (wave j) (fun φ => generator H (wave j) φ +
          ((ν ^ 2 * g : ℝ) : ℂ) * wickCube b m N ν t j φ)) ≤ ENNReal.ofReal ((C * g ^ 2) ^ 2) ∧
        ‖((V j)⁻¹ : ℂ) - (convSymbol (refCov b m N ν t) j)⁻¹‖ ≤ C * g ^ 2 ∧
        sqNorm μ (perpPart μ (wave j) (wickCube b m N ν t j)) ≤ ENNReal.ofReal (C ^ 2) ∧
        (sqNorm μ (perpPart μ (wave j) (generator H (wave j)))).toReal ≤ (C * g) ^ 2 := by
  obtain ⟨L, hL, hforce⟩ := exports_level_force_estimate hr
  let a := (4 * Cmom ^ 2 * Real.exp 1)⁻¹
  let E := 2 * Real.exp (1 / a)
  let Rbound := A * E * (coerciveExpMass r) ^ 3
  let P := Codd * L * A + 4 * (Codd * B)
  let W := max (max Wzero Wnonzero) (max 36 (9 * Real.pi ^ 2))
  have hW : 0 < W := (by norm_num : (0 : ℝ) < 36).trans_le ((le_max_left _ _).trans (le_max_right _ _))
  have hRm : 0 ≤ Rbound := by dsimp [Rbound, E]; positivity [(coerciveExpMass_pos hr).le]
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  obtain ⟨Cinv, hCinv, ginv, hginv, hinv⟩ :=
    exports_level_inverse_comparison hRm hW.le hD (sq_nonneg P)
  let C := Cinv + Codd * L * A + Codd * B + P
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, min 1 ginv, lt_min (by norm_num) hginv, ?_⟩
  intro b N _ _ ha hb ho hn m ν t g hν ht hg hsize hcov H hH hμ μ V
    hmom hrow h₂ h₄ hw hodd hz hnonzero
  let : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have hsite (x : TorusSite N) : MemLp (fun φ => φ x) 2 μ := by
    rw [memLp_iff, eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num)]
    · exact (hmom x 2 le_rfl).trans_lt ENNReal.ofReal_lt_top
    · exact (measurable_pi_apply x).aestronglyMeasurable
  have hY (j : TorusSite N) : MemLp (wave j) 2 μ := by
    unfold wave
    exact memLp_finsetSum _ fun i _ => ((hsite i).ofReal).const_mul _
  have hYp (j : TorusSite N) : 0 < sqNorm μ (wave j) := exports_sqNorm_wave_pos hμ j
  have hExp (x : TorusSite N) : MemLp (fun φ => Real.exp |φ x|) 2 μ ∧
      (∫ φ, Real.exp |φ x| ∂μ) ≤ E := by
    simpa only [one_mul, one_pow, E, a] using
      exports_site_exp_memLp (measurable_pi_apply x) hMom (hmom x) 1
  have hR := (exports_expandRemainder_regular (m := m) ha hb ho hn hν ht g hH).1
  have hRi (j : TorusSite N) := exports_remainder_wave_integral hr
    (by dsimp only [E]; positivity) (show 0 ≤ A * g ^ 2 by positivity)
    (fun x => (hExp x).1) (fun x => (hExp x).2) (hR.of_le (by simp)) h₂ j
  obtain ⟨hScore, hHess⟩ := exports_regular_energy_integrability (μ := μ) hH hsite
  have hg₁ : g ∈ Set.Icc (0 : ℝ) 1 := ⟨hg.1.le, hg.2.trans (min_le_left _ _)⟩
  have hForce (j : TorusSite N) :=
    hforce ha hb ho hn m hν ht hg₁ hcov hH μ j (hY j) (hYp j) hA hB hOdd h₄ (hw j) (hodd j)
  let R := expandRemainder b m N ν t g H
  have hBavg (j : TorusSite N) :
      (∫ φ, ‖∑ x, ∑ y, star (waveCoeff j x) * (hessian R φ x y : ℂ) * waveCoeff j y‖ ∂μ)
        ≤ Rbound * g ^ 2 := (hRi j).2.trans_eq (by dsimp only [Rbound]; ring)
  have hPg (j : TorusSite N) :
      (sqNorm μ (perpPart μ (wave j) (generator H (wave j)))).toReal ≤ P ^ 2 * g ^ 2 := by
    rw [← mul_pow]
    exact (hForce j).2.2
  have hWz' : Wzero ≤ W := (le_max_left _ _).trans (le_max_left _ _)
  have hWn' : Wnonzero ≤ W := (le_max_right _ _).trans (le_max_left _ _)
  have hW36 : 36 ≤ W := (le_max_left _ _).trans (le_max_right _ _)
  have hπ : 9 * Real.pi ^ 2 ≤ W := (le_max_right _ _).trans (le_max_right _ _)
  let Wref := fun j => (convSymbol (refCov b m N ν t) j).re
  have hz' : V 0 ≤ W / t ∧ Wref 0 ≤ W / t := by
    refine ⟨hz.trans (div_le_div_of_nonneg_right hWz' ht.1.le), ?_⟩
    have hh := (exports_reference_symbol ha hb ho hn m hν ht (0 : TorusSite N)).2.2.2.2
    have h0 : omegaSymbol (torusMomentum (0 : TorusSite N)) = 0 := by
      simp [omegaSymbol, torusMomentum]
    exact (by simpa only [h0, zero_add] using hh : Wref 0 ≤ 36 / t).trans
      (div_le_div_of_nonneg_right hW36 ht.1.le)
  have hn' (j : TorusSite N) (hj : j ≠ 0) : V j ≤ W * (momNorm j ^ 2)⁻¹ ∧
      Wref j ≤ W * (momNorm j ^ 2)⁻¹ := by
    refine ⟨(hnonzero j hj).trans (mul_le_mul_of_nonneg_right hWn' (by positivity)), ?_⟩
    have hd := (exports_omega_bounds j).1
    have hδ : 0 < 4 / Real.pi ^ 2 * momNorm j ^ 2 := mul_pos (by positivity) (sq_pos_of_pos (momNorm_pos hj))
    exact ((exports_reference_symbol ha hb ho hn m hν ht j).2.2.2.2.trans
      (div_le_div_of_nonneg_left (by norm_num) hδ (hd.trans (le_add_of_nonneg_right ht.1.le)))).trans
        (by rw [show (36 : ℝ) / (4 / Real.pi ^ 2 * momNorm j ^ 2) =
          (9 * Real.pi ^ 2) * (momNorm j ^ 2)⁻¹ by field_simp [Real.pi_ne_zero]; ring]
            exact mul_le_mul_of_nonneg_right hπ (by positivity))
  have hInverse := hinv ha hb ho hn m hν ht ⟨hg.1, hg.2.trans (min_le_right _ _)⟩ hsize hcov
    hH hμ hsite hScore hHess hY (hRi 0).1 hBavg hPg hrow hz' hn'
  have hc₁ : Codd * L * A ≤ C := by dsimp only [C]; linarith only [hCinv, mul_nonneg hOdd hB, hP]
  have hc₂ : Codd * B ≤ C := by dsimp only [C]; linarith only [hCinv, show 0 ≤ Codd * L * A by positivity, hP]
  have hc₃ : Cinv ≤ C := by dsimp only [C]; linarith only [show 0 ≤ Codd * L * A by positivity, mul_nonneg hOdd hB, hP]
  have hc₄ : P ≤ C := by dsimp only [C]; linarith only [hCinv, show 0 ≤ Codd * L * A by positivity, mul_nonneg hOdd hB]
  intro j
  obtain ⟨h1, h2, h3⟩ := hForce j
  exact ⟨hY j, hYp j,
    h1.trans (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right hc₁ (sq_nonneg _)) 2)),
    (hInverse j).trans (mul_le_mul_of_nonneg_right hc₃ (sq_nonneg _)),
    h2.trans (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) hc₂ 2)),
    h3.trans (pow_le_pow_left₀ (mul_nonneg hP hg.1.le) (mul_le_mul_of_nonneg_right hc₄ hg.1.le) 2)⟩

end Phi44.Proofs
