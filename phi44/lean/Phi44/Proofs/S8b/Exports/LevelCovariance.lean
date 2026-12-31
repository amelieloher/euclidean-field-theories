module

public import Phi44.Defs.S8a.Growth
public import Phi44.Defs.S8b.Waves
public import Phi44.Statements.S7.ReferenceAlias
import Phi44.Proofs.S8b.Exports.LevelCovarianceTransport
import Phi44.Proofs.S8b.Exports.InverseCovariance
import Phi44.Proofs.S8b.Exports.ProjectionBounds
import Phi44.Proofs.S8b.Exports.CovarianceAverage
import Phi44.Proofs.S8b.Exports.ReferenceSymbol

/-!
# Absorbing the curvature comparison error

Combine the generator identity, the integrated Hessian remainder and
the finite-grid variance comparison in Proposition 8.22, paper lines
2629–2650.
-/

namespace Phi44.Proofs

open Matrix MeasureTheory
open scoped Matrix ComplexConjugate ContDiff ENNReal

/-- The uniform inverse-wave comparison at a single retained level. -/
public theorem exports_level_inverse_comparison {A B D P : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (_hD : 0 ≤ D) (hP : 0 ≤ P) :
    ∃ C > (0 : ℝ), ∃ g₀ > (0 : ℝ), ∀ {b N : ℕ} [NeZero b] [NeZero N]
      (_ha : GaussianReference.alias.Stmt) (_hb : 3 ≤ b) (_ho : Odd b) (_hN : Even N)
      (m : ℕ) {ν t g : ℝ} (_hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (_ht : t ∈ Set.Ioc (0 : ℝ) 1)
      (_hg : g ∈ Set.Ioc (0 : ℝ) g₀) (_hsize : ((N : ℝ) ^ 4)⁻¹ ≤ t ^ 2)
      (_hcov : (refCov b m N ν t).PosDef) {H : TorusField N → ℝ} (_hH : IsRegularEnergy H)
      (_hμ : HasGibbsDensity H)
      (_hsite : ∀ x : TorusSite N, MemLp (fun φ => φ x) 2 (gibbsLaw H))
      (_hscore : ∀ x, MemLp (sitePartial x H) 2 (gibbsLaw H))
      (_hhess : ∀ x y, Integrable (fun φ => hessian H φ x y) (gibbsLaw H)),
      let R := expandRemainder b m N ν t g H
      let J := condMean b 0 m N ν t
      let V := fun j => (sqNorm (gibbsLaw H) (wave j)).toReal
      let W := fun j => (convSymbol (refCov b m N ν t) j).re
      (∀ j, MemLp (wave j) 2 (gibbsLaw H)) →
      (∀ x y, Integrable (fun φ => hessian R φ x y) (gibbsLaw H)) →
      (∀ j : TorusSite N,
        (∫ φ, ‖∑ x, ∑ y, conj (waveCoeff j x) * (hessian R φ x y : ℂ) * waveCoeff j y‖
          ∂gibbsLaw H) ≤ A * g ^ 2) →
      (∀ j, (sqNorm (gibbsLaw H) (perpPart (gibbsLaw H) (wave j) (generator H (wave j)))).toReal ≤
        P * g ^ 2) →
      (∀ x, ∑ y, |J x y| ≤ D * ((b : ℝ) ^ m)⁻¹) →
      (V 0 ≤ B / t ∧ W 0 ≤ B / t) →
      (∀ j ≠ 0, V j ≤ B * (momNorm j ^ 2)⁻¹ ∧ W j ≤ B * (momNorm j ^ 2)⁻¹) →
      ∀ j, ‖((V j)⁻¹ : ℂ) - (convSymbol (refCov b m N ν t) j)⁻¹‖ ≤ C * g ^ 2 := by
  let M := 1 + 12 * D ^ 2 + A + P
  let K := max (D ^ 2 * M * B ^ 2) (D ^ 2 * max (2 * B) (M * B ^ 2) * 48 ^ 4)
  have hM : 0 < M := by dsimp [M]; positivity
  have hK : 0 ≤ K := (by positivity : 0 ≤ D ^ 2 * M * B ^ 2).trans (le_max_left _ _)
  let g₀ := min 1 (1 / (2 * (1 + K)))
  have hg₀ : 0 < g₀ := lt_min (by norm_num) (by positivity)
  refine ⟨M * (max 1 (32 * K ^ 2) + 1), mul_pos hM (by linarith [le_max_left (1 : ℝ) (32 * K ^ 2)]),
    g₀, hg₀, ?_⟩
  intro b N _ _ ha hb ho hN m ν t g hν ht hg hsize hcov H hH hμ hsite hscore hhess R J V W
    hY hR hAvg hProj hrow hzero hnonzero
  let L : ℝ := (b : ℝ) ^ m
  have hL : 0 < L := by dsimp [L]; positivity
  let E (x : TorusSite (b ^ (m - 0) * N)) :=
    |(∫ φ, (J *ᵥ φ) x ^ 2 ∂gibbsLaw H) - levelZeroCov b m N ν t x x|
  classical
  obtain ⟨x₀, _, hx₀⟩ := Finset.exists_max_image Finset.univ E ⟨0, Finset.mem_univ _⟩
  let e := L ^ 2 * E x₀
  have he : 0 ≤ e := mul_nonneg (sq_nonneg _) (abs_nonneg _)
  have htransport : e ≤ D ^ 2 * (((N : ℝ) ^ 4)⁻¹ * ∑ q, |V q - W q|) :=
    exports_level_covariance_transport ha hb ho hN m hν ht hH.2.2.1.1 hsite hrow x₀
  have hV (j : TorusSite N) : 0 < V j := by
    change 0 < (sqNorm (gibbsLaw H) (wave j)).toReal
    exact ENNReal.toReal_pos (exports_sqNorm_wave_pos hμ j).ne'
      (by rw [exports_sqNorm_eq_lpNorm_sq (hY j)]; exact ENNReal.ofReal_ne_top)
  have hRef (j : TorusSite N) :
      convSymbol (refCov b m N ν t) j = (W j : ℂ) ∧ 0 < W j := by
    have hh := exports_reference_symbol ha hb ho hN m hν ht j
    exact ⟨hh.1, hh.2.2.1⟩
  have hcompare (j : TorusSite N) : |(V j)⁻¹ - (W j)⁻¹| ≤ M * (g * (e + g)) := by
    have hvar (x : TorusSite (b ^ (m - 0) * N)) : E x ≤ E x₀ := hx₀ x (Finset.mem_univ x)
    have hcmp := exports_inverse_covariance_error m H hH.1 ha hb ho hN hν ht.1 hcov j
      (abs_nonneg (a := (∫ φ, (J *ᵥ φ) x₀ ^ 2 ∂gibbsLaw H) - levelZeroCov b m N ν t x₀ x₀))
      hμ hsite (hY j) hscore hhess hR hvar (hAvg j) (hProj j) hrow
    change ‖((V j)⁻¹ : ℂ) - (convSymbol (refCov b m N ν t) j)⁻¹‖ ≤
      |3 * ν ^ 2 * g| * (E x₀ * L ^ 2) * D ^ 2 + A * g ^ 2 + P * g ^ 2 at hcmp
    rw [(hRef j).1, ← Complex.ofReal_inv (V j), ← Complex.ofReal_inv (W j), ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      mul_comm (E x₀), ← show e = L ^ 2 * E x₀ from rfl,
      abs_of_nonneg (mul_nonneg (by positivity) hg.1.le)] at hcmp
    have hν' : ν ^ 2 ≤ 4 := by nlinarith [hν.1, hν.2]
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hν' (by norm_num : (0 : ℝ) ≤ 3)) hg.1.le)
      (mul_nonneg he (sq_nonneg D))
    have hge := mul_nonneg hg.1.le he
    have hDg := mul_nonneg (sq_nonneg D) (sq_nonneg g)
    have hAge := mul_nonneg hA hge
    have hPge := mul_nonneg hP hge
    exact hcmp.trans (by
      dsimp only [M]
      nlinarith only [hmul, hge, hDg, hAge, hPge, sq_nonneg g])
  have hg₁ : g ≤ 1 := hg.2.trans (min_le_left _ _)
  have hKg : K * g ≤ 1 / 2 := by
    have hh : g ≤ 1 / (2 * (1 + K)) := hg.2.trans (min_le_right _ _)
    have hh' := (le_div_iff₀ (by positivity : 0 < 2 * (1 + K))).mp hh
    nlinarith only [hh', hg.1]
  have h := (exports_covariance_average_absorb hM.le hB (sq_nonneg D) he hg.1 hg₁ ht.1 hsize V W
    hV (fun j => (hRef j).2) hcompare hzero hnonzero htransport hKg).2
  intro j
  rw [(hRef j).1, ← Complex.ofReal_inv (V j), ← Complex.ofReal_inv (W j), ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact h j

end Phi44.Proofs
