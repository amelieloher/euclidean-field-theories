module

public import Phi44.Defs.S8a.Growth
public import Phi44.Defs.S8b.Waves
public import Phi44.Statements.S7.ReferenceAlias
import Phi44.Proofs.S8b.Exports.LevelForce
import Phi44.Proofs.S8b.Exports.ExpansionSymmetry
import Phi44.Proofs.S8b.Exports.ForceSymmetry
import Phi44.Proofs.S8b.Exports.WaveRemainder

/-!
# Uniform projected force bounds at a retained level

Instantiate the odd-observable estimate for the terms in Step 1
of Proposition 8.22, paper line 2612.
-/

namespace Phi44.Proofs

open MeasureTheory
open scoped ENNReal

/-- Apply the odd-observable projection estimate to the remainder force
and to the Wick cube, with rate lowered to half the expansion rate. -/
public theorem exports_level_force_estimate {r : ℝ} (hr : 0 < r) :
    ∃ D > (0 : ℝ), ∀ {b N : ℕ} [NeZero b] [NeZero N]
      (_hAlias : GaussianReference.alias.Stmt) (_hb : 3 ≤ b) (_ho : Odd b) (_hN : Even N)
      (m : ℕ) {ν t g : ℝ} (_hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2)
      (_ht : t ∈ Set.Ioc (0 : ℝ) 1) (_hg : g ∈ Set.Icc 0 1)
      (_hCov : (refCov b m N ν t).PosDef)
      {H : TorusField N → ℝ} (_hH : IsRegularEnergy H) (μ : Measure (TorusField N))
      (j : TorusSite N) (_hY : MemLp (wave j) 2 μ) (_hpos : 0 < sqNorm μ (wave j))
      {A B C : ℝ} (_hA : 0 ≤ A) (_hB : 0 ≤ B) (_hC : 0 ≤ C),
      DerivBound r 4 (expandRemainder b m N ν t g H) (A * g ^ 2) →
      (∀ φ xs, ‖derivEntryC 3 (wickCube b m N ν t j) φ xs‖ ≤
        B * ((N : ℝ) ^ 2)⁻¹ * envGrowth (r / 2) 1 xs φ) →
      (∀ K F, IsOddObservable j (r / 2) 1 K F →
        MemLp F 2 μ ∧ sqNorm μ (perpPart μ (wave j) F) ≤ ENNReal.ofReal ((C * K) ^ 2)) →
      sqNorm μ (perpPart μ (wave j)
        (fun φ => generator H (wave j) φ + ((ν ^ 2 * g : ℝ) : ℂ) * wickCube b m N ν t j φ)) ≤
        ENNReal.ofReal (((C * D * A) * g ^ 2) ^ 2) ∧
      sqNorm μ (perpPart μ (wave j) (wickCube b m N ν t j)) ≤ ENNReal.ofReal ((C * B) ^ 2) ∧
      (sqNorm μ (perpPart μ (wave j) (generator H (wave j)))).toReal ≤
        ((C * D * A + 4 * (C * B)) * g) ^ 2 := by
  obtain ⟨D, hD, hrem⟩ := exports_wave_remainder_third_bound hr
  refine ⟨D, hD, ?_⟩
  intro b N _ _ hAlias hb ho hN m ν t g hν ht hg hCov H hH μ j hY hp A B C hA hB hC h₄ h₃ hOdd
  let R := expandRemainder b m N ν t g H
  let V (φ : TorusField N) := ∑ y, waveCoeff j y * (sitePartial y R φ : ℂ)
  obtain ⟨hR, he, htR⟩ := exports_expandRemainder_regular hAlias hb ho hN hν ht g hH
  obtain ⟨hV, hev, htv⟩ := exports_force_symmetries hR he htR j
  have hObsV : IsOddObservable j (r / 2) 1 (D * (A * g ^ 2)) V := by
    refine ⟨hV, hev, htv, fun φ xs => ?_⟩
    rw [one_smul]
    exact (hrem N R hR (A * g ^ 2) (by positivity) h₄ j φ xs).trans
      (mul_le_mul_of_nonneg_left
        (envGrowth_antitone_rate (by linarith : r / 2 ≤ r) (fun _ => by norm_num) xs φ) (by positivity))
  obtain ⟨hW, heW, htW⟩ := exports_wickCube_regular hAlias hb ho hN hν ht j
  have hObsW : IsOddObservable j (r / 2) 1 B (wickCube b m N ν t j) :=
    ⟨hW, heW, htW, fun φ xs => by simpa only [one_smul] using h₃ φ xs⟩
  obtain ⟨hVL, hpV⟩ := hOdd _ _ hObsV
  obtain ⟨hWL, hpW⟩ := hOdd _ _ hObsW
  have hpV' : sqNorm μ (perpPart μ (wave j) V) ≤ ENNReal.ofReal (((C * D * A) * g ^ 2) ^ 2) := by
    simpa only [mul_assoc] using hpV
  obtain ⟨hMix, hG⟩ := exports_projected_forces hAlias hb ho hN m hν ht.1 hg hCov
    (hH.1.differentiable (by simp)) μ j hY hp
    (show 0 ≤ C * D * A by positivity) (show 0 ≤ C * B by positivity) hVL hWL hpV' hpW
  exact ⟨hMix, hpW, hG⟩

end Phi44.Proofs
