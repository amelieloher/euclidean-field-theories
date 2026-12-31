module

public import KPZ.Statements.Sec09b.Resampling
import KPZ.Proofs.Sec08.Chaining.Level
import KPZ.Proofs.Sec08.Chaining.Minkowski
import KPZ.Proofs.Sec08.Chaining.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Proof of the chaining Lemma 8.8

Per level, `‖max_k X_{j,k}‖_p ≤ ‖max_k X_{j,k}‖_{p'}
≤ |𝒥_j|^{1/p'} B 2^{-j/α} r₀ = B^{1+1/p'} r₀ ρ^j` with `ρ = 2^{α/p' - 1/α} < 1`; Minkowski's
inequality sums the geometric series, so `C = B^{1+1/p'} / (1 - ρ)`.
-/

open MeasureTheory
open scoped ENNReal

namespace KPZ.Chaining

private theorem level_bound {α B p r₀ : ℝ} (hα : 1 ≤ α) (hB : 1 ≤ B) (hp : 1 ≤ p)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ι : Type} (𝒥 : ℕ → Finset ι) (X : ℕ → ι → Ω → ℝ≥0∞)
    (hm : ∀ j, ∀ k ∈ 𝒥 j, AEMeasurable (X j k) P)
    (hcard : ∀ j : ℕ, ((𝒥 j).card : ℝ) ≤ B * (2 : ℝ) ^ (α * j))
    (hnorm : ∀ j : ℕ, ∀ k ∈ 𝒥 j, eLpNorm (X j k) (ENNReal.ofReal (p + α ^ 2)) P ≤
      ENNReal.ofReal (B * (2 : ℝ) ^ (-((j : ℝ) / α)) * r₀)) (j : ℕ) :
    eLpNorm (fun ω => (𝒥 j).sup fun k => X j k ω) (ENNReal.ofReal p) P ≤
      ENNReal.ofReal (B ^ (1 + 1 / (p + α ^ 2)) * r₀ * ratio α (p + α ^ 2) ^ j) := by
  have hq : 0 < p + α ^ 2 := by positivity
  have hB0 : 0 < B := by linarith
  have h1 := eLpNorm_sup_le (𝒥 j) (X j) (hm j) hq (hnorm j)
  have h2 : eLpNorm (fun ω => (𝒥 j).sup fun k => X j k ω) (ENNReal.ofReal p) P ≤
      eLpNorm (fun ω => (𝒥 j).sup fun k => X j k ω) (ENNReal.ofReal (p + α ^ 2)) P :=
    eLpNorm_le_eLpNorm_of_exponent_le
      (ENNReal.ofReal_le_ofReal (by nlinarith))
  refine h2.trans (h1.trans ?_)
  have h3 : ((𝒥 j).card : ℝ≥0∞) ^ (1 / (p + α ^ 2)) ≤
      ENNReal.ofReal ((B * (2 : ℝ) ^ (α * j)) ^ (1 / (p + α ^ 2))) := by
    rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
    refine ENNReal.rpow_le_rpow ?_ (by positivity)
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (hcard j)
  calc ((𝒥 j).card : ℝ≥0∞) ^ (1 / (p + α ^ 2)) *
        ENNReal.ofReal (B * (2 : ℝ) ^ (-((j : ℝ) / α)) * r₀)
      ≤ ENNReal.ofReal ((B * (2 : ℝ) ^ (α * j)) ^ (1 / (p + α ^ 2))) *
        ENNReal.ofReal (B * (2 : ℝ) ^ (-((j : ℝ) / α)) * r₀) := by gcongr
    _ = ENNReal.ofReal ((B * (2 : ℝ) ^ (α * j)) ^ (1 / (p + α ^ 2)) *
        (B * (2 : ℝ) ^ (-((j : ℝ) / α)) * r₀)) :=
        (ENNReal.ofReal_mul (by positivity)).symm
    _ = _ := by rw [level_identity hB0]

public theorem chaining_main : Chaining.Stmt := by
  intro α B p hα hB hp
  have hq : 0 < p + α ^ 2 := by positivity
  have hB0 : 0 < B := by linarith
  have hρ := ratio_lt_one hα hp
  have hρ0 := ratio_pos α (p + α ^ 2)
  set ρ := ratio α (p + α ^ 2) with hρdef
  set c := B ^ (1 + 1 / (p + α ^ 2)) with hc
  have hc0 : 0 < c := Real.rpow_pos_of_pos hB0 _
  refine ⟨c / (1 - ρ), fun r₀ hr Ω _ P _ ι 𝒥 X hm hcard hnorm => ?_⟩
  have hsum : Summable fun j : ℕ => c * r₀ * ρ ^ j :=
    (summable_geometric_of_lt_one hρ0.le hρ).mul_left _
  calc eLpNorm (fun ω => ∑' j, (𝒥 j).sup fun k => X j k ω) (ENNReal.ofReal p) P
      ≤ ∑' j, eLpNorm (fun ω => (𝒥 j).sup fun k => X j k ω) (ENNReal.ofReal p) P :=
        eLpNorm_tsum_le _ (fun j => aemeasurable_finset_sup _ _ (hm j))
          (by simpa using hp) ENNReal.ofReal_ne_top
    _ ≤ ∑' j : ℕ, ENNReal.ofReal (c * r₀ * ρ ^ j) :=
        ENNReal.tsum_le_tsum fun j => level_bound hα hB hp 𝒥 X hm hcard hnorm j
    _ = ENNReal.ofReal (∑' j : ℕ, c * r₀ * ρ ^ j) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) hsum).symm
    _ = ENNReal.ofReal (c / (1 - ρ) * r₀) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hρ0.le hρ]
        congr 1
        ring

end KPZ.Chaining
