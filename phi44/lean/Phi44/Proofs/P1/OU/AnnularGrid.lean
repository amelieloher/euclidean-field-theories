module

public import Phi44.Proofs.P1.OU.UniformMomentumLimit
import Phi44.Proofs.P1.OU.SmallMomentum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Relative multiplier estimates on the torus annulus

The lower cutoff of the Fourier support converts uniform volume
convergence into a relative estimate for the inverse wave variance.
The upper cutoff supplies the mobility energy condition of line 4950.
-/

open Filter MeasureTheory Set Topology

namespace Phi44.Proofs

/-- The lattice dispersion is bounded above by its continuum quadratic
symbol, as used to select the radius in line 4950. -/
public theorem ou_latticeSymbol_le_euclid_sq (p : Fin 4 → ℝ) :
    latticeSymbol p ≤ euclidNorm p ^ 2 := by
  rw [euclidNorm, Real.sq_sqrt (Finset.sum_nonneg fun k _ => sq_nonneg (p k)), latticeSymbol, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  have hs := Real.abs_sin_le_abs (x := p k / 2)
  have he := (sq_le_sq.mpr hs : Real.sin (p k / 2) ^ 2 ≤ (p k / 2) ^ 2)
  rw [show p k = 2 * (p k / 2) by ring, Real.cos_two_mul]
  nlinarith only [Real.sin_sq_add_cos_sq (p k / 2), he]

/-- The small-momentum stiffness in the lattice symbol form yields the
relative estimate with the Euclidean quadratic symbol. -/
public theorem ou_relative_continuum_symbol (A : (Fin 4 → ℝ) → ℝ) {ν : ℝ} (hν : 0 < ν)
    (hLattice : ∀ ε > (0 : ℝ), ∃ d > (0 : ℝ), ∀ p, euclidNorm p < d →
      |A p - ν * latticeSymbol p| ≤ ε * latticeSymbol p) :
    ∀ ε > (0 : ℝ), ∃ d > (0 : ℝ), ∀ p, euclidNorm p < d →
      |A p - ν * euclidNorm p ^ 2| ≤ ε * euclidNorm p ^ 2 := by
  intro ε hε
  obtain ⟨d₁, hd₁, h₁⟩ := hLattice (ε / 2) (half_pos hε)
  obtain ⟨d₂, hd₂, h₂⟩ := ou_latticeSymbol_small (ε / (2 * ν)) (div_pos hε (by positivity))
  refine ⟨min d₁ d₂, lt_min hd₁ hd₂, fun p hp => ?_⟩
  have ha := (h₁ p (hp.trans_le (min_le_left _ _))).trans
    (mul_le_mul_of_nonneg_left (ou_latticeSymbol_le_euclid_sq p) (by positivity))
  have hb := mul_le_mul_of_nonneg_left (h₂ p (hp.le.trans (min_le_right _ _))) hν.le
  calc
    _ ≤ |A p - ν * latticeSymbol p| + ν * |latticeSymbol p - euclidNorm p ^ 2| := by
      have hh := abs_add_le (A p - ν * latticeSymbol p) (ν * (latticeSymbol p - euclidNorm p ^ 2))
      rw [abs_mul, abs_of_pos hν] at hh
      convert hh using 2
      ring
    _ ≤ ε / 2 * euclidNorm p ^ 2 + ν * (ε / (2 * ν) * euclidNorm p ^ 2) := add_le_add ha hb
    _ = _ := by field_simp [hν.ne']; ring

/-- Uniform volume estimates for an inverse variance and a response
coefficient on a compact set bounded away from zero momentum. -/
public theorem ou_band_limit_transfer
    (L : ℕ → ℕ) [∀ M, NeZero (L M)] (hL : Tendsto (fun M => (L M : ℝ)) atTop atTop)
    {K : Set (Fin 4 → ℝ)} (hK : IsCompact K) (hKB : K ⊆ brillouinZone)
    {d ν ζ ε : ℝ} (hd : 0 < d) (hε : 0 < ε)
    (hAway : ∀ p ∈ K, d ≤ euclidNorm p)
    (A α : (Fin 4 → ℝ) → ℝ) (hA : ContinuousOn A K) (hα : ContinuousOn α K)
    (a u : ∀ M, TorusSite (L M) → ℝ)
    (hLim : ∀ p ∈ K, ∀ j : ∀ M, TorusSite (L M),
      Tendsto (fun M => torusMomentumBZ (j M)) atTop (𝓝 p) →
      Tendsto (fun M => a M (j M)) atTop (𝓝 (A p)) ∧
        Tendsto (fun M => u M (j M)) atTop (𝓝 (α p)))
    (hSym : ∀ p ∈ K, |A p - ν * euclidNorm p ^ 2| ≤ ε / 2 * euclidNorm p ^ 2)
    (hMob : ∀ p ∈ K, |ζ - α p| ≤ ε / 2) :
    ∀ᶠ M in atTop, ∀ j : TorusSite (L M), torusMomentumBZ j ∈ K →
      |a M j - ν * euclidNorm (torusMomentumBZ j) ^ 2| ≤ ε * euclidNorm (torusMomentumBZ j) ^ 2 ∧
      |u M j - ζ| ≤ ε := by
  have h₁ := ou_uniform_momentum_limit L hL hK hKB a A hA
    (fun p hp j hj => (hLim p hp j hj).1) (show 0 < ε / 2 * d ^ 2 by positivity)
  have h₂ := ou_uniform_momentum_limit L hL hK hKB u α hα
    (fun p hp j hj => (hLim p hp j hj).2) (half_pos hε)
  filter_upwards [h₁, h₂] with M h₁ h₂ j hj
  let p := torusMomentumBZ j
  have hSq : ε / 2 * d ^ 2 ≤ ε / 2 * euclidNorm p ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le (hAway p hj) 2) (by positivity)
  have hA' : |a M j - ν * euclidNorm p ^ 2| ≤ ε * euclidNorm p ^ 2 := ((abs_sub_le (a M j) (A p) (ν * euclidNorm p ^ 2)).trans
    (add_le_add ((h₁ j hj).le.trans hSq) (hSym p hj))).trans_eq (by ring)
  have hh := abs_sub_le (u M j) (α p) ζ
  rw [abs_sub_comm (α p)] at hh
  exact ⟨hA', hh.trans ((add_le_add (h₂ j hj).le (hMob p hj)).trans_eq (add_halves ε))⟩

end Phi44.Proofs
