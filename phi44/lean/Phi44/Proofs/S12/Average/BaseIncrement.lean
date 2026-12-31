module

public import Phi44.Statements.S12.ResponseIdentities
public import Phi44.Statements.Foundations.S8b.FlowDomain
import Phi44.Proofs.S12.Average.BaseForce
import Phi44.Proofs.S12.Average.SpinForce
import Phi44.Proofs.S1314.Cubic.EnergyNorms
import Phi44.Proofs.S1314.TwoGrad.ScalarNorm
import Phi44.Proofs.S1314.TwoGrad.WeakLinear

/-!
# The unit-length increment

The generator bound at paper line 4239 follows from the projected force
at short response lengths and the nonlinear component at unit length.
-/

open Filter MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs.Average

open TwoGrad

/-- Domain and generator estimate for the base increment `Z₁ - X`.
The two short-length hypotheses are (e.entry) and (e.gradZ) of the
comparison lemma at the given mass. -/
public theorem base_increment_generator_le (hI : ResponseIdentities.Stmt) (hD : FlowDomain.Stmt)
    {N : ℕ} [NeZero N] (mass g : ℝ) (hg : 0 < g) (k : TorusSite N)
    {A : ℝ → ℝ} {Z : ℝ → TorusField N → ℂ} {G : ℝ → TorusField N → TorusSite N → ℂ}
    (hResp : IsResponseFamily (torusGibbs N mass g) (wave k) (waveCoeff k) A Z G)
    {B K : ℝ} (hB : 0 ≤ B) (hK : 0 ≤ K)
    (hW : ∀ r : ℝ, 0 < r →
      sqNorm (torusGibbs N mass g) (nonlinearResponse (torusGibbs N mass g) (wave k) (Z r)) ≤
        ENNReal.ofReal ((B * r ^ 2) ^ 2))
    (hG : ∀ r : ℝ, 0 < r →
      sqNormField (torusGibbs N mass g) (fun φ i => waveCoeff k i - G r φ i) ≤ ENNReal.ofReal ((K * r) ^ 2)) :
    let μ := torusGibbs N mass g
    let P := generator (gibbsEnergy N mass g) (wave k)
    let α := (sqNorm μ (wave k)).toReal⁻¹
    let W s := nonlinearResponse μ (wave k) (Z s)
    let h := fun φ => -(α : ℂ) * wave k φ + W 1 φ - P φ
    IsWeakGenerator μ (fun φ => Z 1 φ - wave k φ) (fun φ x => G 1 φ x - waveCoeff k x) h ∧
      Real.sqrt (sqNorm μ h).toReal ≤ 2 * B := by
  intro μ P α W h
  obtain ⟨hX, hP⟩ := spin_wave_domains hD mass g hg k
  let F (φ : TorusField N) := -P φ - (α : ℂ) * wave k φ
  let V (φ : TorusField N) (i : TorusSite N) := -classicalGrad P φ i - (α : ℂ) * waveCoeff k i
  have hF : IsWeakGrad μ F V := by
    simpa only [F, V, neg_one_mul, neg_mul, one_mul, ← sub_eq_add_neg] using
      weakGrad_lincomb hP hX.1 (-1) (-(α : ℂ))
  have hgZ (r : ℝ) (hr : 0 < r) : IsWeakGenerator μ (Z r) (G r)
      (fun φ => -(α : ℂ) * wave k φ + ((r ^ 2)⁻¹ : ℝ) * W r φ) := by
    have hh := (hI N mass g hg k A Z G hResp r hr).2.2.2.2.2
    convert hh using 1
    funext φ
    dsimp only [μ, W, α]
    push_cast
    ring
  have hWr (r : ℝ) (hr : 0 < r) : MemLp (W r) 2 μ :=
    (hResp r hr).2.1.1.sub (hX.1.1.const_mul _)
  have hFbd := projected_force_norm_le (P := fun φ => -P φ) (a := α) (by simpa only [neg_neg] using hX)
    hgZ hWr F rfl V hF B K hB hK hW hG
  refine ⟨?_, ?_⟩
  · have hZ := hgZ 1 zero_lt_one
    simpa only [h, one_mul, neg_one_mul, one_pow, inv_one, Complex.ofReal_one, ← sub_eq_add_neg] using
      weakGenerator_lincomb hZ hX 1 (-1)
  · have he : h = F + W 1 := by funext φ; dsimp only [h, F, Pi.add_apply]; ring
    change cubicNorm μ h ≤ _
    rw [he]
    have hWbd : cubicNorm μ (W 1) ≤ B := by
      exact cubic_norm_le_of_sq_le hB (by simpa only [one_pow, mul_one] using hW 1 zero_lt_one)
    rw [← cubic_norm_of_memLp hF.1] at hFbd
    calc
      _ ≤ cubicNorm μ F + cubicNorm μ (W 1) := cubic_norm_add hF.1 (hWr 1 zero_lt_one)
      _ ≤ B + B := add_le_add hFbd hWbd
      _ = 2 * B := (two_mul B).symm

end Phi44.Proofs.Average
