module

public import Phi44Eps.Defs.S5.Volume
import Phi44Eps.Proofs.S5.FiniteSet.Criterion
import Phi44Eps.Proofs.S5.FreeLaws.SecondMoment
import Phi44Eps.Proofs.S5.FreeLaws.Torus
import Phi44Eps.Proofs.S5.FreeState.Main
import Phi44Eps.Proofs.S5.Interaction.Kernel
import Phi44Eps.Proofs.S5.Limits.Monotone
import Phi44Eps.Proofs.S5.Limits.Rows
import Phi44Eps.Proofs.S5.Sources.Decay

/-!
# The masses with finite susceptibility

Paper `paper/phi44eps.tex`, lines 164 and 1115. Lemma 5.7(i) with `Λ = {0}` and `s = 0` gives `χ(λ) < ∞` as soon as the variance `v` of an isolated spin satisfies `v ∑_{z ≠ 0} J(z) < 1`. For `g < ∞` one has
`v ≤ 1/λ`, and for `g = ∞` one has `v = b`, so there are such masses. With the monotonicity in `λ` every mass above `λ_c` has a finite susceptibility, and it is not used that `λ_c > -∞`.

* `exists_susceptibility_lt_top`: the set `{χ < ∞}` is not empty;
* `susceptibility_lt_top_of_criticalMass_lt`: `χ(λ) < ∞` for `λ > λ_c`.
-/

public section

open Finset MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.PressureSecond

variable {ε : ℝ} {g : ℝ≥0∞}

/-- The variance of an isolated spin is as small as we like. -/
private theorem exists_isolated_le (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hg : 0 < g) {δ : ℝ} (hδ : 0 < δ) :
    ∃ lam : ℝ, IsFerroParam g (-lam) ∧ twoPoint (cutBoxLaw ε g lam ⊤ {0}) 0 ≤ δ := by
  by_cases ht : g = ⊤
  · subst ht
    have hgb : IsFerroParam ⊤ (-(-δ)) := ⟨hg, fun _ => by linarith⟩
    have hJ := Limits.isInteractionKernel_cutInteraction hε (-δ) ENNReal.zero_lt_top
    refine ⟨-δ, hgb, (Sources.pairMoment_boxLaw_le hgb hJ {0} 0 0).trans (le_of_eq ?_)⟩
    have hP : IsProbabilityMeasure (cutLawTop ε ⊤ (-δ) ⊤ 0) := (freeStateLimit ⊤ _ _ hgb hJ).2.1.1
    have hae := ((secondMomentBound ε hε ⊤ (-δ) ⊤ hgb ENNReal.zero_lt_top).1 rfl).2
    calc ∫ φ, φ 0 * φ 0 ∂cutLawTop ε ⊤ (-δ) ⊤ 0 = ∫ _, δ ∂cutLawTop ε ⊤ (-δ) ⊤ 0 :=
          integral_congr_ae (hae.mono fun φ hφ => (pow_two (φ 0)).symm.trans ((hφ 0).trans (neg_neg δ)))
      _ = δ := by simp
  · have hgb : IsFerroParam g (-δ⁻¹) := ⟨hg, fun h => absurd h ht⟩
    refine ⟨δ⁻¹, hgb, ?_⟩
    have h1 := (((secondMomentBound ε hε g δ⁻¹ ⊤ hgb ENNReal.zero_lt_top).2 (lt_top_iff_ne_top.2 ht)).1 1 0).2.1
    have h2 := (freeLawBelowTorus ε hε g δ⁻¹ ⊤ hgb ENNReal.zero_lt_top {0} 1 (by simp [EmbedsInTorus])).1 2 ![0, 0]
    rw [spinMoment_pair, spinMoment_pair] at h2
    have h3 : pairMoment (cutBoxLaw ε g δ⁻¹ ⊤ {0}) 0 0 ≤ pairMoment (torusCutLawTop 1 ε g δ⁻¹ ⊤ 0) 0 0 := by
      refine h2.trans (le_of_eq ?_)
      congr 1
    have h4 : 0 ≤ g.toReal * ∫ φ, φ 0 ^ 4 ∂torusCutLawTop 1 ε g δ⁻¹ ⊤ 0 := mul_nonneg ENNReal.toReal_nonneg (integral_nonneg fun φ => by positivity)
    have h5 : δ⁻¹ * pairMoment (torusCutLawTop 1 ε g δ⁻¹ ⊤ 0) 0 0 ≤ 1 := by linarith
    rw [inv_mul_le_iff₀ hδ, mul_one] at h5
    exact h3.trans h5

/-- There is a mass with a finite susceptibility. -/
theorem exists_susceptibility_lt_top (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hg : 0 < g) : ∃ lam : ℝ, IsFerroParam g (-lam) ∧ susceptibility ε g lam 0 < ⊤ := by
  classical
  set κ : ℝ≥0∞ := ∑' z : Site, ENNReal.ofReal |cutInteraction ε 0 ⊤ z| with hκ
  have hκt : κ ≠ ⊤ := (Interaction.summable_cutInteraction hε 0 ENNReal.zero_lt_top).abs.tsum_ofReal_ne_top
  have hδ : 0 < (2 * (κ.toReal + 1))⁻¹ := by positivity
  obtain ⟨lam, hgb, hv⟩ := exists_isolated_le hε hg hδ
  refine ⟨lam, hgb, ?_⟩
  have hexit : exitWeight g (-lam) (cutInteraction ε lam ⊤) {0} (fun x => Real.exp (0 * siteNorm x)) < 1 := by
    have h1 : (∑' z : Site, if z ∈ ({0} : Finset Site) then 0 else ENNReal.ofReal (cutInteraction ε lam ⊤ (0 - z)) * ENNReal.ofReal (Real.exp (0 * siteNorm z))) ≤ κ := by
      rw [hκ, ← (Equiv.subLeft (0 : Site)).tsum_eq fun z => ENNReal.ofReal |cutInteraction ε 0 ⊤ z|]
      refine ENNReal.tsum_le_tsum fun z => ?_
      by_cases hz : z = 0
      · simp [hz]
      · have h0 : (0 : Site) - z ≠ 0 := by simpa using hz
        have h2 : cutInteraction ε lam ⊤ (0 - z) = cutInteraction ε 0 ⊤ (0 - z) := by
          rw [cutInteraction, cutInteraction, Interaction.interactionKernel_of_ne h0, Interaction.interactionKernel_of_ne h0]
        simp only [mem_singleton, hz, ite_false, zero_mul, Real.exp_zero, ENNReal.ofReal_one, mul_one, h2]
        exact ENNReal.ofReal_le_ofReal (le_abs_self _)
    rw [exitWeight, sum_singleton]
    refine (mul_le_mul' (ENNReal.ofReal_le_ofReal hv) h1).trans_lt ?_
    nth_rw 2 [← ENNReal.ofReal_toReal hκt]
    rw [← ENNReal.ofReal_mul hδ.le, ENNReal.ofReal_lt_one, inv_mul_lt_iff₀ (by positivity)]
    have := ENNReal.toReal_nonneg (a := κ)
    linarith
  have h := (finiteSetTestCriterion ε hε g lam ⊤ hgb ENNReal.zero_lt_top {0} 0 (mem_singleton_self _) le_rfl hexit).2.1
  rw [← chiTop_top, chiTop_eq_lawSusceptibility]
  simp only [zero_mul, Real.exp_zero, ENNReal.ofReal_one, mul_one] at h
  refine h.trans_lt (ENNReal.mul_lt_top (ENNReal.inv_lt_top.2 (tsub_pos_of_lt ?_)) (ENNReal.sum_lt_top.2 fun _ _ => ENNReal.ofReal_lt_top))
  simpa only [zero_mul, Real.exp_zero] using hexit

/-- `χ(λ) < ∞` for every `λ > λ_c`. -/
theorem susceptibility_lt_top_of_criticalMass_lt (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) {lam : ℝ} (hgb : IsFerroParam g (-lam)) (h : criticalMass ε g < lam) :
    susceptibility ε g lam 0 < ⊤ := by
  obtain ⟨a₀, -, ha₀⟩ := exists_susceptibility_lt_top hε hgb.1
  obtain ⟨a, ha, hal⟩ := exists_lt_of_csInf_lt ⟨a₀, ha₀⟩ h
  have hga : IsFerroParam g (-a) := ⟨hgb.1, fun ht => (hgb.2 ht).trans (neg_lt_neg hal)⟩
  have hle := ((freeLawLimitsMonotone ε hε g a ⊤ hga ENNReal.zero_lt_top).2.2.2.2 ⊤ lam ENNReal.zero_lt_top le_rfl hal.le hgb).1
  rw [chiTop_top, chiTop_top] at hle
  exact hle.trans_lt ha

end Phi44Eps.Proofs.PressureSecond
