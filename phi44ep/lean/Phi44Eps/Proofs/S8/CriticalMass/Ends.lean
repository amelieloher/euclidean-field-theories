module

public import Phi44Eps.Statements.S7.WeakStatements
import Phi44Eps.Proofs.Foundations.Periodisation.RowSums
import Phi44Eps.Proofs.S5.FiniteSet.Criterion
import Phi44Eps.Proofs.S5.FreeLaws.SecondMoment
import Phi44Eps.Proofs.S5.FreeState.Main
import Phi44Eps.Proofs.S5.Limits.Rows
import Phi44Eps.Proofs.S5.Sources.Decay
import Phi44Eps.Proofs.S5.Threshold.Isolated
import Phi44Eps.Proofs.S7.Mass.Proof

/-!
# Small and large susceptibilities

Paper `paper/phi44eps.tex`, lines 2453–2455. There are masses with `χ` as small as we like: `χ(λ) ≤ 1/λ` for `g < ∞`, and Lemma 5.7(i) with `Λ = {0}` for the Ising model with small `b`. There are masses with `χ_R` as large as we like:
`χ_R ≥ G_R(0)`, which is `b` in the Ising model; for `g < ∞` a bound of `G_R(0)` for all masses contradicts (e.flow.mass).
-/

public section

open Finset MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.CriticalMassFlow

variable {ε : ℝ} {g : ℝ≥0∞} {lam R : ℝ}

/-- `G_R(0) = b` in the Ising model. -/
private theorem twoPoint_ising (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hlam : lam < 0) {S : ℝ≥0∞} (hS : 0 < S) : twoPoint (cutLawTop ε ⊤ lam S 0) 0 = -lam := by
  have hgb : IsFerroParam ⊤ (-lam) := ⟨ENNReal.zero_lt_top, fun _ => neg_pos.2 hlam⟩
  have hP : IsProbabilityMeasure (cutLawTop ε ⊤ lam S 0) := (freeStateLimit ⊤ _ _ hgb (Limits.isInteractionKernel_cutInteraction hε lam hS)).2.1.1
  have hae := ((secondMomentBound ε hε ⊤ lam S hgb hS).1 rfl).2
  calc twoPoint (cutLawTop ε ⊤ lam S 0) 0 = ∫ _, -lam ∂cutLawTop ε ⊤ lam S 0 := integral_congr_ae (hae.mono fun φ hφ => (pow_two (φ 0)).symm.trans (hφ 0))
    _ = -lam := by simp

/-- In the Ising model `χ ≤ 2b` for small `b` (e.ferro.test for the one-point set). -/
private theorem susceptibility_ising_le (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hlam : lam < 0) (hsmall : -lam * |kineticKernel ε 0| ≤ 1 / 2) :
    susceptibility ε ⊤ lam 0 ≤ 2 * ENNReal.ofReal (-lam) := by
  have hgb : IsFerroParam ⊤ (-lam) := ⟨ENNReal.zero_lt_top, fun _ => neg_pos.2 hlam⟩
  have hJ := Limits.isInteractionKernel_cutInteraction hε lam ENNReal.zero_lt_top
  have hv : twoPoint (cutBoxLaw ε ⊤ lam ⊤ {0}) 0 ≤ -lam :=
    (Sources.pairMoment_boxLaw_le hgb hJ {0} 0 0).trans_eq (twoPoint_ising hε hlam ENNReal.zero_lt_top)
  have hexc : Limits.excess (cutInteraction ε lam ⊤) {0} 0 ≤ |kineticKernel ε 0| := by
    refine (Limits.excess_le hJ {0} 0).trans ?_
    have h1 : HasSum (cutInteraction ε lam ⊤) (-lam) := by
      have h2 := ((kernelRowSums ε hε).1.add (hasSum_ite_eq (0 : Site) lam)).neg
      rw [zero_add] at h2
      refine h2.congr_fun fun z => ?_
      simp [cutInteraction, interactionKernel, cutKernelTop]
    rw [h1.tsum_eq, Threshold.cutInteraction_top_zero]
    linarith [le_abs_self (kineticKernel ε 0)]
  have hρ : exitWeight ⊤ (-lam) (cutInteraction ε lam ⊤) {0} (fun x => Real.exp (0 * siteNorm x)) ≤ 2⁻¹ := by
    rw [Limits.exitWeight_eq hJ, sum_singleton]
    refine (mul_le_mul' (ENNReal.ofReal_le_ofReal hv) (ENNReal.ofReal_le_ofReal hexc)).trans ?_
    rw [← ENNReal.ofReal_mul (neg_pos.2 hlam).le]
    refine (ENNReal.ofReal_le_ofReal hsmall).trans_eq ?_
    rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  have hhalf : (2 : ℝ≥0∞)⁻¹ < 1 := ENNReal.inv_lt_one.2 ENNReal.one_lt_two
  have h := (finiteSetTestCriterion ε hε ⊤ lam ⊤ hgb ENNReal.zero_lt_top {0} 0 (mem_singleton_self _) le_rfl (hρ.trans_lt hhalf)).2.1
  rw [← chiTop_top, chiTop_eq_lawSusceptibility]
  simp only [zero_mul, Real.exp_zero, ENNReal.ofReal_one, mul_one, sum_singleton] at h hρ
  refine h.trans (mul_le_mul' ?_ (ENNReal.ofReal_le_ofReal hv))
  rw [ENNReal.inv_le_iff_inv_le, ← ENNReal.one_sub_inv_two]
  exact tsub_le_tsub_left hρ 1

/-- There is a mass with a small susceptibility. -/
theorem exists_susceptibility_le (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hg : 0 < g) {η : ℝ} (hη : 0 < η) :
    ∃ lam : ℝ, IsFerroParam g (-lam) ∧ susceptibility ε g lam 0 ≤ ENNReal.ofReal η := by
  by_cases ht : g = ⊤
  · subst ht
    set b := min (η / 2) (1 / (2 * (|kineticKernel ε 0| + 1))) with hb
    have hA := abs_nonneg (kineticKernel ε 0)
    have hb0 : 0 < b := lt_min (by positivity) (by positivity)
    refine ⟨-b, ⟨hg, fun _ => by linarith⟩, (susceptibility_ising_le hε (by linarith) ?_).trans ?_⟩
    · rw [neg_neg]
      refine (mul_le_mul_of_nonneg_right (min_le_right _ _) hA).trans ?_
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
      linarith
    · rw [neg_neg, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two]
      exact ENNReal.ofReal_le_ofReal (by linarith [min_le_left (η / 2) (1 / (2 * (|kineticKernel ε 0| + 1)))])
  · refine ⟨η⁻¹, ⟨hg, fun h => absurd h ht⟩, (Threshold.susceptibility_le_inv hε hg (lt_top_iff_ne_top.2 ht) (inv_pos.2 hη)).trans_eq ?_⟩
    rw [one_div, inv_inv]

private theorem twoPoint_le_chi (ε : ℝ) (g : ℝ≥0∞) (lam R : ℝ) : ENNReal.ofReal (twoPoint (cutLaw ε g lam R 0) 0) ≤ cutSusceptibility ε g lam R :=
  ENNReal.le_tsum (f := fun x : Site => ENNReal.ofReal (twoPoint (cutLaw ε g lam R 0) x)) 0

/-- There is a mass with a large `χ_R`. -/
theorem exists_le_chi (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 10) (hg : 0 < g) (hR : 0 < R) {M : ℝ} (hM : 0 < M) :
    ∃ lam : ℝ, IsFerroParam g (-lam) ∧ ENNReal.ofReal M ≤ cutSusceptibility ε g lam R := by
  have hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5) := ⟨h0, h1.trans (by norm_num)⟩
  by_cases ht : g = ⊤
  · subst ht
    refine ⟨-M, ⟨hg, fun _ => by linarith⟩, le_of_eq_of_le ?_ (twoPoint_le_chi ε ⊤ (-M) R)⟩
    rw [← cutLawTop_ofReal ε ⊤ (-M) hR, twoPoint_ising hε (neg_neg_of_pos hM) (ENNReal.ofReal_pos.2 hR), neg_neg]
  · by_contra! hn
    set lam : ℝ := -(cutMass ε R + 3 * g.toReal * M) with hlam
    have hgb : IsFerroParam g (-lam) := ⟨hg, fun h => absurd h ht⟩
    have hχ := hn lam hgb
    obtain ⟨-, hpos, -, h2⟩ := massComparison ε g lam R ⟨h0, h1, hgb⟩ (lt_top_iff_ne_top.2 ht) hR (hχ.trans ENNReal.ofReal_lt_top)
    have h3 : twoPoint (cutLaw ε g lam R 0) 0 ≤ M := (ENNReal.ofReal_le_ofReal_iff hM.le).1 ((twoPoint_le_chi ε g lam R).trans hχ.le)
    have h4 := mul_le_mul_of_nonneg_left h3 (mul_nonneg zero_le_three (ENNReal.toReal_nonneg (a := g)))
    have h5 : 0 < 1 / cutChi ε g lam R := one_div_pos.2 hpos
    linarith

end Phi44Eps.Proofs.CriticalMassFlow
