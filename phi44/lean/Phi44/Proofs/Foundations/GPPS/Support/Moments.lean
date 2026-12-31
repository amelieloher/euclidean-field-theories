module

public import Phi44.Statements.Foundations.Fnd.GPPS.Tanglings
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! # Complete-block normalization estimates

GPPS Lemma 3.26 gives the rescaled ratios of block masses. Even moments
have strictly positive limits for the potential at phi44.tex line 2701.
-/

open Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace Phi44.Proofs.GPPSSupport

open GPPS

public theorem evenMoment_pos (h : GPPSBlockMoments.Stmt)
    {g lam : ℝ} (hg : 0 < g) {k : ℕ} (hk : Even k) :
    0 < singleMoment g lam k := by
  obtain ⟨hprob, hint, _⟩ := h g hg lam k
  let : IsProbabilityMeasure (singleLaw g lam) := hprob
  have hnull : singleLaw g lam ({0} : Set ℝ) = 0 := by
    rw [singleLaw, Measure.smul_apply, withDensity_apply _ (measurableSet_singleton _)]
    simp
  have hn : ∀ᵐ x ∂singleLaw g lam, x ≠ 0 := by
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_eq_eq_singleton] using hnull
  have hfull : singleLaw g lam (Function.support (fun x : ℝ => x ^ k)) = 1 := by
    have he : Function.support (fun x : ℝ => x ^ k) =ᵐ[singleLaw g lam] Set.univ :=
      eventuallyEqSet_univ.mpr (hn.mono fun _ hx => pow_ne_zero k hx)
    rw [measure_congr he]
    exact measure_univ
  unfold singleMoment
  rw [integral_pos_iff_support_of_nonneg (fun x => hk.pow_nonneg x) hint, hfull]
  exact zero_lt_one

public theorem spinScale_mul_eq {g : ℝ} (N : ℕ) (hN : 0 < N) :
    spinScale g N * (N : ℝ) = (3 * g) ^ (-(1 / 4) : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) := by
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  unfold spinScale
  rw [mul_assoc, ← Real.rpow_add_one hNr]
  norm_num

/-- Fixed-multiplicity version of Lemma 3.26 with explicit positive bounds. -/
public theorem scaledMass_bounds (h : GPPSBlockMoments.Stmt)
    {g lam : ℝ} (hg : 0 < g) {k : ℕ} (hk : Even k) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      ∀ᶠ N in atTop,
        a ≤ (spinScale g N * N) ^ k *
          (blockMass g lam N (blockMarks N 0 k) / blockMass g lam N ∅).toReal ∧
        (spinScale g N * N) ^ k *
          (blockMass g lam N (blockMarks N 0 k) / blockMass g lam N ∅).toReal ≤ b := by
  have hm := evenMoment_pos h hg hk (lam := lam)
  have ht := (h g hg lam k).2.2.2
  refine ⟨singleMoment g lam k / 2, 2 * singleMoment g lam k, by linarith, by linarith, ?_⟩
  filter_upwards [ht.eventually (Ioo_mem_nhds (show singleMoment g lam k / 2 <
      singleMoment g lam k by linarith) (show singleMoment g lam k <
      2 * singleMoment g lam k by linarith))] with N hN
  exact ⟨hN.1.le, hN.2.le⟩

end Phi44.Proofs.GPPSSupport
