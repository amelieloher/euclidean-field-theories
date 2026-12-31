module

public import Phi44Eps.Proofs.S9.LatticeChain.LatticeKernel
public import Phi44Eps.Proofs.S9.LatticeChain.Truncation
public import Phi44Eps.Defs.S9.Chain
public import Phi44Eps.Defs.S5.Moments
import Phi44Eps.Proofs.S5.FreeInequalities.Inequalities
import Phi44Eps.Proofs.S5.GrowingSource.LocalFunctions
import Phi44Eps.Proofs.S5.GrowingSource.Main
import Phi44Eps.Proofs.S5.Interaction.Kernel
import Phi44Eps.Proofs.S5.Interaction.Monotone
import Phi44Eps.Proofs.S5.Limits.Monotone
import Phi44Eps.Proofs.S5.Sources.Decay
import Phi44Eps.Proofs.S5.Sources.KernelMoments
import Phi44Eps.Proofs.S5.Threshold.Cutoff
import Phi44Eps.Proofs.S5.Threshold.Divergence

/-!
# The kernels and the laws of the chain in infinite volume: inputs

Paper `paper/phi44eps.tex`, line 2999. The kernels `D_r` are nonnegative, summable and decreasing in `r`; for `λ ≥ λ_c` the susceptibility `χ_r` is finite, so the free state `E_{r,k}`
exists for every source `k` of linear growth; the moments of the free state are bounded uniformly in the site.
-/

public section

open MeasureTheory Finset Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.LatticeChain

variable {ε lam r s : ℝ} {g : ℝ≥0∞} {b : ℝ} {J : Site → ℝ}

private theorem cutKernelTop_ofReal (ε : ℝ) (hr : 0 < r) : cutKernelTop ε (ENNReal.ofReal r) = cutKernel ε r := by
  simp [cutKernelTop, ENNReal.toReal_ofReal hr.le]

theorem cutKernel_nonneg (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hr : 0 < r) (x : Site) : 0 ≤ cutKernel ε r x := by
  rw [← cutKernelTop_ofReal ε hr]
  exact Interaction.cutKernelTop_nonneg hε (ENNReal.ofReal_pos.2 hr) x

theorem summable_cutKernel (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hr : 0 < r) : Summable (cutKernel ε r) := by
  rw [← cutKernelTop_ofReal ε hr]
  exact Interaction.summable_cutKernelTop hε (ENNReal.ofReal_pos.2 hr)

theorem cutKernel_le (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hs : 0 < s) (hsr : s ≤ r) (x : Site) : cutKernel ε r x ≤ cutKernel ε s x := by
  rcases hsr.eq_or_lt with rfl | h
  · exact le_rfl
  · rw [← cutKernelTop_ofReal ε hs, ← cutKernelTop_ofReal ε (hs.trans h)]
    exact (Interaction.cutKernelTop_lt hε (ENNReal.ofReal_pos.2 hs) ((ENNReal.ofReal_lt_ofReal_iff (hs.trans h)).2 h) x).le

/-- `χ_r < ∞` for `λ ≥ λ_c` (line 1105). -/
theorem cutSusceptibility_lt_top (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) (hlam : criticalMass ε g ≤ lam) (hr : 0 < r) :
    cutSusceptibility ε g lam r < ⊤ := by
  have hr' : 0 < ENNReal.ofReal r := ENNReal.ofReal_pos.2 hr
  have h1 := (susceptibilityThresholdCutoff ε hε g hgb.1 r hr).1
  have h2 := ((freeLawLimitsMonotone ε hε g _ _ (susceptibilityThresholdDivergence ε hε g hgb.1).1 hr').2.2.2.2 _ lam hr' le_rfl hlam hgb).1
  rw [chiTop_ofReal ε g _ hr, chiTop_ofReal ε g _ hr] at h2
  exact h2.trans_lt h1

theorem isInteractionKernel_free (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (lam : ℝ) : IsInteractionKernel (interactionKernel ε lam (cutKernelTop ε ⊤)) :=
  Sources.isInteractionKernel_cut hε lam ENNReal.zero_lt_top

theorem isInteractionKernel_cut (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (lam : ℝ) (hr : 0 < r) : IsInteractionKernel (interactionKernel ε lam (cutKernel ε r)) := by
  rw [← cutKernelTop_ofReal ε hr]
  exact Sources.isInteractionKernel_cut hε lam (ENNReal.ofReal_pos.2 hr)

theorem interactionKernel_free_sub (ε lam r : ℝ) : interactionKernel ε lam (cutKernelTop ε ⊤) - cutKernel ε r = interactionKernel ε lam (cutKernel ε r) := by
  funext x
  simp only [Pi.sub_apply, interactionKernel, cutKernelTop, ite_true, Pi.zero_apply]
  ring

/-- `E_{r,k}` exists for sources of linear growth. -/
theorem latticeLawExists_of_mem (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) (hlam : criticalMass ε g ≤ lam) (hr : 0 < r) {k : Field}
    (hk : k ∈ linearSources) : LatticeLawExists ε g lam (cutKernel ε r) k := by
  obtain ⟨a, ha⟩ := hk
  exact (freeStateGrowingSource ε g lam r hε.1 hε.2 hgb.1 (fun ht => neg_pos.1 (hgb.2 ht)) hr (cutSusceptibility_lt_top hε hgb hlam hr) k ⟨a, 1, ha⟩).2.1

/-- The influence of the source is summable. -/
theorem tsum_pairMoment_ne_top (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) (hlam : criticalMass ε g ≤ lam) (hr : 0 < r) (x : Site) :
    ∑' w, ENNReal.ofReal (pairMoment (freeState g (-lam) (interactionKernel ε lam (cutKernel ε r)) 0) x w) ≠ ⊤ := by
  have h1 (w : Site) := Sources.pairMoment_freeState_eq hgb (isInteractionKernel_cut hε lam hr) x w
  simp only [h1]
  have h2 := (Equiv.subRight x).tsum_eq fun w => ENNReal.ofReal (twoPoint (freeState g (-lam) (interactionKernel ε lam (cutKernel ε r)) 0) w)
  simp only [Equiv.subRight_apply] at h2
  rw [h2]
  exact (cutSusceptibility_lt_top hε hgb hlam hr).ne

theorem cutTo_mem_linearSources (C : Finset Site) (k : Field) : cutTo C k ∈ linearSources := by
  refine ⟨∑ w ∈ C, |k w|, fun x => ?_⟩
  have h0 : 0 ≤ ∑ w ∈ C, |k w| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h1 : 1 ≤ 1 + siteNorm x := le_add_of_nonneg_right (norm_nonneg _)
  have h2 : |cutTo C k x| ≤ ∑ w ∈ C, |k w| := by
    by_cases hx : x ∈ C
    · simpa [cutTo, hx] using Finset.single_le_sum (f := fun w => |k w|) (fun _ _ => abs_nonneg _) hx
    · simpa [cutTo, hx] using h0
  rw [pow_one]
  exact h2.trans (le_mul_of_one_le_right h0 h1)

/-- The sixth moment of the free state, by the Gaussian bounds (line 787). -/
theorem lintegral_pow_six_le (hgb : IsFerroParam g b) (hJ : IsInteractionKernel J) (y : Site) :
    ∫⁻ φ, ENNReal.ofReal |φ y| ^ 6 ∂freeState g b J 0 ≤ ENNReal.ofReal (15 * twoPoint (freeState g b J 0) 0 ^ 3) := by
  have hC := freeStateInequalities g b J hgb hJ
  have h1 := (hC.2.gaussian {y} fun _ => 1).1 3 (by norm_num)
  have h2 : absQuadratic (freeState g b J 0) {y} (fun _ => 1) = twoPoint (freeState g b J 0) 0 := by
    simp [absQuadratic, Sources.pairMoment_freeState_eq hgb hJ]
  have h3 (φ : Field) : linearSum {y} (fun _ => 1) φ ^ (2 * 3) = |φ y| ^ 6 := by
    rw [linearSum, Finset.sum_singleton, one_mul, (by decide : Even 6).pow_abs]
  have h4 : ((2 * 3 - 1).doubleFactorial : ℝ) = 15 := by norm_num [Nat.doubleFactorial]
  simp only [h2, h3, h4] at h1
  have h5 : HasExpMoments (freeState g b J 0) := hC.2.expMoments
  have hi : Integrable (fun φ : Field => |φ y| ^ 6) (freeState g b J 0) := by
    have h6 := ((GrowingSource.isLocal_apply y).mul ((GrowingSource.isLocal_apply y).mul ((GrowingSource.isLocal_apply y).mul ((GrowingSource.isLocal_apply y).mul
      ((GrowingSource.isLocal_apply y).mul (GrowingSource.isLocal_apply y)))))).integrable h5
    refine h6.congr (.of_forall fun φ => ?_)
    simp only [(by decide : Even 6).pow_abs]
    ring
  simp only [← ENNReal.ofReal_pow (abs_nonneg _)]
  rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun φ => by positivity)]
  exact ENNReal.ofReal_le_ofReal h1

end Phi44Eps.Proofs.LatticeChain
