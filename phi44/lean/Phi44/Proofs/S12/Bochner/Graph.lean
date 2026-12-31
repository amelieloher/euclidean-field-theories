module

public import Phi44.Proofs.S12.Bochner.CompactGraph
import Phi44.Proofs.S12.Bochner.Cutoffs
import Phi44.Proofs.S12.OneForm.Pair
import Mathlib.Topology.Sequences

/-! Compactly supported smooth functions approximate the weak generator in graph norm. -/

public section

open MeasureTheory Filter Set
open scoped ENNReal ContDiff Topology

namespace Phi44.Proofs.Bochner

open OneForm

variable {X : Type*} [Fintype X] [DecidableEq X]

private noncomputable def cutGrad (χ : (X → ℝ) → ℝ) (a : (X → ℝ) → ℂ)
    (G : (X → ℝ) → X → ℂ) (z : X → ℝ) (i : X) :=
  χ z • G z i + partialAt χ i z • a z

private noncomputable def cutLap (χ : (X → ℝ) → ℝ) (a k : (X → ℝ) → ℂ)
    (G : (X → ℝ) → X → ℂ) (z : X → ℝ) :=
  χ z • k z + ∑ i, (2 : ℝ) • (partialAt χ i z • G z i) +
    ∑ i, partialAt (partialAt χ i) i z • a z

private noncomputable def cutGen (H χ : (X → ℝ) → ℝ) (a h : (X → ℝ) → ℂ)
    (G : (X → ℝ) → X → ℂ) (z : X → ℝ) :=
  cutLap χ a h G z - ∑ i, partialAt χ i z • (sitePartial i H z • a z)

private theorem cutLap_support {χ : (X → ℝ) → ℝ} (hc : HasCompactSupport χ)
    (a k : (X → ℝ) → ℂ) (G : (X → ℝ) → X → ℂ) : HasCompactSupport (cutLap χ a k G) := by
  have h₁ : HasCompactSupport (fun z => χ z • k z) := hc.smul_right
  have h₂ (i : X) : HasCompactSupport (fun z => partialAt χ i z • G z i) := (compactPartial hc i).smul_right
  have h₂' (i : X) : HasCompactSupport (fun z => (2 : ℝ) • (partialAt χ i z • G z i)) :=
    (h₂ i).smul_left (f := fun _ => (2 : ℝ))
  have h₃ (i : X) : HasCompactSupport (fun z => partialAt (partialAt χ i) i z • a z) :=
    (compactPartial (compactPartial hc i) i).smul_right
  exact (h₁.add (compact_sum Finset.univ fun i _ => h₂' i)).add (compact_sum Finset.univ fun i _ => h₃ i)

private theorem cutGen_eq (H χ : (X → ℝ) → ℝ) (a h : (X → ℝ) → ℂ)
    (G : (X → ℝ) → X → ℂ) :
    cutGen H χ a h G = fun z => cutLap χ a (fun y => h y + drift H G y) G z - drift H (cutGrad χ a G) z := by
  funext z
  have hmul (i : X) :
      sitePartial i H z • (χ z • G z i + partialAt χ i z • a z) =
        χ z • (sitePartial i H z • G z i) + partialAt χ i z • (sitePartial i H z • a z) := by
    simp only [smul_add, smul_smul, mul_comm (sitePartial i H z)]
  simp only [cutGen, cutLap, drift, cutGrad, hmul, Finset.sum_add_distrib, Finset.smul_sum, smul_add]
  abel

private theorem cutGen_memLp {H χ : (X → ℝ) → ℝ} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    {a h : (X → ℝ) → ℂ} {G : (X → ℝ) → X → ℂ} (ha : IsWeakGenerator (gibbsLaw H) a G h)
    (hs : ∀ i, MemLp (fun z => sitePartial i H z • a z) 2 (gibbsLaw H)) :
    MemLp (cutGen H χ a h G) 2 (gibbsLaw H) := by
  have h₁ := compactMultiplierMemLp ha.2.1 hχ.continuous hc
  have h₂ (i : X) := (compactMultiplierMemLp (ha.1.2.1 i) (smoothPartial hχ i).continuous
    (compactPartial hc i)).const_smul (2 : ℝ)
  have h₃ (i : X) := compactMultiplierMemLp ha.1.1 (smoothPartial (smoothPartial hχ i) i).continuous
    (compactPartial (compactPartial hc i) i)
  have h₄ (i : X) := compactMultiplierMemLp (hs i) (smoothPartial hχ i).continuous (compactPartial hc i)
  exact ((h₁.add (memLp_finsetSum Finset.univ fun i _ => h₂ i)).add
    (memLp_finsetSum Finset.univ fun i _ => h₃ i)).sub (memLp_finsetSum Finset.univ fun i _ => h₄ i)

private theorem cutGraph_mem_closure {H χ : (X → ℝ) → ℝ} (hH : ContDiff ℝ ∞ H) (hd : HasGibbsDensity H)
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    {a h : (X → ℝ) → ℂ} {G : (X → ℝ) → X → ℂ} (ha : IsWeakGenerator (gibbsLaw H) a G h)
    (hs : ∀ i, MemLp (fun z => sitePartial i H z • a z) 2 (gibbsLaw H)) :
    let hw := weakGradCutoff hH.continuous hd ha.1 hχ hc
    graph (fun z => χ z • a z) (cutGen H χ a h G) (cutGrad χ a G) hw.1 hw.2.1
      (cutGen_memLp hχ hc ha hs) ∈ closure (smoothGraphSet hH hd) := by
  let μ := gibbsLaw H
  let k := fun z => h z + drift H G z
  have hk : LocallyIntegrable k volume := by
    refine (locallyIntegrableGibbs hH.continuous hd ha.2.1).add
      (locallyIntegrable_finsetSum Finset.univ fun i _ => ?_)
    exact LocallyIntegrable.continuous_smul (smoothPartial hH i).continuous
      (locallyIntegrableGibbs hH.continuous hd (ha.1.2.1 i))
  have hBw : WeakDiv (cutGrad χ a G) (cutLap χ a k G) :=
    weakDiv_cutoff hH.continuous hd ha.1 (weakGenerator_div hH hd ha) hk hχ hc
  have hAc : HasCompactSupport (fun z => χ z • a z) := hc.smul_right
  have hBc (i : X) : HasCompactSupport (fun z => cutGrad χ a G z i) :=
    hc.smul_right.add (compactPartial hc i).smul_right
  have hBm (i : X) : MemLp (fun z => sitePartial i H z • cutGrad χ a G z i) 2 μ := by
    have h₁ : MemLp (fun z => (sitePartial i H z * χ z) • G z i) 2 μ :=
      compactMultiplierMemLp (ha.1.2.1 i) ((smoothPartial hH i).continuous.mul hχ.continuous) hc.mul_left
    have h₂ := compactMultiplierMemLp (hs i) (smoothPartial hχ i).continuous (compactPartial hc i)
    refine (h₁.add h₂).ae_eq (ae_of_all _ fun z => ?_)
    simp only [Pi.add_apply, cutGrad, smul_add, smul_smul, mul_comm (partialAt χ i _)]
  have he := cutGen_eq H χ a h G
  have hRm := cutGen_memLp hχ hc ha hs
  have hKm : MemLp (cutLap χ a k G) 2 μ := by
    have he' : cutLap χ a k G = cutGen H χ a h G + drift H (cutGrad χ a G) := by
      rw [he]
      ext z
      exact (sub_add_cancel _ _).symm
    rw [he']
    exact hRm.add (memLp_finsetSum Finset.univ fun i _ => hBm i)
  have hm : MemLp (fun z => cutLap χ a k G z - drift H (cutGrad χ a G) z) 2 μ := he ▸ hRm
  let hw := weakGradCutoff hH.continuous hd ha.1 hχ hc
  have hg := graph_congr (μ := μ) (ha := hw.1) (hG := hw.2.1) (hh := hRm)
    (ha' := hw.1) (hG' := hw.2.1) (hh' := hm) rfl he rfl
  change graph _ _ _ hw.1 hw.2.1 hRm ∈ closure (smoothGraphSet hH hd)
  rw [hg]
  exact compactGraph_mem_closure hH hd hw hBw hKm hAc hBc (cutLap_support hc a k G) hm

private theorem cutGen_limit {H : (X → ℝ) → ℝ}
    {a h : (X → ℝ) → ℂ} {G : (X → ℝ) → X → ℂ} (ha : IsWeakGenerator (gibbsLaw H) a G h)
    (hs : ∀ i, MemLp (fun z => sitePartial i H z • a z) 2 (gibbsLaw H)) :
    Tendsto (fun n => (cutGen_memLp (fieldCutoff_smooth n) (fieldCutoff_support n) ha hs).toLp
      (cutGen H (fieldCutoff n) a h G)) atTop (𝓝 (ha.2.1.toLp h)) := by
  have ht2 (i : X) : Tendsto (fun n => ((compactMultiplierMemLp (ha.1.2.1 i)
      (smoothPartial (fieldCutoff_smooth n) i).continuous (compactPartial (fieldCutoff_support n) i)).const_smul
        (2 : ℝ)).toLp (fun z => (2 : ℝ) • (partialAt (fieldCutoff n) i z • G z i))) atTop (𝓝 0) := by
    have ht := (fieldCutoff_first_limit (ha.1.2.1 i) i).const_smul (2 : ℝ)
    simp only [← MemLp.toLp_const_smul, smul_zero] at ht
    exact ht
  have h₂ := tendsto_finsetSum Finset.univ (fun i _ => ht2 i)
  have h₃ := tendsto_finsetSum Finset.univ (fun i _ => fieldCutoff_second_limit ha.1.1 i)
  have h₄ := tendsto_finsetSum Finset.univ (fun i _ => fieldCutoff_first_limit (hs i) i)
  have ht := (((fieldCutoff_limit ha.2.1).add h₂).add h₃).sub h₄
  simp only [Finset.sum_const_zero, ← toLp_sum, ← MemLp.toLp_add, ← MemLp.toLp_sub, add_zero, sub_zero] at ht
  exact ht

private theorem weakGraph_mem_closure {H : (X → ℝ) → ℝ} (hH : ContDiff ℝ ∞ H) (hd : HasGibbsDensity H)
    {C : ℝ} (hTrace : ∀ z, (∑ i, sitePartial i (sitePartial i H) z) ≤ C)
    {a h : (X → ℝ) → ℂ} {G : (X → ℝ) → X → ℂ}
    (ha : IsWeakGenerator (gibbsLaw H) a G h) :
    graph a h G ha.1.1 ha.1.2.1 ha.2.1 ∈ closure (smoothGraphSet hH hd) := by
  -- The weighted trace estimate controls the drift in the cutoff error.
  have hs (i : X) : MemLp (fun z => sitePartial i H z • a z) 2 (gibbsLaw H) := by
    refine driftMemLp hH ha.1.1 (weakWeightEstimate hH hd (C := C) ?_ ha.1).1 i
    exact fun z => (hTrace z).trans (le_add_of_nonneg_right
      (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _)))
  let hw := fun n => weakGradCutoff hH.continuous hd ha.1 (fieldCutoff_smooth n) (fieldCutoff_support n)
  have hBt (i : X) : Tendsto (fun n => ((hw n).2.1 i).toLp (fun z => cutGrad (fieldCutoff n) a G z i))
      atTop (𝓝 ((ha.1.2.1 i).toLp (fun z => G z i))) := by
    have hh := (fieldCutoff_limit (ha.1.2.1 i)).add (fieldCutoff_first_limit ha.1.1 i)
    simp only [← MemLp.toLp_add, add_zero] at hh
    exact hh
  exact isClosed_closure.mem_of_tendsto
    (graph_tendsto (fieldCutoff_limit ha.1.1) hBt (cutGen_limit ha hs))
    (Eventually.of_forall fun n => cutGraph_mem_closure hH hd (fieldCutoff_smooth n) (fieldCutoff_support n) ha hs)

/-- Smooth compact approximants to the domain element, with convergence of all the graph components. -/
theorem graph_approximation {H : (X → ℝ) → ℝ} (hH : ContDiff ℝ ∞ H) (hd : HasGibbsDensity H)
    {C : ℝ} (hTrace : ∀ z, (∑ i, sitePartial i (sitePartial i H) z) ≤ C)
    {a h : (X → ℝ) → ℂ} {G : (X → ℝ) → X → ℂ} (ha : IsWeakGenerator (gibbsLaw H) a G h) :
    ∃ (aN : ℕ → (X → ℝ) → ℂ) (hs : ∀ n, ContDiff ℝ ∞ (aN n)) (hc : ∀ n, HasCompactSupport (aN n)),
      Tendsto (fun n => smoothGraph hH hd (aN n) (hs n) (hc n)) atTop
        (𝓝 (graph a h G ha.1.1 ha.1.2.1 ha.2.1)) := by
  obtain ⟨u, hu, ht⟩ := mem_closure_iff_seq_limit.mp (weakGraph_mem_closure hH hd hTrace ha)
  choose aN hs hc he using hu
  exact ⟨aN, hs, hc, ht.congr (fun n => (he n).symm)⟩

end Phi44.Proofs.Bochner
