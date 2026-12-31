module

public import Phi44.Defs.S12.WeakCalculus
public import Phi44.Defs.S7b.HelfferSjostrand
public import Mathlib.MeasureTheory.Function.L2Space
import Phi44.Proofs.S12.OneForm.WeightedApproximation
import Phi44.Proofs.S12.OneForm.Convolution
import Mathlib.Order.Filter.Finite

/-!
# Smooth approximation for the tests of Step 2

One can first approximate each component of the weak gradient by
smooth functions in the form norm. The truncation at line 5258
can then be carried out with a smooth cutoff in the range of the test.
-/

open Filter MeasureTheory
open scoped Topology ContDiff

namespace Phi44.Proofs.TwoGrad

open OneForm

variable {X : Type*} [Fintype X] [DecidableEq X]

private theorem compact_smooth_test {H : (X → ℝ) → ℝ} (hH : Continuous H) (hD : HasGibbsDensity H)
    {v : (X → ℝ) → ℂ} {V : (X → ℝ) → X → ℂ} (hv : IsWeakGrad (gibbsLaw H) v V)
    (hvc : HasCompactSupport v) (hVc : ∀ i, HasCompactSupport (fun x => V x i))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (f : (X → ℝ) → ℂ) (_ : ContDiff ℝ ∞ f) (_ : HasCompactSupport f)
      (hf : MemLp f 2 (gibbsLaw H))
      (hG : ∀ i, MemLp (fun x => partialAt f i x) 2 (gibbsLaw H)),
      dist (hf.toLp f) (hv.1.toLp v) < ε ∧
        ∀ i, dist ((hG i).toLp _) ((hv.2.1 i).toLp _) < ε := by
  let ρ := fun n => (mollifier n).normed (volume : Measure (X → ℝ))
  have hvV := gibbsMemLpCompact hH hD hv.1 hvc
  have hVV (i : X) := gibbsMemLpCompact hH hD (hv.2.1 i) (hVc i)
  obtain ⟨hf, _, ht⟩ := compactMollifyLimit (p := fun _ => 1) hH hD continuous_const hvV hvc
  simp only [one_smul] at hf ht
  have hgrad (i : X) : ∃ hf : ∀ n, MemLp (mollify (ρ n) (fun x => V x i)) 2 (gibbsLaw H),
      Tendsto (fun n => (hf n).toLp _) atTop (𝓝 ((hv.2.1 i).toLp _)) := by
    obtain ⟨h, _, ht⟩ := compactMollifyLimit (p := fun _ => 1) hH hD continuous_const (hVV i) (hVc i)
    simp only [one_smul] at h ht
    exact ⟨h, ht⟩
  choose hG hGt using hgrad
  have hEv := (Metric.tendsto_nhds.mp ht ε hε).and
    (Filter.eventually_all.mpr fun i => Metric.tendsto_nhds.mp (hGt i) ε hε)
  obtain ⟨n, hn, hgradn⟩ := hEv.exists
  have hρs : ContDiff ℝ ∞ (ρ n) := (mollifier n).contDiff_normed
  have hρc : HasCompactSupport (ρ n) := (mollifier n).hasCompactSupport_normed
  have he (i : X) : (fun x => partialAt (mollify (ρ n) v) i x) =
      mollify (ρ n) (fun x => V x i) :=
    funext fun x => mollifyPartial hρs hρc (hvV.locallyIntegrable (by norm_num)) hv i x
  refine ⟨mollify (ρ n) v, mollifySmooth hρs hρc (hvV.locallyIntegrable (by norm_num)),
    mollifyCompact hρc hvc, hf n, fun i => (he i).symm ▸ hG i n, hn, ?_⟩
  intro i
  simp only [he]
  exact hgradn i

/-- Smooth compactly supported approximants for a function and all of
its weak partial derivatives in the level law. -/
public theorem weakGrad_smooth_test {H : (X → ℝ) → ℝ} (hH : Continuous H) (hD : HasGibbsDensity H)
    {v : (X → ℝ) → ℂ} {V : (X → ℝ) → X → ℂ} (hv : IsWeakGrad (gibbsLaw H) v V)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (f : (X → ℝ) → ℂ) (_ : ContDiff ℝ ∞ f) (_ : HasCompactSupport f)
      (hf : MemLp f 2 (gibbsLaw H))
      (hG : ∀ i, MemLp (fun x => partialAt f i x) 2 (gibbsLaw H)),
      dist (hf.toLp f) (hv.1.toLp v) < ε ∧
        ∀ i, dist ((hG i).toLp _) ((hv.2.1 i).toLp _) < ε := by
  let a (n : ℕ) (x : X → ℝ) := cutoff n x • v x
  let A (n : ℕ) (x : X → ℝ) (i : X) :=
    cutoff n x • V x i + partialAt (cutoff n) i x • v x
  have ha (n : ℕ) : IsWeakGrad (gibbsLaw H) (a n) (A n) :=
    weakGradCutoff hH hD hv (cutoffSmooth n) (cutoffCompact n)
  have ht : Tendsto (fun n => (ha n).1.toLp (a n)) atTop (𝓝 (hv.1.toLp v)) :=
    cutoffL2 hv.1
  have hAt (i : X) : Tendsto (fun n => ((ha n).2.1 i).toLp (fun x => A n x i)) atTop
      (𝓝 ((hv.2.1 i).toLp (fun x => V x i))) := by
    have ht' := (cutoffL2 (hv.2.1 i)).add (cutoffDerivativeL2 hv.1 i)
    simp only [← MemLp.toLp_add, add_zero] at ht'
    exact ht'
  have hε₂ : 0 < ε / 2 := by positivity
  obtain ⟨n, hn, hAn⟩ := ((Metric.tendsto_nhds.mp ht _ hε₂).and
    (Filter.eventually_all.mpr fun i => Metric.tendsto_nhds.mp (hAt i) _ hε₂)).exists
  have hac : HasCompactSupport (a n) := (cutoffCompact n).smul_right
  have hAc (i : X) : HasCompactSupport (fun x => A n x i) :=
    (cutoffCompact n).smul_right.add (compactPartial (cutoffCompact n) i).smul_right
  obtain ⟨f, hfs, hfc, hf, hG, hclose, hcloseG⟩ :=
    compact_smooth_test hH hD (ha n) hac hAc hε₂
  refine ⟨f, hfs, hfc, hf, hG, ?_, fun i => ?_⟩
  · have h := dist_triangle (hf.toLp f) ((ha n).1.toLp (a n)) (hv.1.toLp v)
    linarith only [h, hclose, hn]
  · have h := dist_triangle ((hG i).toLp _) (((ha n).2.1 i).toLp _) ((hv.2.1 i).toLp _)
    linarith only [h, hcloseG i, hAn i]

end Phi44.Proofs.TwoGrad
