module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# First exit

The continuity argument of Steps 1 and 2 in the proof of Theorem 7.8 (`paper/phi44eps.tex`, lines 2257–2271): a function that starts below a level and whose derivative is negative whenever it is at this
level, and was not above it before, stays below the level.
-/

public section

open Filter Set
open scoped Topology

namespace Phi44Eps.Proofs.WeakRegion

/-- A function cannot cross the level `k` upwards if its derivative is negative at every point where it could do so for the first time. -/
theorem le_of_first_exit {f : ℝ → ℝ} {a b k : ℝ} (hc : ContinuousOn f (Icc a b)) (ha : f a ≤ k)
    (h : ∀ x ∈ Ico a b, (∀ t ∈ Icc a x, f t ≤ k) → f x = k → ∃ f' < 0, HasDerivAt f f' x) :
    ∀ x ∈ Icc a b, f x ≤ k := by
  intro x hx
  by_contra hfx
  rw [not_le] at hfx
  let E : Set ℝ := {t | t ∈ Icc a b ∧ k < f t}
  have hxE : x ∈ E := ⟨hx, hfx⟩
  have hne : E.Nonempty := ⟨x, hxE⟩
  have hbdd : BddBelow E := ⟨a, fun t ht => ht.1.1⟩
  set T := sInf E with hT
  have haT : a ≤ T := le_csInf hne fun t ht => ht.1.1
  have hTx : T ≤ x := csInf_le hbdd hxE
  have hTmem : T ∈ Icc a b := ⟨haT, hTx.trans hx.2⟩
  have hbefore : ∀ t ∈ Ico a T, f t ≤ k := fun t ht => by
    by_contra hft
    exact notMem_of_lt_csInf ht.2 hbdd ⟨⟨ht.1, ht.2.le.trans hTmem.2⟩, not_le.1 hft⟩
  have hle : f T ≤ k := by
    rcases haT.eq_or_lt with h1 | h1
    · rwa [← h1]
    · have hcl : T ∈ closure (Ico a T) := by
        rw [closure_Ico h1.ne]
        exact right_mem_Icc.2 haT
      exact ContinuousWithinAt.closure_le hcl
        ((hc T hTmem).mono fun t ht => ⟨ht.1, ht.2.le.trans hTmem.2⟩) continuousWithinAt_const hbefore
  have hge : k ≤ f T :=
    ContinuousWithinAt.closure_le (csInf_mem_closure hne hbdd) continuousWithinAt_const
      ((hc T hTmem).mono fun t ht => ht.1) fun t ht => ht.2.le
  have heq : f T = k := le_antisymm hle hge
  have hTlt : T < b := (hTx.lt_of_ne fun h1 => (hle.trans_lt hfx).ne (congrArg f h1)).trans_le hx.2
  obtain ⟨f', hf', hd⟩ := h T ⟨haT, hTlt⟩ (fun t ht => (ht.2.lt_or_eq).elim (fun h1 => hbefore t ⟨ht.1, h1⟩) fun h1 => h1 ▸ hle) heq
  have hs : ∀ᶠ t in 𝓝[>] T, slope f T t < 0 :=
    ((hasDerivAt_iff_tendsto_slope.1 hd).mono_left (nhdsWithin_mono _ fun t ht => ne_of_gt ht)).eventually (gt_mem_nhds hf')
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hs
  obtain ⟨t, ht, htu⟩ := exists_lt_of_csInf_lt hne (show sInf E < u from hu)
  have hTt : T < t := (csInf_le hbdd ht).lt_of_ne fun h1 => (hle.trans_lt ht.2).ne (congrArg f h1)
  have h2 : slope f T t < 0 := hsub ⟨hTt, htu⟩
  rw [slope_def_field, div_neg_iff] at h2
  rcases h2 with h2 | h2
  · linarith only [h2.2, hTt]
  · linarith only [h2.1, heq, ht.2]

/-- The same with the direction reversed: a bound at the right end holds on the whole interval if the derivative is positive wherever the level is attained. -/
theorem le_of_last_entry {f : ℝ → ℝ} {a b k : ℝ} (hc : ContinuousOn f (Icc a b)) (hb : f b ≤ k)
    (h : ∀ x ∈ Ioc a b, f x = k → ∃ f' > 0, HasDerivAt f f' x) : ∀ x ∈ Icc a b, f x ≤ k := by
  have h1 : ∀ x ∈ Icc (-b) (-a), (fun t => f (-t)) x ≤ k := by
    refine le_of_first_exit (hc.comp continuousOn_neg fun t ht => ⟨by linarith only [ht.2], by linarith only [ht.1]⟩) (by simpa using hb) ?_
    intro x hx _ hfx
    obtain ⟨f', hf', hd⟩ := h (-x) ⟨by linarith only [hx.2], by linarith only [hx.1]⟩ hfx
    refine ⟨-f', neg_neg_of_pos hf', ?_⟩
    exact (hd.comp x (hasDerivAt_neg x)).congr_deriv (mul_neg_one f')
  intro x hx
  simpa using h1 (-x) ⟨neg_le_neg hx.2, neg_le_neg hx.1⟩

end Phi44Eps.Proofs.WeakRegion
