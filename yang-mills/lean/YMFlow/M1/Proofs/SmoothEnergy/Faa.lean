module

public import Mathlib.Analysis.Calculus.ContDiff.FaaDiBruno
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import YMFlow.Lib.Gaussian.Gaussian01

/-!
# SmoothEnergy: the Faà di Bruno formula for `iteratedFDeriv` of a composition at a point

`iteratedFDeriv_comp_eq_sum`: for functions which are `C^n` at the point (resp. at its image), the
`n`-th derivative of `g ∘ f` is the sum over the ordered finpartitions of `Fin n` of the derivatives of
`g` applied to the derivatives of `f` along the parts. `length_eq_atomic`: a finpartition with `n` parts of
`Fin n` is the atomic one.
-/

@[expose] public section

namespace YMFlow.M1.SmoothEnergy

open OrderedFinpartition

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem iteratedFDeriv_comp_eq_sum {f : E → F} {g : F → G} {x : E} {n : ℕ}
    (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g (f x)) (v : Fin n → E) :
    iteratedFDeriv ℝ n (g ∘ f) x v =
      ∑ c : OrderedFinpartition n, iteratedFDeriv ℝ c.length g (f x)
        (c.applyOrderedFinpartition (fun m => iteratedFDeriv ℝ (c.partSize m) f x) v) := by
  obtain ⟨u, hu, hxu, hfu⟩ := (hf.contDiffWithinAt (s := Set.univ)).contDiffOn' le_rfl (by simp)
  obtain ⟨t, ht, hxt, hgt⟩ := (hg.contDiffWithinAt (s := Set.univ)).contDiffOn' le_rfl (by simp)
  simp only [Set.insert_eq_of_mem (Set.mem_univ _), Set.univ_inter] at hfu hgt
  have hcont : ContinuousOn f u := hfu.continuousOn
  set u' := u ∩ f ⁻¹' t with hu'
  have hu'o : IsOpen u' := hcont.isOpen_inter_preimage hu ht
  have hxu' : x ∈ u' := ⟨hxu, hxt⟩
  have hfu' : ContDiffOn ℝ n f u' := hfu.mono Set.inter_subset_left
  have hmaps : Set.MapsTo f u' t := fun y hy => hy.2
  have hF := hfu'.ftaylorSeriesWithin hu'o.uniqueDiffOn
  have hG := hgt.ftaylorSeriesWithin ht.uniqueDiffOn
  have hC := hG.comp hF hmaps
  have key := hC.eq_iteratedFDerivWithin_of_uniqueDiffOn (m := n) le_rfl hu'o.uniqueDiffOn hxu'
  rw [iteratedFDerivWithin_of_isOpen _ hu'o hxu'] at key
  rw [← key]
  simp only [FormalMultilinearSeries.taylorComp, sum_apply,
    FormalMultilinearSeries.compAlongOrderedFinpartition_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  have h1 : ftaylorSeriesWithin ℝ g t (f x) c.length = iteratedFDeriv ℝ c.length g (f x) := by
    rw [ftaylorSeriesWithin, iteratedFDerivWithin_of_isOpen _ ht (hmaps hxu')]
  have h2 : ∀ m, ftaylorSeriesWithin ℝ f u' x (c.partSize m) =
      iteratedFDeriv ℝ (c.partSize m) f x := fun m => by
    rw [ftaylorSeriesWithin, iteratedFDerivWithin_of_isOpen _ hu'o hxu']
  rw [h1]
  simp only [h2]

theorem length_eq_atomic {n : ℕ} (c : OrderedFinpartition n) (h : c.length = n) :
    c = atomic n := by
  have hps := Lib.Gaussian.partSize_eq_one c h
  obtain ⟨len, ps, ppos, emb, hmono, hpm, hdisj, hcov⟩ := c
  simp only at h
  subst h
  have hps' : ps = fun _ => 1 := funext hps
  subst hps'
  have hsm : StrictMono (fun m : Fin len => emb m ⟨0, Nat.zero_lt_one⟩) := by
    simpa using hpm
  have hid : ∀ m : Fin len, emb m ⟨0, Nat.zero_lt_one⟩ = m := fun m =>
    le_antisymm (hsm.le_id m) (hsm.id_le m)
  have hemb : emb = fun m _ => m := by
    funext m a
    have h1 : a = ⟨0, Nat.zero_lt_one⟩ := Subsingleton.elim _ _
    subst h1
    exact hid m
  subst hemb
  rfl

end YMFlow.M1.SmoothEnergy
