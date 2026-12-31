module

public import Mathlib.MeasureTheory.Constructions.Projective
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Constructions.ProjectiveFamilyContent
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.OuterMeasure.OfAddContent
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Kolmogorov's extension theorem for real variables

A projective family of probability measures on the finite products `ℝ^J`, `J ⊂ ι` finite, has a projective limit on `ℝ^ι`, for an arbitrary index set `ι`.

Mathlib has the additive content of the family on the cylinders and the extension of a σ-subadditive content. What is left is the continuity at `∅`: if the contents of
decreasing cylinders stay above `ε > 0`, compact sets inside their bases give points in all finite intersections, and the limit of these points along an ultrafilter lies in
every cylinder.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.LinearProcess

variable {ι : Type*}

/-- Cylinders with compact bases have the finite intersection property. -/
private theorem nonempty_iInter_cylinder (I : ℕ → Finset ι) (K : (n : ℕ) → Set (I n → ℝ)) (hK : ∀ n, IsCompact (K n)) (x : ℕ → ι → ℝ)
    (hx : ∀ n, ∀ m ≤ n, (I m).restrict (x n) ∈ K m) : ∃ y : ι → ℝ, ∀ m, (I m).restrict y ∈ K m := by
  let U : Ultrafilter ℕ := hyperfilter ℕ
  have hlim : ∀ m, ∃ z ∈ K m, Tendsto (fun n => (I m).restrict (x n)) U (𝓝 z) := by
    intro m
    have hev : ∀ᶠ n in (U : Filter ℕ), (I m).restrict (x n) ∈ K m :=
      (Nat.hyperfilter_le_atTop : (U : Filter ℕ) ≤ atTop) ((eventually_ge_atTop m).mono fun n hn => hx n m hn)
    obtain ⟨z, hz, hle⟩ := (hK m).ultrafilter_le_nhds (U.map fun n => (I m).restrict (x n)) (le_principal_iff.2 hev)
    exact ⟨z, hz, hle⟩
  choose z hz hzlim using hlim
  refine ⟨fun i => limUnder (U : Filter ℕ) fun n => x n i, fun m => ?_⟩
  convert hz m using 1
  funext i
  exact (tendsto_pi_nhds.1 (hzlim m) i).limUnder_eq

/-- The content of a projective family is continuous at `∅`. -/
private theorem tendsto_content_zero {P : (J : Finset ι) → Measure (J → ℝ)} [∀ J, IsProbabilityMeasure (P J)]
    (hP : IsProjectiveMeasureFamily (α := fun _ : ι => ℝ) P) ⦃s : ℕ → Set (ι → ℝ)⦄ (hs : ∀ n, s n ∈ measurableCylinders fun _ : ι => ℝ) (hanti : Antitone s)
    (hempty : ⋂ n, s n = ∅) : Tendsto (fun n => projectiveFamilyContent hP (s n)) atTop (𝓝 0) := by
  have hmono : Antitone fun n => projectiveFamilyContent hP (s n) := fun m n hmn => projectiveFamilyContent_mono hP (hs n) (hs m) (hanti hmn)
  have ht := tendsto_atTop_iInf hmono
  by_cases h0 : ⨅ n, projectiveFamilyContent hP (s n) = 0
  · rwa [h0] at ht
  exfalso
  obtain ⟨δ, hδ, hsum⟩ := ENNReal.exists_pos_sum_of_countable' h0 ℕ
  choose I S hS hsS using fun n => (mem_measurableCylinders (s n)).1 (hs n)
  choose K hKS hK hKδ using fun n => (hS n).exists_isCompact_sdiff_lt (measure_ne_top (P (I n)) _) (hδ n).ne'
  have hpt : ∀ n, ∃ x : ι → ℝ, ∀ m ≤ n, (I m).restrict x ∈ K m := by
    intro n
    by_contra! hno
    let D : ℕ → Set (ι → ℝ) := fun m => cylinder (I m) (S m \ K m)
    have hD : ∀ m, D m ∈ measurableCylinders fun _ : ι => ℝ := fun m => cylinder_mem_measurableCylinders _ _ ((hS m).diff (hK m).measurableSet)
    have hsub : s n ⊆ ⋃ m ≤ n, D m := by
      intro x hx
      obtain ⟨m, hm, hxm⟩ := hno x
      have hxs : x ∈ s m := hanti hm hx
      rw [hsS m] at hxs
      exact mem_iUnion₂.2 ⟨m, hm, hxs, hxm⟩
    have hU : (⋃ m ≤ n, D m) ∈ measurableCylinders fun _ : ι => ℝ := by
      have := (isSetRing_measurableCylinders (α := fun _ : ι => ℝ)).biUnion_mem (Finset.range (n + 1)) fun m _ => hD m
      simpa only [Finset.mem_range, Nat.lt_succ_iff] using this
    have hle : projectiveFamilyContent hP (s n) ≤ ∑' m, δ m :=
      calc projectiveFamilyContent hP (s n) ≤ projectiveFamilyContent hP (⋃ m ≤ n, D m) := projectiveFamilyContent_mono hP (hs n) hU hsub
        _ ≤ ∑ m ∈ Finset.range (n + 1), projectiveFamilyContent hP (D m) := projectiveFamilyContent_iUnion_le hP hD n
        _ ≤ ∑ m ∈ Finset.range (n + 1), δ m := Finset.sum_le_sum fun m _ => by
            rw [projectiveFamilyContent_cylinder hP ((hS m).diff (hK m).measurableSet)]
            exact (hKδ m).le
        _ ≤ ∑' m, δ m := ENNReal.sum_le_tsum _
    exact absurd ((iInf_le _ n).trans hle) (not_le.2 hsum)
  choose x hx using hpt
  obtain ⟨y, hy⟩ := nonempty_iInter_cylinder I K hK x hx
  have : y ∈ ⋂ n, s n := mem_iInter.2 fun n => by
    rw [hsS n]
    exact hKS n (hy n)
  rw [hempty] at this
  exact this

/-- **Kolmogorov's extension theorem** for real variables and an arbitrary index set. -/
theorem exists_isProjectiveLimit (P : (J : Finset ι) → Measure (J → ℝ)) [∀ J, IsProbabilityMeasure (P J)]
    (hP : IsProjectiveMeasureFamily (α := fun _ : ι => ℝ) P) : ∃ μ : Measure (ι → ℝ), IsProjectiveLimit μ P := by
  have hsub : (projectiveFamilyContent hP).IsSigmaSubadditive :=
    isSigmaSubadditive_of_addContent_iUnion_eq_tsum isSetRing_measurableCylinders
      (addContent_iUnion_eq_sum_of_tendsto_zero isSetRing_measurableCylinders _ (fun _ _ => projectiveFamilyContent_ne_top hP) (tendsto_content_zero hP))
  refine ⟨(projectiveFamilyContent hP).measure isSetSemiring_measurableCylinders generateFrom_measurableCylinders.symm.le hsub, fun J => ?_⟩
  ext S hS
  rw [Measure.map_apply (Finset.measurable_restrict J) hS]
  exact (AddContent.measure_eq _ _ generateFrom_measurableCylinders.symm hsub (cylinder_mem_measurableCylinders J S hS)).trans (projectiveFamilyContent_cylinder hP hS)

end Phi44Eps.Proofs.LinearProcess
