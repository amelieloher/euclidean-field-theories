module

public import KPZ.Statements.Transform
import KPZ.Proofs.Foundations.Weight.Profile
import KPZ.Proofs.Foundations.Weight.Lattice
import KPZ.Proofs.Foundations.Maps.SpaceTimeMaps
import KPZ.Proofs.Foundations.Profile.Continuity
import KPZ.Proofs.Foundations.Profile.Covariance

/-!
# Translating the frozen bridge profiles

In the change of variables in Step 3 of the proof of Lemma 8.2, each time cell has
a constant spatial translation. The shift of space-time is measurable even
where the cell values jump.
-/

open MeasureTheory
open scoped ENNReal

namespace KPZ.TailsHeight

noncomputable section

/-- The profile of the path frozen at the position specified on each cell. -/
@[expose] public def frozenProfile {ι : Type*} [Fintype ι] (η : Mollifier) (d v : ℝ)
    (l : ℝ≥0∞) (J : ι → Set ℝ) (u : ι → Plane) : NoiseSpace l :=
  ∑ i, pathProfile η d v l (J i) (ContinuousMap.const ℝ (u i))

/-- The frozen profile is continuous in the vector of positions. -/
public theorem continuous_frozenProfile {ι : Type*} [Fintype ι] (η : Mollifier) {d v : ℝ}
    {l : ℝ≥0∞} (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l)
    {J : ι → Set ℝ} (hJ : ∀ i, MeasurableSet (J i)) (hfin : ∀ i, volume (J i) < ⊤) :
    Continuous (frozenProfile η d v l J) := by
  unfold frozenProfile
  apply continuous_finsetSum
  intro i _
  exact (Foundations.Profile.continuous_profile η hd hv hl (hJ i) (hfin i)).comp
    ((ContinuousMap.continuous_const' (X := ℝ)).comp (continuous_apply i))

private theorem ae_coe_sum {ι : Type*} {l : ℝ≥0∞} (s : Finset ι) (f : ι → NoiseSpace l) :
    (⇑(∑ i ∈ s, f i) : ℝ × Plane → ℝ) =ᵐ[spaceTimeMeasure l] fun p => ∑ i ∈ s, f i p := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty, Pi.zero_def] using (Lp.coeFn_zero (E := ℝ) (p := 2)
      (μ := spaceTimeMeasure l))
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    filter_upwards [Lp.coeFn_add (f i) (∑ j ∈ s, f j), ih] with p hp hq
    rw [hp, Pi.add_apply, hq]

private theorem ae_frozenProfile {ι : Type*} [Fintype ι] {η : Mollifier} {d v : ℝ}
    {l : ℝ≥0∞} (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l)
    {J : ι → Set ℝ} (hJ : ∀ i, MeasurableSet (J i)) (hfin : ∀ i, volume (J i) < ⊤)
    (u : ι → Plane) :
    (frozenProfile η d v l J u : ℝ × Plane → ℝ) =ᵐ[spaceTimeMeasure l]
      fun p => ∑ i, pathProfileFun η d v l (J i) (ContinuousMap.const ℝ (u i)) p := by
  have hc := ae_all_iff.2 fun i =>
    Foundations.Profile.ae_profile_eq η hd hv hl (hJ i) (hfin i) (ContinuousMap.const ℝ (u i))
  filter_upwards [ae_coe_sum Finset.univ
    (fun i => pathProfile η d v l (J i) (ContinuousMap.const ℝ (u i))), hc] with p hp hq
  rw [frozenProfile, hp]
  exact Finset.sum_congr rfl fun i _ => hq i

/-- Pulling back a shifted frozen profile translates its cell positions back. -/
public theorem frozenProfile_pullback {ι : Type*} [Fintype ι] (η : Mollifier) {d v : ℝ}
    {l : ℝ≥0∞} (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l)
    {J : ι → Set ℝ} (hJ : ∀ i, MeasurableSet (J i)) (hfin : ∀ i, volume (J i) < ⊤)
    (a u : ι → Plane) (g : ℝ → Plane) (hg : Measurable g)
    (ha : ∀ i r, r ∈ J i → g r = a i) :
    noisePullback l l (spaceTimeShift l 0 g) 1
      (frozenProfile η d v l J (a + u)) = frozenProfile η d v l J u := by
  obtain ⟨hm, hmap⟩ := (spaceTimeMaps l hl).1 0 g hg
  refine WeightAux.noisePullback_eq_of_ae hm (k := 1) (by rw [hmap, one_smul]) _ _ _
    (ae_frozenProfile hd hv hl hJ hfin (a + u)) ?_
  refine Filter.EventuallyEq.trans (Filter.Eventually.of_forall ?_) (ae_frozenProfile hd hv hl hJ hfin u).symm
  rintro ⟨r, z⟩
  simp only [one_mul, spaceTimeShift, add_zero]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hr : r ∈ J i
  · have key : a i + u i - torusRep l (z + g r) =
        (u i - z) + -(torusRep l (z + g r) - (z + g r)) := by
      conv_lhs => rw [← ha i r hr]
      abel
    simp only [pathProfileFun, ContinuousMap.const_apply, Pi.add_apply, key]
    rw [WeightAux.periodize_add_lattice _ _ _
      (WeightAux.neg_mem_lattice (WeightAux.torusRep_sub_mem _ _))]
  · simp [pathProfileFun, hr]

end

end KPZ.TailsHeight
