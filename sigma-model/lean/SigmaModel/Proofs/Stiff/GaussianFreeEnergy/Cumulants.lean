module

public import SigmaModel.Statements.Bg.Gauss2.Basic
public import SigmaModel.Defs.Euclid.Basic
public import SigmaModel.Proofs.Euclid.Cumulants.FiniteMomentCumulants
import SigmaModel.Proofs.Bg.Gauss2.Cumulants.PartitionMoments
import Mathlib.Data.Finset.Grade
import Mathlib.Tactic.Ring

/-!
# Cumulants of one, two and many variables, for `GaussianFreeEnergy` (P2:L2714–2735)

Invariance under constant shifts, the values for one and two variables, and the resummation of
the partitions into two blocks.
-/

public section

open Finset MeasureTheory
open scoped ENNReal NNReal

namespace SigmaModel.GaussianFreeEnergy

variable {Ω J : Type*} [MeasurableSpace Ω] [Fintype J] [DecidableEq J]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
private theorem jointCumulant_eq_subset (f : J → Ω → ℝ) :
    Bg.jointCumulant μ f =
      Bg.Cumulants.subsetCumulant (fun B => ∫ x, ∏ j ∈ B, f j x ∂μ) univ := by
  unfold Bg.jointCumulant Bg.Cumulants.subsetCumulant
  rfl

omit [IsProbabilityMeasure μ] in
theorem cumulant_one (f : J → Ω → ℝ) (a : J) (h : univ = ({a} : Finset J)) :
    Bg.jointCumulant μ f = ∫ x, f a x ∂μ := by
  rw [jointCumulant_eq_subset, h, Bg.Cumulants.subsetCumulant_singleton]
  simp

private theorem subset_zero {I : Type*} [DecidableEq I] {s : Finset I} {a : I} (ha : a ∉ s)
    (hs : s.Nonempty) (M : Finset I → ℝ)
    (hM : ∀ B, a ∉ B → M (insert a B) = M {a} * M B) :
    Bg.Cumulants.subsetCumulant M (insert a s) = 0 := by
  unfold Bg.Cumulants.subsetCumulant
  rw [Bg.Cumulants.partitionSum_insert ha hs]
  refine sum_eq_zero fun P _ => ?_
  refine mul_eq_zero_of_right _ (sum_eq_zero fun B hB => mul_eq_zero_of_left ?_ _)
  rw [hM B (fun h => ha (P.le hB h)), sub_self]

/-- A constant slot among at least two variables kills the cumulant. -/
theorem cumulant_const_slot (hJ : 2 ≤ Fintype.card J) (f : J → Ω → ℝ) (a : J) (c : ℝ) :
    Bg.jointCumulant μ (Function.update f a (fun _ => c)) = 0 := by
  classical
  have hs : ((univ : Finset J).erase a).Nonempty := by
    rw [← card_pos, card_erase_of_mem (mem_univ _), card_univ]
    omega
  rw [jointCumulant_eq_subset]
  have h := subset_zero (notMem_erase a univ) hs
    (fun B => ∫ x, ∏ j ∈ B, Function.update f a (fun _ => c) j x ∂μ) (by
      intro B haB
      have h2 : (∫ x, ∏ j ∈ ({a} : Finset J), Function.update f a (fun _ => c) j x ∂μ) = c := by
        simp
      rw [h2, ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp only [prod_insert haB, Function.update_self])
  rwa [insert_erase (mem_univ a)] at h

/-- Constant shifts do not change a cumulant of at least two variables. -/
theorem cumulant_shift (hJ : 2 ≤ Fintype.card J) {p : ℝ≥0} (hp : (Fintype.card J : ℝ≥0) ≤ p)
    (f Y : J → Ω → ℝ) (c : J → ℝ) (hY : ∀ j, MemLp (Y j) (p : ℝ≥0∞) μ)
    (h : ∀ j x, f j x = c j + Y j x) : Bg.jointCumulant μ f = Bg.jointCumulant μ Y := by
  classical
  have hf (j : J) : MemLp (f j) (p : ℝ≥0∞) μ := by
    have he : f j = (fun _ => c j) + Y j := funext (h j)
    have hc : MemLp (fun _ : Ω => c j) (p : ℝ≥0∞) μ := memLp_const (c j)
    rw [he]
    exact hc.add (hY j)
  let g (s : Finset J) (j : J) : Ω → ℝ := if j ∈ s then Y j else f j
  have hg (s : Finset J) (j : J) : MemLp (g s j) (p : ℝ≥0∞) μ := by
    by_cases hj : j ∈ s <;> simp [g, hj, hY, hf]
  have hstep (s : Finset J) : Bg.jointCumulant μ (g s) = Bg.jointCumulant μ f := by
    induction s using Finset.induction_on with
    | empty => simp [g]
    | insert a s ha ih =>
      have h1 : g s = Function.update (g s) a (f a) := by
        have : g s a = f a := ite_eq_right ha
        rw [← this, Function.update_eq_self]
      have h2 : g (insert a s) = Function.update (g s) a (Y a) := by
        funext j
        by_cases hj : j = a
        · subst j
          simp [g]
        · rw [Function.update_of_ne hj]
          simp [g, hj]
      have h3 := EuclidCumulants.cumulant_update_sub hp (g s) (hg s) a (f a) (Y a) (hf a) (hY a)
      have h4 : (fun x => f a x - Y a x) = fun _ => c a := by
        funext x
        rw [h a x]
        ring
      rw [h4, cumulant_const_slot hJ, ← h1, ← h2, sub_eq_zero] at h3
      rw [← h3, ih]
  have h5 : g univ = Y := by
    funext j
    simp [g]
  rw [← h5, hstep]

omit [IsProbabilityMeasure μ] in
theorem cumulant_two (f : J → Ω → ℝ) {a b : J} (hab : a ≠ b)
    (h : univ = ({a, b} : Finset J)) :
    Bg.jointCumulant μ f =
      (∫ x, f a x * f b x ∂μ) - (∫ x, f a x ∂μ) * ∫ x, f b x ∂μ := by
  classical
  have ha : a ∉ ({b} : Finset J) := by simpa using hab
  rw [jointCumulant_eq_subset, h]
  unfold Bg.Cumulants.subsetCumulant
  rw [Bg.Cumulants.partitionSum_insert ha (singleton_nonempty _)]
  let _ : Unique (Finpartition ({b} : Finset J)) :=
    (Finset.isAtom_singleton b).uniqueFinpartition (P := ⊤)
  rw [Fintype.sum_unique]
  have hparts : (default : Finpartition ({b} : Finset J)).parts = {{b}} := by
    change (⊤ : Finpartition ({b} : Finset J)).parts = {{b}}
    refine Subset.antisymm (Finpartition.parts_top_subset _) ?_
    obtain ⟨B, hB⟩ := (⊤ : Finpartition ({b} : Finset J)).parts_nonempty
      (singleton_ne_empty b)
    obtain rfl := mem_singleton.mp (Finpartition.parts_top_subset _ hB)
    exact singleton_subset_iff.mpr hB
  rw [hparts]
  simp [prod_insert ha]

section Blocks

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem two_parts (π : Finpartition (univ : Finset I)) (hπ : π.parts.card = 2)
    {B : Finset I} (hB : B ∈ π.parts) : π.parts = {B, univ \ B} ∧ B ≠ univ \ B := by
  obtain ⟨C, hC, hCB⟩ : ∃ C ∈ π.parts, C ≠ B :=
    exists_mem_ne (by omega : 1 < π.parts.card) B
  have hsub : ({B, C} : Finset (Finset I)) = π.parts := by
    refine eq_of_subset_of_card_le ?_ (by rw [hπ, card_pair hCB.symm])
    exact insert_subset hB (singleton_subset_iff.mpr hC)
  have hdis : Disjoint B C := π.disjoint hB hC hCB.symm
  have hun : B ∪ C = univ := by
    have h := π.sup_parts
    rw [← hsub] at h
    simpa using h
  have hCc : C = univ \ B := by
    rw [← hun, union_sdiff_left, sdiff_eq_self_of_disjoint hdis.symm]
  exact ⟨hsub.symm.trans (by rw [hCc]), hCc ▸ hCB.symm⟩

/-- Partitions into two blocks with a marked block are the proper nonempty subsets. -/
theorem sum_two_parts (g : Finset I → ℝ) :
    (∑ π ∈ (univ : Finset (Finpartition (univ : Finset I))).filter (fun π => π.parts.card = 2),
      ∑ B ∈ π.parts, g B) =
    ∑ u ∈ (univ : Finset I).powerset.filter (fun u => u ≠ ∅ ∧ u ≠ univ), g u := by
  classical
  rw [sum_sigma']
  refine sum_bij (fun x _ => x.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨π, B⟩ hx
    obtain ⟨hπ, hB⟩ := mem_sigma.mp hx
    have h := two_parts π (mem_filter.mp hπ).2 hB
    refine mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),
      (π.nonempty_of_mem_parts hB).ne_empty, ?_⟩
    rintro (rfl : B = univ)
    have h2 : (univ : Finset I) \ univ ∈ π.parts := by
      rw [h.1]
      simp
    exact π.ne_empty h2 (sdiff_eq_empty_iff_subset.mpr Subset.rfl)
  · rintro ⟨π, B⟩ hx ⟨π', B'⟩ hy (rfl : B = B')
    obtain ⟨hπ, hB⟩ := mem_sigma.mp hx
    obtain ⟨hπ', hB'⟩ := mem_sigma.mp hy
    have h : π = π' := Finpartition.ext <| by
      rw [(two_parts π (mem_filter.mp hπ).2 hB).1, (two_parts π' (mem_filter.mp hπ').2 hB').1]
    subst h
    rfl
  · intro u hu
    obtain ⟨_, hu0, hu1⟩ := mem_filter.mp hu
    have hc : (univ : Finset I) \ u ≠ ∅ := by
      rw [Ne, sdiff_eq_empty_iff_subset]
      exact fun h => hu1 (univ_subset_iff.mp h)
    let π : Finpartition (univ : Finset I) :=
      (Finpartition.indiscrete (α := Finset I) (a := u) hu0).extend (b := univ \ u)
        (c := univ) hc disjoint_sdiff (by simp)
    have hparts : π.parts = insert (univ \ u) {u} := rfl
    have hne : univ \ u ≠ u := by
      intro h
      apply hu0
      have hd : Disjoint u (univ \ u) := disjoint_sdiff
      rw [h] at hd
      exact disjoint_self.mp hd
    refine ⟨⟨π, u⟩, mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩, rfl⟩
    · rw [hparts, card_insert_of_notMem (by simpa using hne), card_singleton]
    · change u ∈ π.parts
      rw [hparts]
      exact mem_insert_of_mem (mem_singleton_self _)

end Blocks

end SigmaModel.GaussianFreeEnergy
