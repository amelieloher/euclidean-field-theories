module

public import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Fintype.EquivFin

/-! Selection by capped prior masses, Step 2 of the proof of Lemma 9.22. -/

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.IntervalLocal

variable {ι : Type} [Countable ι]

/-- Retain exactly the cells that reach the cap on the low-total branch. -/
public def Retained (τ cap : ℝ≥0∞) (w : ι → ℝ≥0∞) : Set ι :=
  {i | (∑' j, min (w j) cap) ≤ τ ∧ cap ≤ w i}

omit [Countable ι] in
public theorem retained_card_bound {τ cap : ℝ≥0∞} {k : ℕ}
    (hcap : 0 < cap) (hcapfin : cap ≠ ⊤) (hk : τ ≤ k * cap) (w : ι → ℝ≥0∞) :
    ∃ S : Finset ι, (S : Set ι) = Retained τ cap w ∧ S.card ≤ k := by
  classical
  have hb (S : Finset ι) (hS : (S : Set ι) ⊆ Retained τ cap w) : S.card ≤ k := by
    by_cases hn : S.Nonempty
    · obtain ⟨i, hi⟩ := hn
      have hh := (hS hi).1
      have hsum : ∑ j ∈ S, min (w j) cap = (S.card : ℝ≥0∞) * cap := by
        rw [Finset.sum_congr rfl fun j hj => min_eq_right (hS hj).2,
          Finset.sum_const, nsmul_eq_mul]
      have hle : (S.card : ℝ≥0∞) * cap ≤ k * cap :=
        (hsum ▸ ENNReal.sum_le_tsum S).trans (hh.trans hk)
      have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) hcapfin) hle
      simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast] at hreal
      exact_mod_cast (le_of_mul_le_mul_right hreal (ENNReal.toReal_pos hcap.ne' hcapfin))
    · simpa only [Finset.not_nonempty_iff_eq_empty.1 hn, Finset.card_empty] using Nat.zero_le k
  have hf : (Retained τ cap w).Finite := by
    by_contra h
    obtain ⟨S, hsub, hc⟩ := Set.Infinite.exists_subset_card_eq h (k + 1)
    have hh := hb S hsub
    omega
  exact ⟨hf.toFinset, hf.coe_toFinset, hb _ hf.coe_toFinset.subset⟩

open Classical in
omit [Countable ι] in
public theorem discarded_weight {τ cap : ℝ≥0∞} {w : ι → ℝ≥0∞}
    (h : (∑' i, min (w i) cap) ≤ τ) :
    (∑' i, if i ∈ Retained τ cap w then 0 else w i) ≤ τ := by
  classical
  refine (ENNReal.tsum_le_tsum fun i => ?_).trans h
  by_cases hi : cap ≤ w i
  · rw [ite_eq_left (show i ∈ Retained τ cap w from ⟨h, hi⟩)]
    exact zero_le
  · rw [ite_eq_right (fun H : i ∈ Retained τ cap w => hi H.2), min_eq_left (le_of_not_ge hi)]

/-- A measurable finite-set realisation of the retained cells. -/
public theorem measurable_selection {X : Type} [MeasurableSpace X] {τ cap : ℝ≥0∞}
    {k : ℕ} (hcap : 0 < cap) (hcapfin : cap ≠ ⊤) (hk : τ ≤ k * cap)
    {w : X → ι → ℝ≥0∞} (hw : ∀ i, Measurable fun x => w x i) :
    ∃ S : X → Finset ι, @Measurable _ _ _ ⊤ S ∧
      (∀ x, (S x : Set ι) = Retained τ cap (w x)) ∧ ∀ x, (S x).card ≤ k := by
  classical
  choose S he hc using fun x => retained_card_bound hcap hcapfin hk (w x)
  refine ⟨S, ?_, he, hc⟩
  let _ : MeasurableSpace (Finset ι) := ⊤
  refine measurable_to_countable' fun T => ?_
  have hmem (i : ι) : MeasurableSet {x | i ∈ S x} := by
    have H : {x | i ∈ S x} = {x | (∑' j, min (w x j) cap) ≤ τ} ∩ {x | cap ≤ w x i} := by
      ext x
      change i ∈ (S x : Set ι) ↔ _
      rw [he x]
      rfl
    rw [H]
    exact (measurableSet_le (Measurable.tsum fun j => (hw j).min measurable_const)
      measurable_const).inter (measurableSet_le measurable_const (hw i))
  have hpre : S ⁻¹' {T} = ⋂ i : ι, if i ∈ T then {x | i ∈ S x} else {x | i ∈ S x}ᶜ := by
    ext x
    simp only [mem_preimage, mem_singleton_iff, mem_iInter]
    refine ⟨fun h i => ?_, fun h => Finset.ext fun i => ?_⟩
    · by_cases hi : i ∈ T <;> simp [hi, h]
    · specialize h i
      by_cases hi : i ∈ T <;> simp_all
  rw [hpre]
  exact MeasurableSet.iInter fun i => by split <;> first | exact hmem i | exact (hmem i).compl

omit [Countable ι] in
/-- Pad an enumeration of a finite retained set with a fixed centre. -/
public theorem exists_centres {Z : Type} [Inhabited Z] {k : ℕ} (centre : ι → Z) :
    ∃ c : Finset ι → Fin k → Z, ∀ S : Finset ι, S.card ≤ k →
      ∀ i ∈ S, centre i ∈ range (c S) := by
  classical
  let c (S : Finset ι) (j : Fin k) :=
    if h : j.val < S.card then centre ((S.equivFin.symm ⟨j.val, h⟩ : S) : ι) else default
  refine ⟨c, fun S hS i hi => ?_⟩
  let j := S.equivFin ⟨i, hi⟩
  refine ⟨⟨j.val, j.isLt.trans_le hS⟩, ?_⟩
  simp only [c, dite_eq_left j.isLt, j, Fin.eta, Equiv.symm_apply_apply]

end KPZ.IntervalLocal
