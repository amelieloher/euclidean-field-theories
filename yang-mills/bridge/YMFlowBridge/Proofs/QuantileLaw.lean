import YMFlowBridge.Defs.Sampler

/-!
# Proof of T6.0a

The singleton fibres away from the endpoint are half-open intervals of the prescribed lengths.
-/

namespace Bridge.QuantileLaw

open MeasureTheory Set

variable {ι : Type} [Fintype ι]

theorem partial_mass_mono (m : ι → ℝ) (hm : ∀ i, 0 ≤ m i) :
    Monotone (partialMass m) := by
  classical
  intro a b hab
  unfold partialMass
  apply Finset.sum_le_sum
  intro j _
  split_ifs with ha hb
  · exact le_rfl
  · exact (hb (ha.trans_le hab)).elim
  · exact hm _
  · exact le_rfl

theorem partial_mass_zero (m : ι → ℝ) : partialMass m 0 = 0 := by
  classical
  simp [partialMass]

theorem partial_mass_card (m : ι → ℝ) :
    partialMass m (Fintype.card ι) = ∑ i, m i := by
  classical
  simp only [partialMass, Fin.is_lt, if_true]
  exact (Fintype.equivFin ι).symm.sum_comp m

theorem partial_mass_step (m : ι → ℝ) (j : Fin (Fintype.card ι)) :
    partialMass m (j.val + 1) = partialMass m j.val + m ((Fintype.equivFin ι).symm j) := by
  classical
  unfold partialMass
  have hj : (∑ k : Fin (Fintype.card ι),
      if k = j then m ((Fintype.equivFin ι).symm k) else 0) =
      m ((Fintype.equivFin ι).symm j) := by simp
  rw [← hj, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  by_cases h : k = j
  · subst k
    simp
  · have hval : k.val ≠ j.val := fun he => h (Fin.ext he)
    have hlt : k.val < j.val + 1 ↔ k.val < j.val := by omega
    simp [hlt, h]

variable [Nonempty ι]

theorem quantile_eq_iff (m : ι → ℝ) (hm : ∀ i, 0 ≤ m i)
    (htotal : ∑ i, m i = 1) {u : ℝ} (hu : 0 ≤ u) (hu' : u < 1)
    (j : Fin (Fintype.card ι)) :
    quantile m u = (Fintype.equivFin ι).symm j ↔
      partialMass m j.val ≤ u ∧ u < partialMass m (j.val + 1) := by
  classical
  have hex : ∃ k : Fin (Fintype.card ι), u < partialMass m (k.val + 1) := by
    have hc := Fintype.card_pos (α := ι)
    refine ⟨⟨Fintype.card ι - 1, by omega⟩, ?_⟩
    change u < partialMass m (Fintype.card ι - 1 + 1)
    rw [show Fintype.card ι - 1 + 1 = Fintype.card ι by omega, partial_mass_card, htotal]
    exact hu'
  unfold quantile
  rw [dif_pos hex, (Fintype.equivFin ι).symm.injective.eq_iff]
  let s := Finset.univ.filter fun k : Fin (Fintype.card ι) => u < partialMass m (k.val + 1)
  have hs : s.Nonempty := by
    obtain ⟨k, hk⟩ := hex
    exact ⟨k, by simp [s, hk]⟩
  have hmem (k : Fin (Fintype.card ι)) : k ∈ s ↔ u < partialMass m (k.val + 1) := by
    simp [s]
  change s.min' hs = j ↔ _
  have hmin := Finset.min'_mem s hs
  constructor
  · intro h
    refine ⟨?_, (hmem j).mp (h ▸ hmin)⟩
    by_cases hj : j.val = 0
    · simpa [hj, partial_mass_zero] using hu
    · let k : Fin (Fintype.card ι) := ⟨j.val - 1, by have := j.isLt; omega⟩
      have hk : k.val + 1 = j.val := by dsimp [k]; omega
      by_contra! hlt
      have hle : j ≤ k := h ▸ Finset.min'_le s k ((hmem k).mpr (hk ▸ hlt))
      change j.val ≤ k.val at hle
      omega
  · rintro ⟨hl, hr⟩
    apply le_antisymm (Finset.min'_le s j ((hmem j).mpr hr))
    by_contra! hlt
    have hle : (s.min' hs).val + 1 ≤ j.val := hlt
    exact (not_lt_of_ge ((partial_mass_mono m hm hle).trans hl)) ((hmem _).mp hmin)

theorem proof : QuantileLaw.Stmt := by
  classical
  intro ι _ _ _ _ m hm htotal
  let f : unitInterval → ι := fun u => quantile m u.val
  have hfibre (i : ι) : ∃ a b : unitInterval,
      f ⁻¹' {i} \ {1} = Ico a b ∧ (b : ℝ) - a = m i := by
    let j := Fintype.equivFin ι i
    have hb (k : ℕ) (hk : k ≤ Fintype.card ι) : partialMass m k ∈ Icc (0 : ℝ) 1 := by
      have hmono := partial_mass_mono m hm
      refine ⟨partial_mass_zero m ▸ hmono (Nat.zero_le k), ?_⟩
      simpa only [partial_mass_card, htotal] using hmono hk
    let a : unitInterval := ⟨partialMass m j.val, hb _ j.isLt.le⟩
    let b : unitInterval := ⟨partialMass m (j.val + 1), hb _ j.isLt⟩
    have hj : (Fintype.equivFin ι).symm j = i := Equiv.symm_apply_apply _ _
    refine ⟨a, b, ?_, ?_⟩
    · ext u
      change f u = i ∧ u ≠ 1 ↔ a ≤ u ∧ u < b
      have hu (hne : u ≠ 1) : u.val < 1 :=
        lt_of_le_of_ne u.property.2 (fun h => hne (Subtype.ext h))
      constructor
      · rintro ⟨h, hne⟩
        exact (quantile_eq_iff m hm htotal u.property.1 (hu hne) j).mp (hj.symm ▸ h)
      · intro h
        have hne : u ≠ 1 := by
          intro he
          have hlt : u.val < b.val := h.2
          rw [he] at hlt
          exact (not_lt_of_ge b.property.2) hlt
        exact ⟨hj ▸ (quantile_eq_iff m hm htotal u.property.1 (hu hne) j).mpr h, hne⟩
    · change partialMass m (j.val + 1) - partialMass m j.val = m i
      rw [partial_mass_step, hj, add_sub_cancel_left]
  have hf : Measurable f := by
    apply measurable_to_countable'
    intro i
    obtain ⟨a, b, hab, _⟩ := hfibre i
    rw [← Set.sdiff_union_inter (f ⁻¹' {i}) ({1} : Set unitInterval), hab]
    exact measurableSet_Ico.union
      ((Set.finite_singleton (1 : unitInterval)).subset Set.inter_subset_right).measurableSet
  change (volume : Measure unitInterval).map f = _
  apply Measure.ext_of_singleton
  intro i
  obtain ⟨a, b, hab, hlen⟩ := hfibre i
  rw [Measure.map_apply hf (measurableSet_singleton i), ← measure_sdiff_null (t := {1})
    (measure_singleton (1 : unitInterval)), hab, unitInterval.volume_Ico, hlen]
  simp [Measure.coe_finsetSum, Finset.sum_apply, Set.indicator_apply, mul_ite]

end Bridge.QuantileLaw
