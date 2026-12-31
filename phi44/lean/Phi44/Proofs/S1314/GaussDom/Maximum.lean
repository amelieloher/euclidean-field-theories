module

public import Phi44.Proofs.S1314.GaussDom.Partition

/-! The finite FSS maximizer argument for paper line 4611. -/

public section

open scoped ENNReal

namespace Phi44.Proofs.GaussDom

variable {n : ℕ}

private noncomputable def differentShift (a b : ℝ) : ℕ := if a = b then 0 else 1

private noncomputable def changingBondCount [NeZero n] (a : TorusField n) : ℕ :=
  ∑ e : Bond n, differentShift (a e.1) (a e.head)

private theorem differentShift_comm (a b : ℝ) :
    differentShift a b = differentShift b a := by
  simp only [differentShift, eq_comm (a := a)]

private abbrev Half [NeZero n] (hn : Even n) (i : Fin 4) (q : ZMod n) := {x : TorusSite n // midpointLeft hn i q x}

private abbrev HalfBonds [NeZero n] (hn : Even n) (i : Fin 4) (q : ZMod n) :=
  {e : Bond n // midpointLeftBond hn i q e}

private abbrev CrossingBonds [NeZero n] (hn : Even n) (i : Fin 4) (q : ZMod n) :=
  {e : Bond n // midpointCrossingBond hn i q e}

private theorem changingBondCount_duplicate [NeZero n] (hn : Even n) (i : Fin 4) (q : ZMod n)
    (u : {x : TorusSite n // midpointLeft hn i q x} → ℝ) :
    changingBondCount (midpointDuplicate hn i q u) =
      2 * ∑ e : {e : Bond n // midpointLeftBond hn i q e},
        differentShift (u ⟨e.val.1, e.property.1⟩) (u ⟨e.val.head, e.property.2⟩) := by
  unfold changingBondCount
  rw [midpoint_bond_sum hn i q _ differentShift differentShift_comm]
  have hl (e : HalfBonds hn i q) :
      midpointDuplicate hn i q u e.val.1 = u ⟨e.val.1, e.property.1⟩ :=
    midpointDuplicate_apply_left hn i q u ⟨e.val.1, e.property.1⟩
  have hh (e : HalfBonds hn i q) :
      midpointDuplicate hn i q u e.val.head =
        u ⟨e.val.head, e.property.2⟩ :=
    midpointDuplicate_apply_left hn i q u ⟨e.val.head, e.property.2⟩
  have hr (e : HalfBonds hn i q) :
      midpointDuplicate hn i q u (midpointReflection hn i q e.val.1) = u ⟨e.val.1, e.property.1⟩ :=
    midpointDuplicate_apply_right hn i q u ⟨e.val.1, e.property.1⟩
  have ht (e : HalfBonds hn i q) :
      midpointDuplicate hn i q u (midpointReflection hn i q e.val.head) =
        u ⟨e.val.head, e.property.2⟩ :=
    midpointDuplicate_apply_right hn i q u ⟨e.val.head, e.property.2⟩
  simp only [hl, hh, hr, ht, midpointDuplicate_apply_left, midpointDuplicate_apply_right,
    differentShift, ite_true, Finset.sum_const_zero, add_zero, two_mul]

/-- The two duplicates together have twice the original interior changing-bond count. -/
private theorem changingBondCount_reflection_eq [NeZero n] (hn : Even n) (i : Fin 4) (q : ZMod n)
    (a : TorusField n) :
    changingBondCount (midpointDuplicate hn i q fun j => a j.val) +
      changingBondCount (midpointDuplicate hn i q fun j => a (midpointReflection hn i q j.val)) =
    2 * ((∑ e : {e : Bond n // midpointLeftBond hn i q e},
        differentShift (a e.val.1) (a e.val.head)) +
      ∑ e : {e : Bond n // midpointLeftBond hn i q e},
        differentShift (a (midpointReflection hn i q e.val.1))
          (a (midpointReflection hn i q e.val.head))) := by
  rw [changingBondCount_duplicate, changingBondCount_duplicate, Nat.mul_add]

private theorem changingBondCount_reflection_lt [NeZero n] (hn : Even n) (i : Fin 4) (q : ZMod n)
    (a : TorusField n) (e : {e : Bond n // midpointCrossingBond hn i q e})
    (he : a e.val.1 ≠ a e.val.head) :
    changingBondCount (midpointDuplicate hn i q fun j => a j.val) +
      changingBondCount (midpointDuplicate hn i q fun j => a (midpointReflection hn i q j.val)) <
      2 * changingBondCount a := by
  let L := ∑ e : HalfBonds hn i q, differentShift (a e.val.1) (a e.val.head)
  let R := ∑ e : HalfBonds hn i q,
    differentShift (a (midpointReflection hn i q e.val.1))
      (a (midpointReflection hn i q e.val.head))
  let C := ∑ e : CrossingBonds hn i q, differentShift (a (midpointCrossingSite hn i q e).val)
    (a (midpointReflection hn i q (midpointCrossingSite hn i q e).val))
  have hs : changingBondCount a = L + R + C :=
    midpoint_bond_sum hn i q a differentShift differentShift_comm
  have hC : 0 < C := by
    have hc : a (midpointCrossingSite hn i q e).val ≠
        a (midpointReflection hn i q (midpointCrossingSite hn i q e).val) := by
      have hr := midpoint_crossing_endpoints hn i q e.val e.property
      by_cases hl : midpointLeft hn i q e.val.1
      · simpa only [midpointCrossingSite, dite_eq_left hl, hr] using he
      · simp only [midpointCrossingSite, dite_eq_right hl]
        have hr' : midpointReflection hn i q e.val.head = e.val.1 :=
          (congrArg (midpointReflection hn i q) hr).symm.trans (midpointReflection_involutive hn _ _ _)
        rw [hr']
        exact he.symm
    have hd : differentShift (a (midpointCrossingSite hn i q e).val)
        (a (midpointReflection hn i q (midpointCrossingSite hn i q e).val)) = 1 := by
      simp only [differentShift, ite_eq_right hc]
    have h := Finset.single_le_sum (f := fun e : CrossingBonds hn i q =>
      differentShift (a (midpointCrossingSite hn i q e).val)
        (a (midpointReflection hn i q (midpointCrossingSite hn i q e).val)))
      (fun j (_ : j ∈ Finset.univ) => Nat.zero_le _) (Finset.mem_univ e)
    rw [hd] at h
    exact h
  rw [changingBondCount_reflection_eq, hs]
  change 2 * (L + R) < 2 * (L + R + C)
  omega

private theorem both_partition_values_maximal {m a b : ℝ≥0∞}
    (hm : m ≠ ∞) (ha : a ≤ m) (hb : b ≤ m) (h : m ^ 2 ≤ a * b) :
    a = m ∧ b = m := by
  have ha' := ne_top_of_le_ne_top hm ha
  have hb' := ne_top_of_le_ne_top hm hb
  have haR := ENNReal.toReal_mono hm ha
  have hbR := ENNReal.toReal_mono hm hb
  have hR := ENNReal.toReal_mono (ENNReal.mul_ne_top ha' hb') h
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow] at hR
  have hinj {c : ℝ≥0∞} (hc : c ≠ ∞) (hr : c.toReal = m.toReal) : c = m := by
    rw [← ENNReal.ofReal_toReal hc, hr, ENNReal.ofReal_toReal hm]
  by_cases hmR : 0 < m.toReal
  · have hh₁ := hR.trans (mul_le_mul_of_nonneg_left hbR ENNReal.toReal_nonneg)
    have hh₂ := hR.trans (mul_le_mul_of_nonneg_right haR ENNReal.toReal_nonneg)
    rw [pow_two] at hh₁ hh₂
    exact ⟨hinj ha' (le_antisymm haR (le_of_mul_le_mul_right hh₁ hmR)),
      hinj hb' (le_antisymm hbR (le_of_mul_le_mul_left hh₂ hmR))⟩
  · have hz := le_antisymm (le_of_not_gt hmR) ENNReal.toReal_nonneg
    exact ⟨hinj ha' (le_antisymm haR (hz ▸ ENNReal.toReal_nonneg)),
      hinj hb' (le_antisymm hbR (hz ▸ ENNReal.toReal_nonneg))⟩

private theorem midpointDuplicate_mem_range [NeZero n] (hn : Even n) (i : Fin 4) (q : ZMod n)
    (S : Finset ℝ) (u : Half hn i q → ℝ) (hu : ∀ x, u x ∈ S) (x : TorusSite n) :
    midpointDuplicate hn i q u x ∈ S := by
  by_cases hx : midpointLeft hn i q x
  · simpa only [midpointDuplicate, dite_eq_left hx] using hu ⟨x, hx⟩
  · simpa only [midpointDuplicate, dite_eq_right hx] using
      hu ⟨midpointReflection hn i q x, (midpointReflection_left_iff hn i q x).mpr hx⟩

/-- The shifted-gradient partition function is maximized at zero shift.
For a given shift the finite maximization uses only its site values. -/
theorem shiftedGradientPartition_le_zero [NeZero n] (hn : Even n) (mass g : ℝ) (hg : 0 < g) (a : TorusField n) :
    shiftedGradientPartition mass g a ≤ shiftedGradientPartition mass g (0 : TorusField n) := by
  classical
  let S : Finset ℝ := Finset.univ.image a
  let X := TorusSite n → {z : ℝ // z ∈ S}
  let toShift (x : X) : TorusField n := fun j => (x j).val
  let x₀ : X := fun j => ⟨a j, Finset.mem_image_of_mem a (Finset.mem_univ j)⟩
  let Z (x : X) := shiftedGradientPartition mass g (toShift x)
  obtain ⟨x₁, -, h₁⟩ := Finset.exists_max_image (Finset.univ : Finset X) Z
    ⟨x₀, Finset.mem_univ x₀⟩
  let T : Finset X := Finset.univ.filter (fun x => Z x = Z x₁)
  have hT : T.Nonempty := ⟨x₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  obtain ⟨x, hx, hmin⟩ := Finset.exists_min_image T (fun x => changingBondCount (toShift x)) hT
  have hxZ : Z x = Z x₁ := (Finset.mem_filter.mp hx).2
  have hxmax (y : X) : Z y ≤ Z x := hxZ ▸ h₁ y (Finset.mem_univ y)
  let v : TorusField n := toShift x
  have hconst : ∀ e : Bond n, v e.1 = v e.head := by
    intro e
    by_contra he
    let i := e.2
    let q := e.1 i + 1
    let u₁ : Half hn i q → ℝ := fun j => v j.val
    let u₂ : Half hn i q → ℝ := fun j => v (midpointReflection hn i q j.val)
    let y₁ : X := fun j => ⟨midpointDuplicate hn i q u₁ j,
      midpointDuplicate_mem_range hn i q S u₁ (fun x₁ => (x x₁.val).property) j⟩
    let y₂ : X := fun j => ⟨midpointDuplicate hn i q u₂ j,
      midpointDuplicate_mem_range hn i q S u₂ (fun x₁ => (x (midpointReflection hn i q x₁.val)).property) j⟩
    have hreflect : Z x ^ 2 ≤ Z y₁ * Z y₂ :=
      shiftedGradientPartition_reflection mass g v hn i q
    have hfin : Z x ≠ ∞ := (shiftedGradientPartition_lt_top mass g hg v).ne
    obtain ⟨hy₁, hy₂⟩ := both_partition_values_maximal hfin (hxmax y₁) (hxmax y₂) hreflect
    have hmem₁ : y₁ ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy₁.trans hxZ⟩
    have hmem₂ : y₂ ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy₂.trans hxZ⟩
    have hc₁ := hmin y₁ hmem₁
    have hc₂ := hmin y₂ hmem₂
    have hcross : midpointCrossingBond hn i q e := bond_crosses_own_midpoint hn e
    have hlt : changingBondCount (toShift y₁) + changingBondCount (toShift y₂) <
        2 * changingBondCount v := changingBondCount_reflection_lt hn i q v ⟨e, hcross⟩ he
    change changingBondCount v ≤ changingBondCount (toShift y₁) at hc₁
    change changingBondCount v ≤ changingBondCount (toShift y₂) at hc₂
    omega
  calc
    _ ≤ shiftedGradientPartition mass g v := hxmax x₀
    _ = _ := shiftedGradientPartition_eq_zero_of_equal_bonds mass g v hconst

end Phi44.Proofs.GaussDom
