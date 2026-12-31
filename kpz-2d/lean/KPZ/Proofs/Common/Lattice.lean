module

public import KPZ.Defs.Plane

/-!
# Addition and subtraction of lattice vectors

The period lattice is closed under addition and subtraction.
-/

public section

open scoped ENNReal

namespace KPZ

/-- The sum of two lattice vectors belongs to the lattice. -/
theorem add_mem_lattice {l : ℝ≥0∞} {a b : Plane} (ha : a ∈ lattice l) (hb : b ∈ lattice l) :
    a + b ∈ lattice l := by
  obtain ⟨m, rfl⟩ := ha
  obtain ⟨n, rfl⟩ := hb
  refine ⟨m + n, ?_⟩
  ext i
  simp only [Pi.add_apply, Int.cast_add, PiLp.smul_apply, smul_eq_mul, PiLp.add_apply]
  ring

/-- The difference of two lattice vectors belongs to the lattice. -/
theorem sub_mem_lattice {l : ℝ≥0∞} {a b : Plane} (ha : a ∈ lattice l) (hb : b ∈ lattice l) :
    a - b ∈ lattice l := by
  obtain ⟨m, rfl⟩ := ha
  obtain ⟨n, rfl⟩ := hb
  refine ⟨m - n, ?_⟩
  ext i
  simp only [Pi.sub_apply, Int.cast_sub, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]
  ring

/-- A nonzero lattice vector has norm at least the period. -/
theorem lattice_norm_le_of_ne_zero {l : ℝ≥0∞} {β : Plane} (hβ : β ∈ lattice l) (hn : β ≠ 0) :
    l.toReal ≤ ‖β‖ := by
  obtain ⟨m, rfl⟩ := hβ
  obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
    by_contra! hh
    apply hn
    ext i
    change l.toReal * (m i : ℝ) = 0
    simp [hh]
  have h := PiLp.norm_apply_le (p := 2)
    (l.toReal • WithLp.toLp 2 (fun i : Fin 2 => (m i : ℝ))) i
  change ‖l.toReal * (m i : ℝ)‖ ≤ _ at h
  have hm : (1 : ℝ) ≤ |(m i : ℝ)| := by
    have hh : (1 : ℤ) ≤ |m i| := by
      have hp : 0 < |m i| := abs_pos.mpr hi
      omega
    exact_mod_cast hh
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg] at h
  exact (le_mul_of_one_le_right ENNReal.toReal_nonneg hm).trans h

/-- The period lattice is countable. -/
theorem countable_lattice (l : ℝ≥0∞) : Countable (lattice l) :=
  (Set.countable_range _).to_subtype

end KPZ
