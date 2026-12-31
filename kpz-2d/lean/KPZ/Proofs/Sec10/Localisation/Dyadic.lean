module

public import KPZ.Defs.Bridge
public import KPZ.Proofs.Sec10.Localisation.BridgePiece
public import KPZ.Proofs.Sec10.Localisation.Free
import Mathlib.Algebra.Order.Archimedean.Basic

/-! Geometry of the dyadic mesh in Step 3 of the proof of Proposition 10.5. -/

noncomputable section

open MeasureTheory Set

namespace KPZ.LocalisationProof

/-- Mesh length at the given level. -/
@[expose] public def meshLength (t : ℝ) (j : ℕ) : ℝ := t / (2 : ℝ) ^ j

/-- Time of a mesh point, indexed from zero. -/
@[expose] public def meshTime (t : ℝ) (j i : ℕ) : ℝ := (i : ℝ) * meshLength t j

/-- The allocated displacement along a level. -/
@[expose] public def meshStep (R : ℝ) (j : ℕ) : ℝ := (R / 32) * (7 / 8 : ℝ) ^ j

public theorem meshLength_succ (t : ℝ) (j : ℕ) :
    meshLength t (j + 1) = meshLength t j / 2 := by
  rw [meshLength, meshLength, pow_succ, div_mul_eq_div_div]

public theorem meshLength_pos {t : ℝ} (ht : 0 < t) (j : ℕ) : 0 < meshLength t j := by
  unfold meshLength
  positivity

private theorem meshLength_antitone {t : ℝ} (ht : 0 ≤ t) : Antitone (meshLength t) := by
  intro i j hij
  unfold meshLength
  exact div_le_div_of_nonneg_left ht (by positivity) (pow_le_pow_right₀ (by norm_num) hij)

public theorem exists_last_mesh {t : ℝ} (ht : 2 ≤ t) :
    ∃ J : ℕ, 2 ≤ meshLength t J ∧ meshLength t J < 4 := by
  have hex : ∃ J : ℕ, meshLength t (J + 1) < 2 := by
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (t / 2) (by norm_num : (1 : ℝ) < 2)
    refine ⟨j, ?_⟩
    rw [meshLength, div_lt_iff₀ (by positivity), pow_succ]
    linarith
  let J := Nat.find hex
  have hj : meshLength t (J + 1) < 2 := Nat.find_spec hex
  have hlo : 2 ≤ meshLength t J := by
    cases h : J with
    | zero => simpa only [h, meshLength, pow_zero, div_one] using ht
    | succ k =>
      have h := Nat.find_min hex (show k < J by omega)
      exact le_of_not_gt h
  refine ⟨J, hlo, ?_⟩
  rw [meshLength_succ] at hj
  linarith

public theorem meshTime_endpoint (t : ℝ) (j : ℕ) : meshTime t j (2 ^ j) = t := by
  rw [meshTime, meshLength, Nat.cast_pow, Nat.cast_ofNat, mul_comm, div_mul_cancel₀ _ (by positivity)]

public theorem meshTime_zero (t : ℝ) (j : ℕ) : meshTime t j 0 = 0 := by
  simp only [meshTime, Nat.cast_zero, zero_mul]

public theorem meshTime_succ (t : ℝ) (j i : ℕ) :
    meshTime t j (i + 1) = meshTime t j i + meshLength t j := by
  simp only [meshTime, Nat.cast_add, Nat.cast_one, add_mul, one_mul]

public theorem meshTime_mono {t : ℝ} (ht : 0 < t) (j : ℕ) : Monotone (meshTime t j) :=
  fun _ _ h => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (meshLength_pos ht j).le

private theorem meshTime_even (t : ℝ) (j i : ℕ) : meshTime t (j + 1) (2 * i) = meshTime t j i := by
  rw [meshTime, meshLength_succ, meshTime, Nat.cast_mul, Nat.cast_ofNat]
  ring

public theorem meshLength_min {t : ℝ} (ht : 0 ≤ t) {i J : ℕ} (h : i ≤ J) :
    meshLength t J ≤ meshLength t i :=
  meshLength_antitone ht h

private theorem meshStep_sum {R : ℝ} (hR : 0 ≤ R) (j : ℕ) :
    (∑ i ∈ Finset.range (j + 1), meshStep R i) ≤ R / 4 := by
  have he : (∑ i ∈ Finset.range (j + 1), meshStep R i) =
      (R / 4) * (1 - (7 / 8 : ℝ) ^ (j + 1)) := by
    simp only [meshStep, ← Finset.mul_sum]
    rw [geom_sum_eq (by norm_num : (7 / 8 : ℝ) ≠ 1)]
    ring
  rw [he]
  refine mul_le_of_le_one_right (by positivity) ?_
  exact sub_le_self _ (by positivity)

private theorem meshStep_nonneg {R : ℝ} (hR : 0 ≤ R) (j : ℕ) : 0 ≤ meshStep R j := by
  unfold meshStep
  positivity

/-- The bad event for an interval whose later endpoint is in the observation
disk. -/
@[expose] public def meshJump (t R : ℝ) (y : Plane) (j i : ℕ) : Set Path :=
  {X | meshStep R j < ‖X (meshTime t j i) - X (meshTime t j (i + 1))‖ ∧
    ‖X (meshTime t j (i + 1)) - y‖ ≤ R}

/-- The backwards chain travels at most one interval per level. -/
private theorem mesh_positions {t R : ℝ} (hR : 0 ≤ R) (y : Plane) (X : Path) {J : ℕ}
    (hterminal : ‖X t - y‖ ≤ R / 2)
    (hjumps : ∀ j ≤ J, ∀ i < 2 ^ j, X ∉ meshJump t R y j i) :
    ∀ j ≤ J, ∀ i ≤ 2 ^ j,
      ‖X (meshTime t j i) - y‖ ≤ R / 2 + ∑ k ∈ Finset.range (j + 1), meshStep R k := by
  have extend (j i : ℕ) (hj : j ≤ J) (hi : i < 2 ^ j)
      (hR' : ‖X (meshTime t j (i + 1)) - y‖ ≤ R) :
      ‖X (meshTime t j i) - y‖ ≤
        meshStep R j + ‖X (meshTime t j (i + 1)) - y‖ := by
    have h := norm_add_le (X (meshTime t j i) - X (meshTime t j (i + 1)))
      (X (meshTime t j (i + 1)) - y)
    rw [sub_add_sub_cancel] at h
    exact h.trans (add_le_add_left (le_of_not_gt fun hh => hjumps j hj i hi ⟨hh, hR'⟩) _)
  intro j
  induction j with
  | zero =>
    intro hj i hi
    have hi' : i ≤ 1 := hi
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · have htime : meshTime t 0 1 = t := meshTime_endpoint t 0
      have h := extend 0 0 hj (by norm_num) (by rw [htime]; linarith)
      rw [htime] at h
      rw [Finset.sum_range_one]
      linarith only [h, hterminal]
    · rw [show meshTime t 0 1 = t from meshTime_endpoint t 0, Finset.sum_range_one]
      linarith only [hterminal, meshStep_nonneg hR 0]
  | succ j ih =>
    intro hj i hi
    have hprev : j ≤ J := by omega
    have hpow : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ, mul_comm]
    have hoth : i / 2 ≤ 2 ^ j := by omega
    have hbit : i % 2 < 2 := Nat.mod_lt _ (by decide)
    have hdiv := Nat.mod_add_div i 2
    rw [Finset.sum_range_succ]
    by_cases h : i % 2 = 0
    · have he : i = 2 * (i / 2) := by omega
      rw [he, meshTime_even]
      exact (ih hprev _ hoth).trans (by linarith only [meshStep_nonneg hR (j + 1)])
    · have he : i + 1 = 2 * (i / 2 + 1) := by omega
      have hi' : i < 2 ^ (j + 1) := by omega
      have hj' : i / 2 + 1 ≤ 2 ^ j := by omega
      have hh := ih hprev _ hj'
      have htime : meshTime t (j + 1) (i + 1) = meshTime t j (i / 2 + 1) := by
        rw [he, meshTime_even]
      have h := extend (j + 1) i hj hi' (by
        rw [htime]
        linarith only [hh, meshStep_sum hR j, hR])
      rw [htime] at h
      linarith only [h, hh]

private theorem mesh_covers {t : ℝ} (j : ℕ) {s : ℝ} (hs : s ∈ Icc 0 t) :
    ∃ i < 2 ^ j, s ∈ Icc (meshTime t j i) (meshTime t j (i + 1)) := by
  let n := 2 ^ j
  have hn : 0 < n := by dsimp only [n]; positivity
  have hend : meshTime t j n = t := meshTime_endpoint t j
  have hex : ∃ k : ℕ, s ≤ meshTime t j (k + 1) :=
    ⟨n - 1, by rw [Nat.sub_add_cancel hn, hend]; exact hs.2⟩
  let i := Nat.find hex
  have hi : s ≤ meshTime t j (i + 1) := Nat.find_spec hex
  have hin : i ≤ n - 1 := Nat.find_min' hex (by rw [Nat.sub_add_cancel hn, hend]; exact hs.2)
  refine ⟨i, by omega, ?_, hi⟩
  cases h : i with
  | zero => rw [meshTime_zero]; exact hs.1
  | succ k =>
    have h := Nat.find_min hex (show k < i by omega)
    exact le_of_lt (lt_of_not_ge h)

/-- The path is confined if its free end, all the dyadic jumps, and all
the excursions between the last mesh points are controlled. -/
public theorem mesh_excursion_subset {t b R : ℝ} (hb₀ : 0 ≤ b) (hR : 0 ≤ R)
    (y : Plane) (J : ℕ) :
    segmentExcursion 0 (t + b) R y ⊆
      segmentExcursion t (t + b) (R / 2) y ∪
        (⋃ j : Fin (J + 1), ⋃ i : Fin (2 ^ j.val), meshJump t R y j.val i.val) ∪
        ⋃ i : Fin (2 ^ J), betweenExcursion (meshTime t J i.val)
          (meshTime t J (i.val + 1)) R y := by
  intro X hx
  by_contra hb
  obtain ⟨h₁, h₂⟩ := not_or.mp hb
  obtain ⟨hfree, hjumps⟩ := not_or.mp h₁
  obtain ⟨s, hs, hsR⟩ := hx
  by_cases hst : t ≤ s
  · exact hfree ⟨s, ⟨hst, hs.2⟩, by linarith⟩
  have hterminal : ‖X t - y‖ ≤ R / 2 := by
    by_contra! h
    exact hfree ⟨t, ⟨le_rfl, le_add_of_nonneg_right hb₀⟩, h⟩
  have hj (j : ℕ) (hj : j ≤ J) (i : ℕ) (hi : i < 2 ^ j) : X ∉ meshJump t R y j i :=
    fun h => hjumps (mem_iUnion.2 ⟨⟨j, by omega⟩, mem_iUnion.2 ⟨⟨i, hi⟩, h⟩⟩)
  obtain ⟨i, hi, hsi⟩ := mesh_covers J ⟨hs.1, le_of_not_ge hst⟩
  have hpos := mesh_positions hR y X hterminal hj J le_rfl
  have hsum := meshStep_sum hR J
  exact h₂ (mem_iUnion.2 ⟨⟨i, hi⟩, ⟨⟨s, hsi, hsR⟩,
    by linarith only [hpos i hi.le, hsum], by linarith only [hpos (i + 1) (by omega), hsum]⟩⟩)

end KPZ.LocalisationProof
