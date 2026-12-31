module

public import Mathlib.Topology.MetricSpace.Pseudo.Pi
public import Mathlib.Topology.MetricSpace.Pseudo.Constructions
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Cube boundary grid for CubeBoundarySphereNet

The face grid used at P2:L4596–4598, in the sup metric.
-/

public section

namespace SigmaModel.CubeBoundaryGrid

private noncomputable def gridValue (q : ℕ) (j : Fin (q + 1)) : ℝ :=
  2 * (j.val : ℝ) / q - 1

private theorem gridValue_abs_le {q : ℕ} (hq : 0 < q) (j : Fin (q + 1)) :
    |gridValue q j| ≤ 1 := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hj : (j.val : ℝ) ≤ q := by exact_mod_cast Nat.le_of_lt_succ j.isLt
  have hj₀ : (0 : ℝ) ≤ j.val := by positivity
  have h₁ : 0 ≤ 2 * (j.val : ℝ) / q := by positivity
  have h₂ : 2 * (j.val : ℝ) / q ≤ 2 := by
    apply (div_le_iff₀ hq').2
    linarith
  rw [gridValue, abs_le]
  constructor <;> linarith

private theorem exists_gridValue_close {q : ℕ} (hq : 0 < q) {x : ℝ}
    (hx : |x| ≤ 1) : ∃ j : Fin (q + 1), dist x (gridValue q j) < 2 / q := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hx' := abs_le.mp hx
  let y := (x + 1) * (q : ℝ) / 2
  have hy₀ : 0 ≤ y := by
    dsimp [y]
    exact div_nonneg (mul_nonneg (by linarith [hx'.1]) hq'.le) (by norm_num)
  have hyq : y ≤ q := by
    dsimp [y]
    nlinarith [mul_le_mul_of_nonneg_right hx'.2 hq'.le]
  let j : Fin (q + 1) := ⟨⌊y⌋₊, Nat.lt_succ_of_le (Nat.floor_le_of_le hyq)⟩
  have hlo := Nat.floor_le hy₀
  have hhi := Nat.lt_floor_add_one y
  have hle : gridValue q j ≤ x := by
    rw [gridValue, sub_le_iff_le_add]
    apply (div_le_iff₀ hq').2
    dsimp [j, y] at *
    nlinarith
  have hmul : (gridValue q j + 1) * q = 2 * (j.val : ℝ) := by
    rw [gridValue, sub_add_cancel, div_mul_cancel₀ _ hq'.ne']
  refine ⟨j, ?_⟩
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle)]
  apply (lt_div_iff₀ hq').2
  dsimp [j, y] at hhi hmul
  nlinarith

private theorem mem_boundary_iff {d : ℕ} (x : Fin (d + 1) → ℝ) :
    x ∈ Metric.sphere (0 : Fin (d + 1) → ℝ) 1 ↔
      (∀ i, |x i| ≤ 1) ∧ ∃ i, |x i| = 1 := by
  rw [Metric.mem_sphere]
  have hle : dist x 0 ≤ 1 ↔ ∀ i, |x i| ≤ 1 := by
    simpa only [Real.dist_eq, Pi.zero_apply, sub_zero] using
      (dist_pi_le_iff (f := x) (g := 0) (by norm_num : (0 : ℝ) ≤ 1))
  have hlt : dist x 0 < 1 ↔ ∀ i, |x i| < 1 := by
    simpa only [Real.dist_eq, Pi.zero_apply, sub_zero] using
      (dist_pi_lt_iff (f := x) (g := 0) (by norm_num : (0 : ℝ) < 1))
  constructor
  · intro h
    have hb := hle.mp h.le
    refine ⟨hb, ?_⟩
    by_contra! hnone
    have ht := hlt.mpr (fun i => lt_of_le_of_ne (hb i) (hnone i))
    linarith
  · rintro ⟨hb, i, hi⟩
    apply le_antisymm (hle.mpr hb)
    by_contra! h
    exact (ne_of_lt (hlt.mp h i)) hi

private def faceSign (b : Bool) : ℝ := if b then 1 else -1

private theorem abs_faceSign (b : Bool) : |faceSign b| = 1 := by
  cases b <;> norm_num [faceSign]

private noncomputable def faceCoords {d q : ℕ} (i : Fin (d + 1)) (b : Bool)
    (k : Fin d → Fin (q + 1)) : Fin (d + 1) → ℝ :=
  i.insertNth (α := fun _ => ℝ) (faceSign b) (fun j => gridValue q (k j))

private theorem faceCoords_mem_boundary {d q : ℕ} (hq : 0 < q)
    (i : Fin (d + 1)) (b : Bool) (k : Fin d → Fin (q + 1)) :
    faceCoords i b k ∈ Metric.sphere (0 : Fin (d + 1) → ℝ) 1 := by
  apply (mem_boundary_iff _).mpr
  refine ⟨?_, i, ?_⟩
  · intro j
    by_cases h : j = i
    · subst j
      rw [faceCoords, Fin.insertNth_apply_same, abs_faceSign]
    · obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq h
      rw [faceCoords, Fin.insertNth_apply_succAbove]
      exact gridValue_abs_le hq _
  · rw [faceCoords, Fin.insertNth_apply_same, abs_faceSign]

private theorem exists_close_faceCoords {d q : ℕ} (hq : 0 < q)
    (x : Fin (d + 1) → ℝ) (hx : x ∈ Metric.sphere (0 : Fin (d + 1) → ℝ) 1) :
    ∃ (i : Fin (d + 1)) (b : Bool) (k : Fin d → Fin (q + 1)),
      dist x (faceCoords i b k) < 2 / q := by
  obtain ⟨hb, i, hi⟩ := (mem_boundary_iff x).mp hx
  have hs : ∃ b : Bool, x i = faceSign b := by
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hi with hp | hm
    · exact ⟨true, by simpa [faceSign] using hp⟩
    · exact ⟨false, by simpa [faceSign] using hm⟩
  obtain ⟨b, hbi⟩ := hs
  choose k hk using fun j : Fin d => exists_gridValue_close hq (hb (i.succAbove j))
  refine ⟨i, b, k, (dist_pi_lt_iff (by positivity)).mpr ?_⟩
  intro j
  by_cases h : j = i
  · subst j
    rw [faceCoords, Fin.insertNth_apply_same, ← hbi, dist_self]
    positivity
  · obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq h
    rw [faceCoords, Fin.insertNth_apply_succAbove]
    exact hk a

/-- In ambient dimension (d+1), the boundary of the unit sup cube has a
strict (2/q)-net with (2(d+1)(q+1)^d) labelled points, for every positive q. -/
theorem cube_boundary_grid (d q : ℕ) (hq : 0 < q) :
    ∃ u : Fin ((d + 1) * 2 * (q + 1) ^ d) →
        Metric.sphere (0 : Fin (d + 1) → ℝ) 1,
      ∀ v, ∃ i, dist v (u i) < 2 / q := by
  classical
  let Labels := (Fin (d + 1) × Bool) × (Fin d → Fin (q + 1))
  have hcard : Fintype.card Labels = (d + 1) * 2 * (q + 1) ^ d := by
    simp [Labels, Fintype.card_prod]
  let e : Labels ≃ Fin ((d + 1) * 2 * (q + 1) ^ d) :=
    Fintype.equivFinOfCardEq hcard
  let point (l : Labels) : Metric.sphere (0 : Fin (d + 1) → ℝ) 1 :=
    ⟨faceCoords l.1.1 l.1.2 l.2, faceCoords_mem_boundary hq l.1.1 l.1.2 l.2⟩
  refine ⟨fun j => point (e.symm j), ?_⟩
  intro v
  obtain ⟨i, b, k, hclose⟩ := exists_close_faceCoords hq v.val v.property
  refine ⟨e ((i, b), k), ?_⟩
  simp only [e.symm_apply_apply, Subtype.dist_eq]
  exact hclose

end SigmaModel.CubeBoundaryGrid
