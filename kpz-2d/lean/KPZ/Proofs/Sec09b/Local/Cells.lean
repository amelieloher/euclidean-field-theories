module

public import KPZ.Defs.Sec09b.OneInterval
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.Pi

/-! The lattice cells and disk separation of Steps 1 to 3 of the proof of Lemma 9.22. -/

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.IntervalLocal

public abbrev CellIndex := Fin 2 → ℤ

/-- The index of the half-open square containing the starting point. -/
public noncomputable def squareIndex (r : ℝ) (x : Plane) : CellIndex := fun k => ⌊x k / r⌋

/-- The centre of the square with the given index. -/
public noncomputable def squareCentre (r : ℝ) (i : CellIndex) : Plane :=
  WithLp.toLp 2 (fun k : Fin 2 => r * ((i k : ℝ) + 1 / 2))

/-- The cell pairs have a start in one square and a bounded displacement. -/
@[expose] public def cell (r L : ℝ) (i : CellIndex) : Set (Plane × Plane) :=
  {z | squareIndex r z.1 = i ∧ ‖z.2 - z.1‖ ≤ L}

public theorem measurableSet_cell (r L : ℝ) (i : CellIndex) : MeasurableSet (cell r L i) := by
  have hm : Measurable (squareIndex r) :=
    Measurable.of_eval fun k => by
      change Measurable (fun x : Plane => ⌊x k / r⌋)
      exact ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) k).measurable.div_const r).floor
  exact (hm.comp measurable_fst (measurableSet_singleton i)).inter
    (measurableSet_le (measurable_snd.sub measurable_fst).norm measurable_const)

public theorem disjoint_cells (r L : ℝ) : Pairwise (fun i j => Disjoint (cell r L i) (cell r L j)) := by
  intro i j hij
  exact Set.disjoint_left.2 fun z hi hj => by
    change squareIndex r z.1 = i ∧ _ at hi
    change squareIndex r z.1 = j ∧ _ at hj
    exact hij (hi.1.symm.trans hj.1)

public theorem norm_sub_centre_le {r : ℝ} (hr : 0 < r) (x : Plane) :
    ‖x - squareCentre r (squareIndex r x)‖ ≤ r := by
  have h (k : Fin 2) : |(x - squareCentre r (squareIndex r x)) k| ≤ r / 2 := by
    change |x k - r * (((⌊x k / r⌋ : ℤ) : ℝ) + 1 / 2)| ≤ r / 2
    have hl := (le_div_iff₀ hr).1 (Int.floor_le (x k / r))
    have hu := (div_lt_iff₀ hr).1 (Int.lt_floor_add_one (x k / r))
    exact abs_le.2 ⟨by linarith only [hl], by linarith only [hu]⟩
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) hr.le
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  have hsq (k : Fin 2) := sq_le_sq' (neg_le_of_abs_le (h k)) (le_of_abs_le (h k))
  simp only [Real.norm_eq_abs, sq_abs]
  nlinarith only [hsq 0, hsq 1, sq_nonneg r]

/-- A square bound for the number of neighbours within lattice distance `B`. -/
public noncomputable def neighbours (B : ℤ) (i : CellIndex) : Finset CellIndex :=
  (Fintype.piFinset fun _ : Fin 2 => Finset.Icc (-B) B).image fun t => i + t

public theorem card_neighbours (B : ℤ) (i : CellIndex) :
    (neighbours B i).card ≤ ((Finset.Icc (-B) B).card) ^ 2 := by
  classical
  exact Finset.card_image_le.trans_eq (by simp [Fintype.card_piFinset])

public theorem disjoint_regions {r R : ℝ} {B : ℤ} {J : Set ℝ}
    (hr : 0 < r) (hR : 2 * R ≤ r * (B : ℝ)) {i j : CellIndex} (hij : j ∉ neighbours B i) :
    Disjoint {p : ℝ × Plane | p.1 ∈ J ∧ ‖p.2 - squareCentre r i‖ ≤ R}
      {p : ℝ × Plane | p.1 ∈ J ∧ ‖p.2 - squareCentre r j‖ ≤ R} := by
  classical
  refine Set.disjoint_left.2 fun p hp hq => hij ?_
  have hdist : ‖squareCentre r j - squareCentre r i‖ ≤ 2 * R := by
    have ht := norm_sub_le (squareCentre r j - p.2) (squareCentre r i - p.2)
    rw [sub_sub_sub_cancel_right, norm_sub_rev (squareCentre r j) p.2,
      norm_sub_rev (squareCentre r i) p.2] at ht
    linarith only [ht, hp.2, hq.2]
  refine Finset.mem_image.2 ⟨j - i, Fintype.mem_piFinset.2 (fun k => ?_), by abel⟩
  have hcoord := PiLp.norm_apply_le (squareCentre r j - squareCentre r i) k
  rw [Real.norm_eq_abs, show (squareCentre r j - squareCentre r i) k =
      r * ((j k : ℝ) - (i k : ℝ)) by
    change r * ((j k : ℝ) + 1 / 2) - r * ((i k : ℝ) + 1 / 2) = _
    ring, abs_mul, abs_of_pos hr] at hcoord
  have hle : |(j k : ℝ) - (i k : ℝ)| ≤ (B : ℝ) :=
    le_of_mul_le_mul_left ((hcoord.trans hdist).trans hR) hr
  have hbounds := abs_le.mp hle
  exact Finset.mem_Icc.2 ⟨by exact_mod_cast hbounds.1, by exact_mod_cast hbounds.2⟩

end KPZ.IntervalLocal
