module

public import Phi44.Defs.P1.Block
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # The rescaled cells centered at lattice sites

The cells in line 3789 have side `ℓ⁻¹`. For odd `ℓ`, the cells whose centers
lie in the block tile the unit cube up to its boundary.
-/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace Phi44.Proofs.BlockCells

private abbrev Point := Fin 4 → ℝ

/-- Site indexing the half-open cell centered at the rescaled lattice point. -/
@[expose] public def blockCellSite (r : ℝ) (u : Fin 4 → ℝ) : Site :=
  fun i => ⌊r * u i + 1 / 2⌋

private def cell (r : ℝ) (x : Site) : Set Point :=
  blockCellSite r ⁻¹' {x}

/-- The cell-index function is measurable. -/
public theorem measurable_blockCellSite (r : ℝ) : Measurable (blockCellSite r) := by
  apply Measurable.of_eval
  intro i
  exact Int.measurable_floor.comp (((measurable_pi_apply (X := fun _ : Fin 4 => ℝ) i).const_mul r).add_const (1 / 2 : ℝ))

private theorem measurable_cell (r : ℝ) (x : Site) : MeasurableSet (cell r x) :=
  (measurableSet_singleton x).preimage (measurable_blockCellSite r)

private theorem cell_eq {r : ℝ} (hr : 0 < r) (x : Site) :
    cell r x = univ.pi fun i => Ico (((x i : ℝ) - 1 / 2) / r) (((x i : ℝ) + 1 / 2) / r) := by
  ext u
  simp only [cell, mem_preimage, mem_singleton_iff, mem_univ_pi, mem_Ico, blockCellSite,
    funext_iff]
  refine forall_congr' fun i => ?_
  rw [Int.floor_eq_iff, div_le_iff₀ hr, lt_div_iff₀ hr]
  constructor <;> rintro ⟨hl, hu⟩ <;> constructor <;> linarith only [hl, hu]

private theorem cell_measure {r : ℝ} (hr : 0 < r) (x : Site) :
    volume (cell r x) = ENNReal.ofReal (r⁻¹ ^ 4) := by
  rw [cell_eq hr, Real.volume_pi_Ico]
  have hw (i : Fin 4) : ((x i : ℝ) + 1 / 2) / r - ((x i : ℝ) - 1 / 2) / r = r⁻¹ := by
    rw [← sub_div]
    ring
  simp only [hw, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [ENNReal.ofReal_pow (by positivity)]

private theorem cells_disjoint (r : ℝ) : Pairwise (fun x y => Disjoint (cell r x) (cell r y)) := by
  intro x y hxy
  refine disjoint_left.mpr fun u hu hv => ?_
  change blockCellSite r u = x at hu
  change blockCellSite r u = y at hv
  exact hxy (hu.symm.trans hv)

private theorem cells_cover (r : ℝ) : (⋃ x, cell r x) = univ := by
  ext u
  simp only [mem_iUnion, mem_univ, iff_true]
  exact ⟨blockCellSite r u, rfl⟩

private theorem floorBlock_iff {s : ℕ} (hs : Odd s) (hpos : 0 < s) (u : Point) :
    blockCellSite s u ∈ centredBlock s ↔ u ∈ univ.pi (fun _ => Ico (-(1 / 2 : ℝ)) (1 / 2)) := by
  obtain ⟨k, hk⟩ := hs
  have hs' : (s : ℤ) = 2 * (k : ℤ) + 1 := by exact_mod_cast hk
  have hs'' : (s : ℝ) = 2 * (k : ℝ) + 1 := by exact_mod_cast hk
  simp only [centredBlock, Fintype.mem_piFinset, Finset.mem_filter, Finset.mem_Icc,
    mem_univ_pi, mem_Ico, blockCellSite]
  refine forall_congr' fun i => ?_
  let t := (s : ℝ) * u i + 1 / 2
  change ((-(s : ℤ) ≤ ⌊t⌋ ∧ ⌊t⌋ ≤ (s : ℤ)) ∧ 2 * |⌊t⌋| < (s : ℤ)) ↔ _
  have h : ((-(s : ℤ) ≤ ⌊t⌋ ∧ ⌊t⌋ ≤ (s : ℤ)) ∧ 2 * |⌊t⌋| < (s : ℤ)) ↔
      -(k : ℤ) ≤ ⌊t⌋ ∧ ⌊t⌋ < (k : ℤ) + 1 := by
    rw [hs']
    constructor
    · intro he
      have ha : |⌊t⌋| ≤ (k : ℤ) := by omega
      obtain ⟨hl, hu⟩ := abs_le.mp ha
      omega
    · rintro ⟨hl, hu⟩
      have ha : |⌊t⌋| ≤ (k : ℤ) := abs_le.mpr ⟨hl, by omega⟩
      omega
  rw [h, Int.le_floor, Int.floor_lt]
  push_cast
  have hsr : 0 < (s : ℝ) := Nat.cast_pos.mpr hpos
  have hl : -(k : ℝ) ≤ t ↔ -(1 / 2 : ℝ) ≤ u i := by
    change -(k : ℝ) ≤ (s : ℝ) * u i + 1 / 2 ↔ _
    rw [← sub_le_iff_le_add, show -(k : ℝ) - 1 / 2 = (s : ℝ) * -(1 / 2 : ℝ) by rw [hs'']; ring,
      mul_le_mul_iff_right₀ hsr]
  have hu : t < (k : ℝ) + 1 ↔ u i < 1 / 2 := by
    rw [← lt_sub_iff_add_lt, show (k : ℝ) + 1 - 1 / 2 = (s : ℝ) * (1 / 2 : ℝ) by rw [hs'']; ring]
    exact mul_lt_mul_iff_right₀ hsr
  exact and_congr hl hu

/-- The distance from a point to the center of its cell in the maximum norm. -/
public theorem blockCell_center_dist {r : ℝ} (hr : 0 < r) (u : Fin 4 → ℝ) :
    ‖u - (fun i => (blockCellSite r u i : ℝ) / r)‖ ≤ 1 / (2 * r) := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [Real.norm_eq_abs, abs_le]
  have h : (((blockCellSite r u i : ℤ) : ℝ) - 1 / 2) / r ≤ u i ∧
      u i < (((blockCellSite r u i : ℤ) : ℝ) + 1 / 2) / r := by
    have hu : u ∈ cell r (blockCellSite r u) := rfl
    rw [cell_eq hr, mem_univ_pi] at hu
    exact hu i
  change -(1 / (2 * r)) ≤ u i - ((blockCellSite r u i : ℤ) : ℝ) / r ∧
    u i - ((blockCellSite r u i : ℤ) : ℝ) / r ≤ 1 / (2 * r)
  constructor
  · have hl := h.1
    rw [sub_div] at hl
    have hd : (1 / 2 : ℝ) / r = 1 / (2 * r) := by field_simp
    linarith only [hl, hd]
  · have hu := h.2
    rw [add_div] at hu
    have hd : (1 / 2 : ℝ) / r = 1 / (2 * r) := by field_simp
    linarith only [hu, hd]

/-- Integrating a function constant on the cells in the block gives its scaled sum. -/
public theorem integral_blockCellSite {s : ℕ} (hs : Odd s) (hpos : 0 < s) (F : Site → ℝ) :
    (∫ u in unitCube, F (blockCellSite s u)) =
      (s : ℝ)⁻¹ ^ 4 * ∑ z ∈ centredBlock s, F z := by
  have hsr : 0 < (s : ℝ) := Nat.cast_pos.mpr hpos
  have hset : (⋃ z ∈ centredBlock s, cell s z) =ᵐ[volume] unitCube := by
    have h : (⋃ z ∈ centredBlock s, cell s z) =
        univ.pi (fun _ : Fin 4 => Ico (-(1 / 2 : ℝ)) (1 / 2)) := by
      ext u
      rw [← floorBlock_iff hs hpos]
      simp only [mem_iUnion, cell, mem_preimage, mem_singleton_iff]
      exact ⟨fun ⟨z, hz, he⟩ => he.symm ▸ hz, fun hz => ⟨_, hz, rfl⟩⟩
    rw [h]
    exact Measure.univ_pi_Ico_ae_eq_Icc
  have hconst (z : Site) : IntegrableOn (fun _ : Point => F z) (cell s z) :=
    integrableOn_const (by rw [cell_measure hsr]; exact ENNReal.ofReal_ne_top)
  have he (z : Site) : EqOn (fun u => F (blockCellSite s u)) (fun _ => F z) (cell s z) :=
    fun u hu => congrArg F hu
  rw [← setIntegral_congr_set hset, integral_biUnion_finset (centredBlock s)
    (fun z _ => measurable_cell s z) (fun x _ y _ hxy => cells_disjoint s hxy)
    (fun z _ => (hconst z).congr_fun (he z).symm (measurable_cell s z))]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [setIntegral_congr_fun (measurable_cell s z) (he z), setIntegral_const,
    measureReal_def, cell_measure hsr, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]

/-- Global cell integration gives a convergent lattice sum if the cell function is integrable. -/
public theorem hasSum_blockCellSite {r : ℝ} (hr : 0 < r) {F : Site → ℝ}
    (h : Integrable (fun u => F (blockCellSite r u))) :
    HasSum (fun x => r⁻¹ ^ 4 * F x) (∫ u, F (blockCellSite r u)) := by
  have hu : IntegrableOn (fun u => F (blockCellSite r u)) (⋃ x, cell r x) := h.integrableOn
  have hs := hasSum_integral_iUnion (measurable_cell r) (cells_disjoint r) hu
  rw [cells_cover, Measure.restrict_univ] at hs
  convert hs using 1
  funext x
  symm
  rw [setIntegral_congr_fun (measurable_cell r x) (g := fun _ => F x) (fun u hu => congrArg F hu),
    setIntegral_const, measureReal_def, cell_measure hr, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]

end Phi44.Proofs.BlockCells
