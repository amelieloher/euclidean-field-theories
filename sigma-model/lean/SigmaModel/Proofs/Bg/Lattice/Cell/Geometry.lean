module

public import SigmaModel.Statements.Bg.Lattice.CellPoincare
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Geometry of the square cells

Area and grid partition facts for the cell estimates in Paper 1,
L7912–L7926, L7964, L8109 and L8280.
-/

public section

open MeasureTheory Set Function
open scoped ENNReal

namespace SigmaModel.Bg.Cell

theorem measurableSet_planeCell (a : Amb 2) (h : ℝ) : MeasurableSet (planeCell a h) := by
  rw [show planeCell a h = ⋂ i : Fin 2, (fun x : Amb 2 => x i) ⁻¹' Ico (a i) (a i + h) by
    ext x
    simp [planeCell]]
  exact MeasurableSet.iInter fun i =>
    (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) i).measurable measurableSet_Ico

theorem volume_rect (l u : Fin 2 → ℝ) :
    volume {x : Amb 2 | ∀ i, x i ∈ Ico (l i) (u i)} =
      ∏ i, ENNReal.ofReal (u i - l i) := by
  let S := univ.pi fun i => Ico (l i) (u i)
  rw [show {x : Amb 2 | ∀ i, x i ∈ Ico (l i) (u i)} =
    (@WithLp.ofLp 2 (Fin 2 → ℝ)) ⁻¹' S by ext x; simp [S]]
  rw [(PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage
    (MeasurableSet.pi countable_univ fun _ _ => measurableSet_Ico).nullMeasurableSet]
  rw [volume_pi_pi]
  simp_rw [Real.volume_Ico]

theorem volume_planeCell (a : Amb 2) {h : ℝ} (hh : 0 ≤ h) :
    volume (planeCell a h) = ENNReal.ofReal (h ^ 2) := by
  rw [show planeCell a h = {x : Amb 2 | ∀ i, x i ∈ Ico (a i) (a i + h)} from rfl,
    volume_rect]
  simp [← ENNReal.ofReal_pow hh, pow_two]

theorem volumeReal_planeCell (a : Amb 2) {h : ℝ} (hh : 0 ≤ h) :
    volume.real (planeCell a h) = h ^ 2 := by
  rw [measureReal_def, volume_planeCell a hh, ENNReal.toReal_ofReal (sq_nonneg h)]

theorem measurableSet_gridCell (a : Amb 2) (h : ℝ) (z : Lattice) :
    MeasurableSet (gridCell a h z) :=
  measurableSet_planeCell _ _

theorem mem_gridCell_iff (a x : Amb 2) {h : ℝ} (hh : 0 < h) (z : Lattice) :
    x ∈ gridCell a h z ↔ ∀ i, ⌊(x i - a i) / h⌋ = z i := by
  change (∀ i, a i + h * (z i : ℝ) ≤ x i ∧ x i < a i + h * (z i : ℝ) + h) ↔ _
  simp only [Int.floor_eq_iff, le_div_iff₀ hh, div_lt_iff₀ hh, add_mul, one_mul]
  constructor <;> intro H i <;> specialize H i <;>
    exact ⟨by linarith [H.1], by linarith [H.2]⟩

theorem disjoint_gridCell (a : Amb 2) {h : ℝ} (hh : 0 < h) :
    Pairwise (Disjoint on gridCell a h) := by
  intro z w hzw
  refine Set.disjoint_left.2 fun x hz hw => hzw ?_
  funext i
  exact ((mem_gridCell_iff a x hh z).mp hz i).symm.trans
    ((mem_gridCell_iff a x hh w).mp hw i)

theorem iUnion_gridCell (a : Amb 2) {h : ℝ} (hh : 0 < h) :
    (⋃ z, gridCell a h z) = Set.univ := by
  ext x
  simp only [mem_iUnion, mem_univ, iff_true]
  exact ⟨fun i => ⌊(x i - a i) / h⌋, (mem_gridCell_iff a x hh _).mpr fun _ => rfl⟩

theorem hasSum_gridIntegral (a : Amb 2) {h : ℝ} (hh : 0 < h)
    {f : Amb 2 → ℝ} (hf : Integrable f) :
    HasSum (fun z => ∫ x in gridCell a h z, f x) (∫ x, f x) := by
  simpa only [iUnion_gridCell a hh, Measure.restrict_univ] using
    hasSum_integral_iUnion (measurableSet_gridCell a h) (disjoint_gridCell a hh)
      hf.integrableOn

/-- Index of a child in the grid with side divided by `L`. -/
@[expose] def childIndex {L : ℕ} (z : Lattice) (k : Fin 2 → Fin L) : Lattice :=
  fun i => (L : ℤ) * z i + ((k i : ℕ) : ℤ)

theorem childIndex_injective {L : ℕ} (hL : 0 < L) :
    Function.Injective (fun p : Lattice × (Fin 2 → Fin L) => childIndex p.1 p.2) := by
  intro p q he
  have hL' : (0 : ℤ) < L := by exact_mod_cast hL
  have hcast (k : Fin L) : ((k : ℕ) : ℤ) < (L : ℤ) := by exact_mod_cast k.isLt
  have hk : p.2 = q.2 := by
    funext i
    have hi := congrArg (fun z : Lattice => z i % (L : ℤ)) he
    change ((L : ℤ) * p.1 i + ((p.2 i : ℕ) : ℤ)) % (L : ℤ) =
      ((L : ℤ) * q.1 i + ((q.2 i : ℕ) : ℤ)) % (L : ℤ) at hi
    rw [add_comm ((L : ℤ) * p.1 i), add_comm ((L : ℤ) * q.1 i),
      Int.add_mul_emod_self_left, Int.add_mul_emod_self_left,
      Int.emod_eq_of_lt (by positivity) (hcast (p.2 i)),
      Int.emod_eq_of_lt (by positivity) (hcast (q.2 i))] at hi
    exact Fin.ext (by exact_mod_cast hi)
  have hz : p.1 = q.1 := by
    funext i
    have hi := congrFun he i
    change (L : ℤ) * p.1 i + ((p.2 i : ℕ) : ℤ) =
      (L : ℤ) * q.1 i + ((q.2 i : ℕ) : ℤ) at hi
    rw [hk, add_left_inj] at hi
    exact mul_left_cancel₀ hL'.ne' hi
  exact Prod.ext hz hk

private theorem childLower (a : Amb 2) (h : ℝ) {L : ℕ} (hL : 0 < L)
    (z : Lattice) (k : Fin 2 → Fin L) (i : Fin 2) :
    a i + (h / L) * (childIndex z k i : ℝ) =
      a i + h * (z i : ℝ) + (h / L) * (k i : ℕ) := by
  have hL' : (L : ℝ) ≠ 0 := by positivity
  simp only [childIndex, Int.cast_add, Int.cast_mul, Int.cast_natCast]
  field_simp
  ring

theorem child_subset (a : Amb 2) {h : ℝ} (hh : 0 < h) {L : ℕ} (hL : 0 < L)
    (z : Lattice) (k : Fin 2 → Fin L) :
    gridCell a (h / L) (childIndex z k) ⊆ gridCell a h z := by
  intro x hx i
  have hd : 0 < h / (L : ℝ) := by positivity
  have hEq : h / (L : ℝ) * L = h := div_mul_cancel₀ _ (by positivity)
  have hlt : ((k i : ℕ) : ℝ) + 1 ≤ L := by exact_mod_cast (k i).isLt
  have hbot := mul_nonneg hd.le (Nat.cast_nonneg (k i : ℕ))
  have htop := mul_le_mul_of_nonneg_left hlt hd.le
  have hx := hx i
  change a i + (h / L) * (childIndex z k i : ℝ) ≤ x i ∧
    x i < a i + (h / L) * (childIndex z k i : ℝ) + h / L at hx
  rw [childLower a h hL] at hx
  change a i + h * (z i : ℝ) ≤ x i ∧ x i < a i + h * (z i : ℝ) + h
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

theorem iUnion_childCells (a : Amb 2) {h : ℝ} (hh : 0 < h) {L : ℕ} (hL : 0 < L)
    (z : Lattice) :
    (⋃ k : Fin 2 → Fin L, gridCell a (h / L) (childIndex z k)) = gridCell a h z := by
  refine Set.Subset.antisymm (iUnion_subset (child_subset a hh hL z)) ?_
  intro x hx
  let δ : ℝ := h / L
  have hd : 0 < δ := by dsimp [δ]; positivity
  have hEq : δ * L = h := div_mul_cancel₀ _ (by positivity)
  let t := fun i => (x i - (a i + h * (z i : ℝ))) / δ
  have hx' (i : Fin 2) : a i + h * (z i : ℝ) ≤ x i ∧
      x i < a i + h * (z i : ℝ) + h := hx i
  have ht (i : Fin 2) : 0 ≤ t i ∧ t i < L := by
    refine ⟨div_nonneg (sub_nonneg.mpr (hx' i).1) hd.le, (div_lt_iff₀ hd).2 ?_⟩
    rw [mul_comm (L : ℝ) δ, hEq]
    linarith [(hx' i).2]
  let k : Fin 2 → Fin L := fun i =>
    ⟨⌊t i⌋.toNat, by
      have he : (0 : ℤ) ≤ ⌊t i⌋ := Int.floor_nonneg.mpr (ht i).1
      have hu : ⌊t i⌋ < (L : ℤ) := Int.cast_lt.mp (by
        simpa only [Int.cast_natCast] using (Int.floor_le (t i)).trans_lt (ht i).2)
      omega⟩
  refine mem_iUnion.mpr ⟨k, fun i => ?_⟩
  have hk : ((k i : ℕ) : ℝ) = (⌊t i⌋ : ℤ) := by
    change ((⌊t i⌋.toNat : ℕ) : ℝ) = _
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (Int.floor_nonneg.mpr (ht i).1)]
  have hlow := (le_div_iff₀ hd).mp (Int.floor_le (t i))
  have hupp := (div_lt_iff₀ hd).mp (Int.lt_floor_add_one (t i))
  change a i + δ * (childIndex z k i : ℝ) ≤ x i ∧
    x i < a i + δ * (childIndex z k i : ℝ) + δ
  rw [childLower a h hL, hk]
  exact ⟨by linarith [hlow], by linarith [hupp]⟩

theorem finiteMeasure_planeCell (a : Amb 2) {h : ℝ} (hh : 0 ≤ h) :
    IsFiniteMeasure (volume.restrict (planeCell a h)) :=
  isFiniteMeasure_restrict.mpr (by rw [volume_planeCell a hh]; exact ENNReal.ofReal_ne_top)

theorem norm_sq_le_of_coords (v : Amb 2) {h : ℝ}
    (hv : ∀ i, |v i| ≤ h) : ‖v‖ ^ 2 ≤ 2 * h ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs]
  have h0 := pow_le_pow_left₀ (abs_nonneg _) (hv 0) 2
  have h1 := pow_le_pow_left₀ (abs_nonneg _) (hv 1) 2
  linarith

theorem norm_sq_sub_le {a x y : Amb 2} {h : ℝ}
    (hx : x ∈ planeCell a h) (hy : y ∈ planeCell a h) : ‖x - y‖ ^ 2 ≤ 2 * h ^ 2 := by
  refine norm_sq_le_of_coords _ fun i => abs_le.mpr ?_
  change -h ≤ x i - y i ∧ x i - y i ≤ h
  exact ⟨by linarith [(hx i).1, (hy i).2], by linarith [(hx i).2, (hy i).1]⟩

theorem integrableOn_planeCell_of_continuous {g : Amb 2 → ℝ} (hg : Continuous g)
    (a : Amb 2) {h : ℝ} (hh : 0 ≤ h) : IntegrableOn g (planeCell a h) := by
  refine (hg.continuousOn.integrableOn_compact (isCompact_closedBall a (2 * h))).mono_set ?_
  intro x hx
  have hb := norm_sq_le_of_coords (x - a) fun i => by
    change |x i - a i| ≤ h
    exact abs_le.mpr ⟨by linarith [(hx i).1], by linarith [(hx i).2]⟩
  rw [Metric.mem_closedBall, dist_eq_norm]
  nlinarith [norm_nonneg (x - a)]

theorem preimage_add_planeCell (a v : Amb 2) (h : ℝ) :
    (fun x => x + v) ⁻¹' planeCell a h = planeCell (a - v) h := by
  ext x
  change (∀ i, a i ≤ x i + v i ∧ x i + v i < a i + h) ↔
    ∀ i, a i - v i ≤ x i ∧ x i < a i - v i + h
  constructor <;> intro hx i <;> specialize hx i <;>
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

end SigmaModel.Bg.Cell



