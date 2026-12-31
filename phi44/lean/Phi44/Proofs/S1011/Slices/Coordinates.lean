module

public import Phi44.Proofs.S1011.Slices.Localization
import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

/-!
# Fundamental domains for the slice coordinates

The diagonal change of variables uses twice the transverse coordinate, so
its matrix has determinant of absolute value one. The image of the half-open
box is a fundamental domain for the original periods (paper, line 3157).
-/

noncomputable section

open MeasureTheory Set Filter
open scoped Matrix

namespace Phi44.Proofs.Poisson


/-- The period lattice `(2πℤ)⁴`. -/
def momentumPeriods : AddSubgroup (Fin 4 → ℝ) :=
  AddSubgroup.pi Set.univ fun _ => AddSubgroup.zmultiples (2 * Real.pi)

theorem mem_momentumPeriods {g : Fin 4 → ℝ} :
    g ∈ momentumPeriods ↔ ∃ m : Fin 4 → ℤ, g = fun i => (m i : ℝ) * (2 * Real.pi) := by
  simp only [momentumPeriods, AddSubgroup.mem_pi, Set.mem_univ, true_implies,
    AddSubgroup.mem_zmultiples_iff, zsmul_eq_mul]
  constructor
  · intro h
    choose m hm using h
    exact ⟨m, funext fun i => (hm i).symm⟩
  · rintro ⟨m, rfl⟩ i
    exact ⟨m i, rfl⟩

theorem momentumPeriods_countable : Countable momentumPeriods := by
  have hs : Function.Surjective (fun m : Fin 4 → ℤ =>
      (⟨fun i => (m i : ℝ) * (2 * Real.pi), mem_momentumPeriods.2 ⟨m, rfl⟩⟩ : momentumPeriods)) := by
    rintro ⟨g, hg⟩
    obtain ⟨m, rfl⟩ := mem_momentumPeriods.1 hg
    exact ⟨m, rfl⟩
  exact hs.countable

/-- Two points of `[-π, π)` differing by an integer multiple of `2π` coincide. -/
theorem period_rep_unique {y : ℝ} {n : ℤ} (h1 : y ∈ Ico (-Real.pi) Real.pi)
    (h2 : (n : ℝ) * (2 * Real.pi) + y ∈ Ico (-Real.pi) Real.pi) : n = 0 := by
  obtain ⟨h1a, h1b⟩ := h1
  obtain ⟨h2a, h2b⟩ := h2
  have hpi := Real.pi_pos
  have hlt : (n : ℝ) < 1 := by
    refine lt_of_not_ge fun h => ?_
    nlinarith
  have hgt : (-1 : ℝ) < n := by
    refine lt_of_not_ge fun h => ?_
    nlinarith
  have h3 : n < 1 := by exact_mod_cast hlt
  have h4 : -1 < n := by exact_mod_cast hgt
  omega

/-- The representative of `y` in `[-π, π)`. -/
theorem period_rep_exists (y : ℝ) :
    ∃ n : ℤ, (n : ℝ) * (2 * Real.pi) + y ∈ Ico (-Real.pi) Real.pi := by
  refine ⟨-toIcoDiv Real.two_pi_pos (-Real.pi) y, ?_⟩
  have h := sub_toIcoDiv_zsmul_mem_Ico Real.two_pi_pos (-Real.pi) y
  rw [zsmul_eq_mul] at h
  have he : -Real.pi + 2 * Real.pi = Real.pi := by ring
  rw [he] at h
  push_cast
  convert h using 1
  ring

/-- A criterion for fundamental domains of the period lattice. -/
theorem isFundamentalDomain_of_reps {S : Set (Fin 4 → ℝ)} (hS : MeasurableSet S)
    (hex : ∀ x, ∃ m : Fin 4 → ℤ, (fun i => (m i : ℝ) * (2 * Real.pi)) + x ∈ S)
    (huniq : ∀ x (m : Fin 4 → ℤ), x ∈ S → (fun i => (m i : ℝ) * (2 * Real.pi)) + x ∈ S → m = 0) :
    IsAddFundamentalDomain momentumPeriods S volume := by
  refine IsAddFundamentalDomain.mk' hS.nullMeasurableSet fun x => ?_
  obtain ⟨m, hm⟩ := hex x
  refine ⟨⟨_, mem_momentumPeriods.2 ⟨m, rfl⟩⟩, hm, ?_⟩
  rintro ⟨g, hg⟩ hgS
  obtain ⟨m', rfl⟩ := mem_momentumPeriods.1 hg
  have hgS' : (fun i => (m' i : ℝ) * (2 * Real.pi)) + x ∈ S := hgS
  have h := huniq _ (m' - m) hm (by
    convert hgS' using 1
    funext i
    simp only [Pi.add_apply, Pi.sub_apply, Int.cast_sub]
    ring)
  have : m' = m := by
    funext i
    have := congrFun h i
    simp only [Pi.sub_apply, Pi.zero_apply] at this
    omega
  subst this
  rfl

theorem fourierBox_fundamental : IsAddFundamentalDomain momentumPeriods (fourierBox 4) volume := by
  refine isFundamentalDomain_of_reps (measurableSet_fourierBox 4) (fun x => ?_) (fun x m hx hm => ?_)
  · choose m hm using fun i => period_rep_exists (x i)
    exact ⟨m, fun i _ => hm i⟩
  · funext i
    exact period_rep_unique (hx i (mem_univ _)) (hm i (mem_univ _))

/-! ### The diagonal coordinates -/

/-- `L(t, w, u₁, u₂) = (t + w/2, t - w/2, u₁, u₂)`. -/
@[expose] public def diagCoordinates (x : Fin 4 → ℝ) : Fin 4 → ℝ := ![x 0 + x 1 / 2, x 0 - x 1 / 2, x 2, x 3]

/-- The inverse `(p₀, p₁, p₂, p₃) ↦ ((p₀ + p₁)/2, p₀ - p₁, p₂, p₃)`. -/
def diagCoordinatesInv (y : Fin 4 → ℝ) : Fin 4 → ℝ := ![(y 0 + y 1) / 2, y 0 - y 1, y 2, y 3]

/-- The matrix of `L`. -/
def diagCoordinateMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 1 / 2, 0, 0; 1, -1 / 2, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]

theorem diagCoordinates_eq_mulVec (x : Fin 4 → ℝ) : diagCoordinates x = diagCoordinateMatrix *ᵥ x := by
  funext i
  fin_cases i <;>
    simp [diagCoordinates, diagCoordinateMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring

theorem diagCoordinatesInv_eq_mulVec (y : Fin 4 → ℝ) :
    diagCoordinatesInv y = (!![1 / 2, 1 / 2, 0, 0; 1, -1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] :
      Matrix (Fin 4) (Fin 4) ℝ) *ᵥ y := by
  funext i
  fin_cases i <;>
    simp [diagCoordinatesInv, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring

theorem diagCoordinatesInv_diag (x : Fin 4 → ℝ) : diagCoordinatesInv (diagCoordinates x) = x := by
  funext i
  fin_cases i <;> simp [diagCoordinatesInv, diagCoordinates]

theorem diagCoordinates_diagInv (y : Fin 4 → ℝ) : diagCoordinates (diagCoordinatesInv y) = y := by
  funext i
  fin_cases i <;> simp [diagCoordinatesInv, diagCoordinates] <;> ring

theorem measurable_diagCoordinates : Measurable diagCoordinates := by
  have : diagCoordinates = fun x => diagCoordinateMatrix *ᵥ x := funext diagCoordinates_eq_mulVec
  rw [this]
  exact (continuous_const.matrix_mulVec continuous_id).measurable

theorem measurable_diagCoordinatesInv : Measurable diagCoordinatesInv := by
  have : diagCoordinatesInv = fun y => (!![1 / 2, 1 / 2, 0, 0; 1, -1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] :
    Matrix (Fin 4) (Fin 4) ℝ) *ᵥ y := funext diagCoordinatesInv_eq_mulVec
  rw [this]
  exact (continuous_const.matrix_mulVec continuous_id).measurable

/-- `L` as a measurable equivalence. -/
def diagCoordinateEquiv : (Fin 4 → ℝ) ≃ᵐ (Fin 4 → ℝ) where
  toFun := diagCoordinates
  invFun := diagCoordinatesInv
  left_inv := diagCoordinatesInv_diag
  right_inv := diagCoordinates_diagInv
  measurable_toFun := measurable_diagCoordinates
  measurable_invFun := measurable_diagCoordinatesInv

theorem diagCoordinateMatrix_det : diagCoordinateMatrix.det = -1 := by
  simp [diagCoordinateMatrix, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  norm_num

public theorem diagCoordinates_measurePreserving : MeasurePreserving diagCoordinates volume volume := by
  refine ⟨measurable_diagCoordinates, ?_⟩
  have h := Real.map_matrix_volume_pi_eq_smul_volume_pi
    (M := diagCoordinateMatrix) (by rw [diagCoordinateMatrix_det]; norm_num)
  rw [diagCoordinateMatrix_det] at h
  have he : (diagCoordinates : (Fin 4 → ℝ) → Fin 4 → ℝ) = Matrix.toLin' diagCoordinateMatrix := by
    funext x
    rw [Matrix.toLin'_apply, diagCoordinates_eq_mulVec]
  rw [he, h]
  norm_num

/-- The sheared box `L([-π, π)⁴)` is a fundamental domain of `(2πℤ)⁴`. -/
theorem diag_fundamental :
    IsAddFundamentalDomain momentumPeriods (diagCoordinatesInv ⁻¹' fourierBox 4) volume := by
  have hmem (y : Fin 4 → ℝ) : y ∈ diagCoordinatesInv ⁻¹' fourierBox 4 ↔
      (y 0 + y 1) / 2 ∈ Ico (-Real.pi) Real.pi ∧ y 0 - y 1 ∈ Ico (-Real.pi) Real.pi ∧
        y 2 ∈ Ico (-Real.pi) Real.pi ∧ y 3 ∈ Ico (-Real.pi) Real.pi := by
    simp only [Set.mem_preimage, fourierBox, Set.mem_pi, Set.mem_univ, true_implies,
      Fin.forall_fin_succ, diagCoordinatesInv]
    simp
  refine isFundamentalDomain_of_reps (measurable_diagCoordinatesInv (measurableSet_fourierBox 4)) (fun x => ?_)
    (fun x m hx hm => ?_)
  · obtain ⟨d, hd⟩ := period_rep_exists (x 0 - x 1)
    obtain ⟨k, hk⟩ := period_rep_exists ((x 0 + x 1) / 2 + d * Real.pi)
    obtain ⟨n2, hn2⟩ := period_rep_exists (x 2)
    obtain ⟨n3, hn3⟩ := period_rep_exists (x 3)
    refine ⟨![d + k, k, n2, n3], (hmem _).2 ⟨?_, ?_, ?_, ?_⟩⟩
    · convert hk using 1
      simp only [Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      push_cast
      ring
    · convert hd using 1
      simp only [Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      push_cast
      ring
    · simpa using hn2
    · simpa using hn3
  · rw [hmem] at hx hm
    obtain ⟨h0, h1, h2, h3⟩ := hx
    obtain ⟨g0, g1, g2, g3⟩ := hm
    simp only [Pi.add_apply] at g0 g1 g2 g3
    have e1 : m 0 - m 1 = 0 := period_rep_unique h1 (by
      convert g1 using 1; push_cast; ring)
    have e1' : m 1 = m 0 := by omega
    have e0 : m 0 = 0 := period_rep_unique h0 (by
      convert g0 using 1; rw [e1']; ring)
    have e2 : m 2 = 0 := period_rep_unique h2 (by convert g2 using 1)
    have e3 : m 3 = 0 := period_rep_unique h3 (by convert g3 using 1)
    funext i
    fin_cases i
    · exact e0
    · change m 1 = 0
      omega
    · exact e2
    · exact e3

/-- **The diagonal change of variables**: for `G` periodic under `(2πℤ)⁴` and integrable on the
box, `G ∘ L` is integrable on the box with the same integral. -/
public theorem diagonal_change {G : (Fin 4 → ℝ) → ℂ}
    (hper : ∀ (m : Fin 4 → ℤ) x, G ((fun i => (m i : ℝ) * (2 * Real.pi)) + x) = G x)
    (hG : IntegrableOn G (fourierBox 4)) :
    IntegrableOn (fun p => G (diagCoordinates p)) (fourierBox 4) ∧
      ∫ p in fourierBox 4, G p = ∫ p in fourierBox 4, G (diagCoordinates p) := by
  have := momentumPeriods_countable
  have hinv : ∀ (g : momentumPeriods) x, G (g +ᵥ x) = G x := by
    rintro ⟨g, hg⟩ x
    obtain ⟨m, rfl⟩ := mem_momentumPeriods.1 hg
    exact hper m x
  have himg : diagCoordinates '' fourierBox 4 = diagCoordinatesInv ⁻¹' fourierBox 4 :=
    diagCoordinateEquiv.image_eq_preimage_symm _
  have hmp := diagCoordinates_measurePreserving
  have hemb : MeasurableEmbedding diagCoordinates := diagCoordinateEquiv.measurableEmbedding
  constructor
  · have h := (fourierBox_fundamental.integrableOn_iff diag_fundamental hinv).1 hG
    rw [← himg] at h
    exact (hmp.integrableOn_image hemb).1 h
  · rw [fourierBox_fundamental.setIntegral_eq diag_fundamental hinv, ← himg,
      hmp.setIntegral_image_emb hemb]


/-- Splitting the box integral along the first coordinate. -/
public theorem integral_box4_split {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : (Fin 4 → ℝ) → E}
    (hG : Integrable G (volume.restrict (fourierBox 4))) :
    Integrable (fun q : ℝ × (Fin 3 → ℝ) => G (Fin.cons q.1 q.2))
        (((volume : Measure ℝ).restrict (Ico (-Real.pi) Real.pi)).prod
          (volume.restrict (fourierBox 3))) ∧
      ∫ p in fourierBox 4, G p =
        ∫ u in fourierBox 3, ∫ t in Ico (-Real.pi) Real.pi, G (Fin.cons t u) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) 0
  have hmp : MeasurePreserving e volume ((volume : Measure ℝ).prod (volume : Measure (Fin 3 → ℝ))) := by
    have h := measurePreserving_piFinSuccAbove (fun _ : Fin 4 => (volume : Measure ℝ)) 0
    simpa only [volume_pi] using h
  set S : Set (ℝ × (Fin 3 → ℝ)) := Ico (-Real.pi) Real.pi ×ˢ fourierBox 3
  have hpre : e ⁻¹' S = fourierBox 4 := by
    ext p
    simp only [S, e, Set.mem_preimage, MeasurableEquiv.piFinSuccAbove_apply, Set.mem_prod,
      fourierBox, Set.mem_pi, Set.mem_univ, true_implies]
    constructor
    · rintro ⟨h0, h1⟩ i
      exact Fin.cases h0 (fun j => h1 j) i
    · intro h
      exact ⟨h 0, fun j => h j.succ⟩
  have hmp' : MeasurePreserving e (volume.restrict (fourierBox 4))
      (((volume : Measure ℝ).prod volume).restrict S) := by
    rw [← hpre]
    exact hmp.restrict_preimage_emb e.measurableEmbedding S
  have hsymm (q : ℝ × (Fin 3 → ℝ)) : e.symm q = Fin.cons q.1 q.2 := by
    simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
    change Fin.insertNth (α := fun _ => ℝ) 0 q.1 q.2 = _
    exact Fin.insertNth_zero' _ _
  have hint : Integrable (fun q : ℝ × (Fin 3 → ℝ) => G (Fin.cons q.1 q.2))
      (((volume : Measure ℝ).prod volume).restrict S) := by
    rw [← hmp'.integrable_comp_emb e.measurableEmbedding]
    refine hG.congr (Eventually.of_forall fun p => ?_)
    simp only [Function.comp_apply]
    rw [← hsymm, MeasurableEquiv.symm_apply_apply]
  have hprod : (((volume : Measure ℝ).restrict (Ico (-Real.pi) Real.pi)).prod
      (volume.restrict (fourierBox 3))) = (((volume : Measure ℝ).prod volume).restrict S) :=
    Measure.prod_restrict _ _
  refine ⟨hprod ▸ hint, ?_⟩
  have h1 : ∫ p in fourierBox 4, G p =
      ∫ q in S, G (Fin.cons q.1 q.2) ∂((volume : Measure ℝ).prod volume) := by
    rw [← hpre, ← hmp.setIntegral_preimage_emb e.measurableEmbedding]
    refine setIntegral_congr_fun (e.measurable (measurableSet_Ico.prod
      (measurableSet_fourierBox 3))) ?_
    intro p _
    simp only
    rw [← hsymm, MeasurableEquiv.symm_apply_apply]
  rw [h1, ← hprod, integral_prod_symm _ (hprod ▸ hint)]


end Phi44.Proofs.Poisson
