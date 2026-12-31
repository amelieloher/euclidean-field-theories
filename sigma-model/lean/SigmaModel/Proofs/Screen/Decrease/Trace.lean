module
public import SigmaModel.Proofs.FormCalc.Cost.Box
public import SigmaModel.Proofs.FormCalc.Cost.Residual
public import SigmaModel.Proofs.Screen.Interior.Averages
public import SigmaModel.Proofs.Screen.Interior.Geometry
public import SigmaModel.Proofs.Bg.Forms.FibreFields.Measurable

/-! Reduction to one coordinate plane and the minimum allowed radius (L6003 and L6078). -/

public section
open MeasureTheory
open scoped ENNReal InnerProductSpace
namespace SigmaModel.ScreenDecrease
open Bg FormCalc ScreenInterior

theorem plane_skew {n : ℕ} (A : Fin n × Fin n) :
    (planeGen A.1 A.2).transpose = -planeGen A.1 A.2 := by
  simp [planeGen, Matrix.transpose_sub, Matrix.transpose_single, neg_sub]

theorem box_pair_integrable {n t w : ℕ} (hn : 0 < n)
    (β h : ℝ) (X : Finset (Site t w)) (A : Matrix (Fin n) (Fin n) ℝ)
    (μ : Measure (Config (Site t w) n)) [IsFiniteMeasure μ] :
    Integrable (fun η => ‖boxPair β h X (rotArr (𝕜 := ℝ) (fun _ => 1) (fun _ => A)) η‖ ^ 2) μ := by
  exact (memLp_two_iff_integrable_sq
    (rotation_measurable FibreMeasurable.proof hn β h X A (fun _ => 1)
      (fun _ => 1)).1.aestronglyMeasurable).1
    (rotation_memLp FibreMeasurable.proof hn β h X A (fun _ => 1) μ)

theorem cost_plane_average {n t w : ℕ} (hn : 0 < n) {β h H : ℝ}
    (hβ : 0 < β) (hh : 0 < h) (hH : h ≤ H)
    (X : Finset (Site t w)) (hX : X.Nonempty) (A : Fin n × Fin n)
    (μ : Measure (Config (Site t w) n)) [IsFiniteMeasure μ] :
    Integrable (fun η => rotCost (condLaw β X η) (β / H^2) (planeGen A.1 A.2)) μ ∧
    (∫ η, β * rotCost (condLaw β X η) (β / H^2) (planeGen A.1 A.2) ∂μ) ≤
      β / X.card *
        ∫ η, ‖boxPair β h X (rotArr (𝕜 := ℝ) (fun _ => 1)
          (fun _ => planeGen A.1 A.2)) η‖ ^ 2 ∂μ := by
  let R := planeGen A.1 A.2
  let U := rotArr (𝕜 := ℝ) (fun _ : Site t w => 1) (fun _ => R)
  let m (s : ℝ) (η : Config (Site t w) n) := ‖boxPair β s X U η‖ ^ 2
  have hc : (0 : ℝ) < X.card := by exact_mod_cast Finset.card_pos.mpr hX
  have hnorm (s : ℝ) (hs : 0 < s) (η : Config (Site t w) n) :
      rotCost (condLaw β X η) (β / s^2) R = m s η / X.card := by
    have he := (BoxCost.proof n t w hn β s hβ hs X hX η R (plane_skew A)).2.1
    exact (eq_div_iff hc.ne').mpr (by simpa only [mul_comm] using he)
  have hm (η : Config (Site t w) n) : m H η ≤ m h η := by
    let ν := condLaw β X η
    let := isProbabilityMeasure_condLaw hn β X η
    exact (CostLimit.proof ℝ X n 1 ν (boxCls β X U η)).1
      (show h / √β ∈ Set.Ioi 0 from div_pos hh (Real.sqrt_pos.2 hβ))
      (show H / √β ∈ Set.Ioi 0 from div_pos (hh.trans_le hH) (Real.sqrt_pos.2 hβ))
      (div_le_div_of_nonneg_right hH (Real.sqrt_nonneg _))
  have hi (s : ℝ) : Integrable (m s) μ := box_pair_integrable hn β s X R μ
  change Integrable (fun η => rotCost (condLaw β X η) (β / H^2) R) μ ∧
    (∫ η, β * rotCost (condLaw β X η) (β / H^2) R ∂μ) ≤ β / X.card * ∫ η, m h η ∂μ
  simp_rw [hnorm H (hh.trans_le hH)]
  refine ⟨(hi H).div_const _, ?_⟩
  calc
    _ = β / X.card * ∫ η, m H η ∂μ := by
      simp_rw [show ∀ z : ℝ, β * (z / X.card) = β / X.card * z from fun z => by ring,
        integral_const_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (integral_mono (hi H) (hi h) hm) (by positivity)

/-- A bound for the averaged cost of every coordinate plane yields the trace bound. -/
theorem trace_average {n t w : ℕ} (hn : 0 < n) {β h H C : ℝ}
    (hβ : 0 < β) (hh : 0 < h) (hH : h ≤ H)
    (X : Finset (Site t w)) (hX : X.Nonempty)
    (μ : Measure (Config (Site t w) n)) [IsFiniteMeasure μ]
    (hplane : ∀ A ∈ planes n,
      (∫ η, ‖boxPair β h X (rotArr (𝕜 := ℝ) (fun _ => 1)
        (fun _ => planeGen A.1 A.2)) η‖ ^ 2 ∂μ) ≤ C * X.card / β) :
    (∫ η, β * traceCost (condLaw β X η) (β / H^2) ∂μ) ≤ (planes n).card * C := by
  have hc : (0 : ℝ) < X.card := by exact_mod_cast Finset.card_pos.mpr hX
  simp only [traceCost, Finset.mul_sum]
  rw [integral_finsetSum _ fun A _ => ((cost_plane_average hn hβ hh hH X hX A μ).1).const_mul β]
  calc
    _ ≤ ∑ A ∈ planes n, C := by
      apply Finset.sum_le_sum
      intro A hA
      refine (cost_plane_average hn hβ hh hH X hX A μ).2.trans ?_
      calc
        _ ≤ β / X.card * (C * X.card / β) :=
          mul_le_mul_of_nonneg_left (hplane A hA) (by positivity)
        _ = C := by field_simp
    _ = _ := by simp

end SigmaModel.ScreenDecrease
