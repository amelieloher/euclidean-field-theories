module

public import Phi44Eps.Statements.Foundations.FndA.Calculus
public import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The cube `spaceCube z h` in coordinates

Lebesgue measure on the cube is the product of the Lebesgue measures on the three sides (`measurePreserving_cube`). This gives the volume of the cube and the integrals
of `y_k - z_k` (zero) and of `|y - z|²` (`h⁵/4`).
-/

public section

open MeasureTheory Set

namespace Phi44Eps.Proofs.FndCalculus

/-- Lebesgue measure on the side number `k` of the cube. -/
@[expose] noncomputable def sideMeasure (z : Space) (h : ℝ) (k : Fin 3) : Measure ℝ := volume.restrict (Icc (z k - h / 2) (z k + h / 2))

instance instSigmaFiniteSideMeasure (z : Space) (h : ℝ) (k : Fin 3) : SigmaFinite (sideMeasure z h k) := by
  unfold sideMeasure
  infer_instance

theorem isClosed_spaceCube (z : Space) (h : ℝ) : IsClosed (spaceCube z h) := by
  simp only [spaceCube, ofPred_forall]
  exact isClosed_iInter fun k => isClosed_le (by fun_prop) continuous_const

theorem isCompact_spaceCube (z : Space) (h : ℝ) : IsCompact (spaceCube z h) := by
  have e : spaceCube z h = WithLp.toLp 2 '' (univ.pi fun k : Fin 3 => Icc (z k - h / 2) (z k + h / 2)) := by
    ext y
    simp only [spaceCube, mem_ofPred_eq, mem_image, mem_pi, mem_univ, true_imp_iff, abs_le, mem_Icc]
    constructor
    · intro hy
      exact ⟨WithLp.ofLp y, fun k => ⟨by linarith [(hy k).1], by linarith [(hy k).2]⟩, rfl⟩
    · rintro ⟨x, hx, rfl⟩ k
      exact ⟨by linarith [(hx k).1], by linarith [(hx k).2]⟩
  rw [e]
  exact (isCompact_univ_pi fun _ => isCompact_Icc).image (PiLp.continuous_toLp 2 _)

theorem measurePreserving_cube (z : Space) (h : ℝ) :
    MeasurePreserving (WithLp.toLp 2 : (Fin 3 → ℝ) → Space) (Measure.pi (sideMeasure z h)) (volume.restrict (spaceCube z h)) := by
  have h1 := (PiLp.volume_preserving_toLp (Fin 3)).restrict_preimage (isClosed_spaceCube z h).measurableSet
  have e : (WithLp.toLp 2 : (Fin 3 → ℝ) → Space) ⁻¹' spaceCube z h = univ.pi fun k => Icc (z k - h / 2) (z k + h / 2) := by
    ext y
    simp only [spaceCube, mem_preimage, mem_ofPred_eq, mem_pi, mem_univ, true_imp_iff, abs_le, mem_Icc]
    exact forall_congr' fun k => ⟨fun hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩, fun hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩
  rw [e, volume_pi, Measure.restrict_pi_pi] at h1
  exact h1

/-- The integral over the cube of a function of one coordinate. -/
theorem integral_cube_coord (z : Space) {h : ℝ} (hh : 0 ≤ h) (φ : ℝ → ℝ) (k : Fin 3) :
    ∫ y in spaceCube z h, φ (y k) = h ^ 2 * ∫ t in (z k - h / 2)..(z k + h / 2), φ t := by
  have h1 := (measurePreserving_cube z h).integral_comp (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableEmbedding fun y => φ (y k)
  have h2 := integral_fintype_prod_eq_prod (𝕜 := ℝ) (μ := sideMeasure z h) fun i t => if i = k then φ t else 1
  have h3 : ∀ y : Fin 3 → ℝ, (∏ i, if i = k then φ (y i) else 1) = φ (y k) := fun y => by simp
  have h4 : ∀ i, ∫ t, (if i = k then φ t else 1) ∂sideMeasure z h i =
      if i = k then ∫ t in (z k - h / 2)..(z k + h / 2), φ t else h := by
    intro i
    split_ifs with hi
    · subst hi
      rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc, sideMeasure]
    · simp only [sideMeasure, integral_const, smul_eq_mul, mul_one, measureReal_restrict_apply_univ, Real.volume_real_Icc]
      rw [max_eq_left (by linarith)]
      ring
  rw [← h1]
  simp only [h3, h4] at h2
  rw [h2, Finset.prod_ite, Finset.prod_const, Finset.prod_const, Finset.filter_eq' Finset.univ k, ite_eq_left (Finset.mem_univ k),
    Finset.filter_ne' Finset.univ k, Finset.card_erase_of_mem (Finset.mem_univ k)]
  simp [mul_comm]

theorem volume_real_cube (z : Space) {h : ℝ} (hh : 0 ≤ h) : volume.real (spaceCube z h) = h ^ 3 := by
  have := integral_cube_coord z hh (fun _ => 1) 0
  simp only [integral_const, smul_eq_mul, mul_one, measureReal_restrict_apply_univ, intervalIntegral.integral_const] at this
  rw [this]
  ring

theorem integral_cube_sub (z : Space) {h : ℝ} (hh : 0 ≤ h) (k : Fin 3) : ∫ y in spaceCube z h, (y k - z k) = 0 := by
  rw [integral_cube_coord z hh (fun t => t - z k) k, intervalIntegral.integral_comp_sub_right (fun t => t), integral_id]
  ring

theorem integral_cube_sub_sq (z : Space) {h : ℝ} (hh : 0 ≤ h) (k : Fin 3) : ∫ y in spaceCube z h, (y k - z k) ^ 2 = h ^ 5 / 12 := by
  rw [integral_cube_coord z hh (fun t => (t - z k) ^ 2) k, intervalIntegral.integral_comp_sub_right (fun t => t ^ 2), integral_pow]
  ring

theorem integral_cube_norm_sq (z : Space) {h : ℝ} (hh : 0 ≤ h) : ∫ y in spaceCube z h, ‖y - z‖ ^ 2 = h ^ 5 / 4 := by
  simp only [EuclideanSpace.norm_sq_eq, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  rw [integral_finsetSum _ fun k _ => (Continuous.continuousOn (by fun_prop)).integrableOn_compact (isCompact_spaceCube z h)]
  simp only [integral_cube_sub_sq z hh, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  ring

theorem integral_cube_linear (z : Space) {h : ℝ} (hh : 0 ≤ h) (L : Space →L[ℝ] ℝ) : ∫ y in spaceCube z h, L (y - z) = 0 := by
  have e : ∀ y : Space, L (y - z) = ∑ k, (y k - z k) * L (EuclideanSpace.single k 1) := fun y => by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr (y - z)]
    simp
  simp only [e]
  rw [integral_finsetSum _ fun k _ => (Continuous.continuousOn (by fun_prop)).integrableOn_compact (isCompact_spaceCube z h)]
  simp only [integral_mul_const, integral_cube_sub z hh, zero_mul, Finset.sum_const_zero]

end Phi44Eps.Proofs.FndCalculus
