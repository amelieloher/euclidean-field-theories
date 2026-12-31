module

public import SigmaModel.Proofs.Grad.MassPair.Summation
import SigmaModel.Proofs.Compact.LocalCentres.Pullback

/-!
# Integrating the fine mass and signed pair form for GradVelocityMassPair
The two velocity expansions and their covariance coefficient, P2:L3373–3379 and P2:L3411.
-/

@[expose] public section

namespace SigmaModel.GradVelocityMassPair

open Compact Grad MeasureTheory

noncomputable section

/-- The covariance increment contributed by one fine site after combining both expansions. -/
def covarianceDensity {X : Type*} [Fintype X] (W C : Matrix X X ℝ) (x : X) : ℝ :=
  -rowMass W x * C x x + (∑ y, W x y * (C x x + C y y - 2*C x y))/2

/-- Unit fine spins allow expansion of the normalized extension under the integral. -/
theorem integrate_forms {X Ω : Type*} [Fintype X] [MeasurableSpace Ω] {n : ℕ}
    (μ : Measure Ω) (W : Matrix X X ℝ) (q v : Ω → X → Amb n)
    (hq : ∀ z x, ‖q z x‖ = 1)
    (hv : ∀ x, Integrable (fun z => ‖v z x‖^2) μ)
    (hp : ∀ x y, Integrable (fun z => area (v z x) (q z y - q z x)) μ) :
    (∫ z, (∑ x, rowMass W x * ‖v z x‖^2) +
      normalizedExtension (fun Q => pairForm W Q (v z)) (q z) ∂μ) =
    (∑ x, rowMass W x * ∫ z, ‖v z x‖^2 ∂μ) +
      (∑ x, ∑ y, W x y * ∫ z, area (v z x) (q z y - q z x) ∂μ)/2 := by
  let Q (z : Ω) : Config X n := fun x => ⟨q z x, by
    rw [Metric.mem_sphere, dist_zero_right, hq]⟩
  have he (z : Ω) : normalizedExtension (fun Q => pairForm W Q (v z)) (q z) =
      (∑ x, ∑ y, W x y * area (v z x) (q z y - q z x))/2 := by
    change normalizedExtension (fun Q => pairForm W Q (v z)) (fun x => ↑(Q z x)) = _
    rw [CompactLocalCentres.normalizedExtension_coe]
    rfl
  simp_rw [he]
  have hm : Integrable (fun z => ∑ x, rowMass W x * ‖v z x‖^2) μ :=
    integrable_finsetSum _ (fun x _ => (hv x).const_mul _)
  have hi (x : X) : Integrable (fun z => ∑ y, W x y * area (v z x) (q z y - q z x)) μ :=
    integrable_finsetSum _ (fun y _ => (hp x y).const_mul _)
  rw [integral_add hm ((integrable_finsetSum _ (fun x _ => hi x)).div_const 2), integral_div,
    integral_finsetSum _ (fun x _ => (hv x).const_mul _), integral_finsetSum _ (fun x _ => hi x)]
  simp_rw [integral_const_mul _ (fun z => ‖v z _‖^2),
    integral_finsetSum _ (fun y _ => (hp _ y).const_mul _), integral_const_mul]

/-- Apply the positive mass to the one-site error and absolute weights to the pair error. -/
theorem integral_le {X Ω : Type*} [Fintype X] [MeasurableSpace Ω] {n : ℕ}
    (μ : Measure Ω) (W C : Matrix X X ℝ) (q v : Ω → X → Amb n)
    (a u : X → Amb n) (T e : X → ℝ) (k BW : ℝ) (R : X → X → ℝ)
    (hq : ∀ z x, ‖q z x‖ = 1) (he : ∀ x, 0 ≤ e x)
    (hm : ∀ x, 3/4 ≤ rowMass W x ∧ rowMass W x ≤ 5/4)
    (hw : ∀ x, ∑ y, |W x y| * R x y ≤ BW)
    (hv : ∀ x, Integrable (fun z => ‖v z x‖^2) μ ∧
      |(∫ z, ‖v z x‖^2 ∂μ) - (T x-k*C x x*‖u x‖^2)| ≤ e x)
    (hp : ∀ x y, Integrable (fun z => area (v z x) (q z y - q z x)) μ ∧
      |(∫ z, area (v z x) (q z y - q z x) ∂μ) -
        (area (u x) (a y-a x) + k*‖u x‖^2*(C x x + C y y - 2*C x y))| ≤ e x * R x y) :
    (∫ z, (∑ x, rowMass W x * ‖v z x‖^2) +
      normalizedExtension (fun Q => pairForm W Q (v z)) (q z) ∂μ) ≤
    (∑ x, rowMass W x * T x) + (∑ x, ∑ y, W x y * area (u x) (a y - a x))/2 +
      (∑ x, k*covarianceDensity W C x*‖u x‖^2) + (5/4+BW/2)*∑ x, e x := by
  rw [integrate_forms μ W q v hq (fun x => (hv x).1) (fun x y => (hp x y).1)]
  have h1 (x : X) : rowMass W x * (∫ z, ‖v z x‖^2 ∂μ) ≤
      rowMass W x * T x - k*rowMass W x*C x x*‖u x‖^2 + (5/4)*e x := by
    have h := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hv x).2)
      ((by norm_num : (0:ℝ) ≤ 3/4).trans (hm x).1)
    linarith [mul_le_mul_of_nonneg_right (hm x).2 (he x)]
  let V x y := C x x + C y y - 2*C x y
  have h2 (x : X) : (∑ y, W x y * ∫ z, area (v z x) (q z y - q z x) ∂μ) ≤
      (∑ y, W x y * area (u x) (a y-a x)) +
        (k*‖u x‖^2)*(∑ y, W x y * V x y) + e x * BW := by
    have h := (le_abs_self _).trans (abs_weighted_sum_le (W x) _ _ _ (he x)
      (fun y => (hp x y).2) (hw x))
    simp_rw [mul_add, Finset.sum_add_distrib,
      mul_left_comm (W x _) (k*‖u x‖^2), ← Finset.mul_sum] at h
    exact (sub_le_iff_le_add.mp h).trans_eq (by ring)
  have ha := Finset.sum_le_sum (s := Finset.univ) (fun x _ => h1 x)
  have hb := Finset.sum_le_sum (s := Finset.univ) (fun x _ => h2 x)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul] at ha hb
  have hc : (∑ x, k*covarianceDensity W C x*‖u x‖^2) =
      -(∑ x, k*rowMass W x*C x x*‖u x‖^2) +
        (∑ x, (k*‖u x‖^2)*(∑ y, W x y * V x y))/2 := by
    rw [← Finset.sum_neg_distrib, Finset.sum_div, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by dsimp [covarianceDensity, V]; ring
  rw [hc]
  linarith

end
end SigmaModel.GradVelocityMassPair
