module

public import SigmaModel.Proofs.Grad.PositiveForms.Geometry
public import SigmaModel.Proofs.Grad.PositiveForms.Moments
public import SigmaModel.Proofs.Compact.LocalCentres.Pullback

/-!
# Summation over the fine grid for GradVelocityPositiveForms
P2:L3434–3445. Sum over the directed neighbour set and convert the ambient
chart integral to the two positive forms.
-/

public section

open MeasureTheory

namespace SigmaModel.GradVelocityPositiveForms

open Compact Grad Bg

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {R n : ℕ} [NeZero R]

theorem chord_moment {q : Ω → Site R R → Amb n} (x : Site R R) {N A : ℝ}
    (hq : ∀ y, Measurable (fun z => q z y)) (hA : 0 ≤ A)
    (hdegree : ((Finset.univ.filter fun y => siteDist x y = 1).card : ℝ) ≤ N)
    (h : ∀ y, siteDist x y = 1 → MomentBound μ 5 (fun z => q z y - q z x) A) :
    MomentBound μ 5 (fun z => edgeVariation (q z) x) (N * A) := by
  classical
  let s := Finset.univ.filter (fun y => siteDist x y = 1)
  have hM : Measurable (fun z => edgeVariation (q z) x) := by
    unfold edgeVariation
    simp only [← Finset.sum_filter]
    exact Real.continuous_sqrt.measurable.comp
      (Finset.measurable_sum _ (fun y _ => ((hq y).sub (hq x)).norm.pow_const 2))
  have hsum := MomentBound.sum (μ := μ) (s := s) (p := 5)
    (f := fun y z => ‖q z y - q z x‖) (A := fun _ => A)
    (fun y hy => (h y (Finset.mem_filter.mp hy).2).norm) (by norm_num)
  refine (hsum.dominated hM.aestronglyMeasurable (fun z => ?_)).mono ?_
  · rw [edgeVariation, Real.norm_of_nonneg (Real.sqrt_nonneg _), ← Finset.sum_filter,
      Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
    refine Real.sqrt_le_left (Finset.sum_nonneg fun _ _ => norm_nonneg _) |>.mpr ?_
    rw [sq, Finset.sum_mul]
    refine Finset.sum_le_sum fun y hy => ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (s := s) (f := fun i => ‖q z i - q z x‖)
        (fun _ _ => norm_nonneg _) hy) (norm_nonneg _)
  · simpa only [Finset.sum_const, nsmul_eq_mul, s] using mul_le_mul_of_nonneg_right hdegree hA

theorem sum_positive_forms (q v : Ω → Site R R → Amb n) (K N : ℝ)
    (e s : Site R R → ℝ) (hK : 0 ≤ K) (he : ∀ x, 0 ≤ e x)
    (hq : ∀ z x, ‖q z x‖ = 1)
    (hdeg : ∀ x : Site R R, ((Finset.univ.filter fun y => siteDist x y = 1).card : ℝ) ≤ N)
    (hEdge : ∀ x y, siteDist x y = 1 →
      Integrable (fun z => ‖projection (q z x) (v z y - v z x)‖^2) μ ∧
      (∫ z, ‖projection (q z x) (v z y - v z x)‖^2 ∂μ) ≤ e x)
    (hChord : ∀ x, Integrable (fun z => edgeVariation (q z) x ^ Compact.p * ‖v z x‖^2) μ ∧
      (∫ z, edgeVariation (q z) x ^ Compact.p * ‖v z x‖^2 ∂μ) ≤ s x) :
    (∫ z, normalizedExtension (fun Q => K * edgeForm Q (v z) + chordForm Q (v z)) (q z) ∂μ)
      ≤ K * N * (∑ x, e x) + ∑ x, s x := by
  classical
  let F := fun (x y : Site R R) (z : Ω) => ‖projection (q z x) (v z y - v z x)‖^2
  let G := fun (x : Site R R) (z : Ω) => edgeVariation (q z) x ^ Compact.p * ‖v z x‖^2
  let D := fun x : Site R R => Finset.univ.filter fun y : Site R R => siteDist x y = 1
  have hInt (x : Site R R) (y : Site R R) (hy : y ∈ D x) : Integrable (F x y) μ :=
    (hEdge x y (Finset.mem_filter.mp hy).2).1
  have hIF (x : Site R R) : Integrable (fun z => ∑ y ∈ D x, F x y z) μ :=
    integrable_finsetSum _ (hInt x)
  have hIG : Integrable (fun z => ∑ x, G x z) μ :=
    integrable_finsetSum _ (fun x _ => (hChord x).1)
  have hEq : (fun z => normalizedExtension (fun Q => K * edgeForm Q (v z) +
      chordForm Q (v z)) (q z)) =
      fun z => K * (∑ x, ∑ y ∈ D x, F x y z) + ∑ x, G x z := by
    funext z
    let Q : Config (Site R R) n := fun x => ⟨q z x, mem_sphere_zero_iff_norm.mpr (hq z x)⟩
    change normalizedExtension _ (fun x => (Q x : Amb n)) = _
    rw [CompactLocalCentres.normalizedExtension_coe]
    simp only [edgeForm, chordForm, projectedEdge, F, G, D, Finset.sum_filter,
      projection_apply]
    rfl
  rw [hEq, integral_add ((integrable_finsetSum _ fun x _ => hIF x).const_mul K) hIG,
    integral_const_mul, integral_finsetSum _ (fun x _ => hIF x),
    integral_finsetSum _ (fun x _ => (hChord x).1), mul_assoc]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ hK)
    (Finset.sum_le_sum (fun x _ => (hChord x).2))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [integral_finsetSum _ (hInt x)]
  calc
    _ ≤ ∑ _y ∈ D x, e x := Finset.sum_le_sum (fun y hy => (hEdge x y (Finset.mem_filter.mp hy).2).2)
    _ ≤ _ := by simpa only [Finset.sum_const, nsmul_eq_mul, D] using
      mul_le_mul_of_nonneg_right (hdeg x) (he x)

end SigmaModel.GradVelocityPositiveForms
