module

public import SigmaModel.Proofs.Drift.FiniteSide.Average
public import SigmaModel.Proofs.Drift.FiniteSide.HessianAlgebra
public import SigmaModel.Proofs.Drift.FiniteSide.Polynomial

/-!
# Splitting the averaged angle response in `DriftFiniteSide`

L2664–L2666. Linearity of the Hessian followed by the averaged response
permits termwise testing of finite sums and sums with finitely many folds.
-/

public section

namespace SigmaModel.DriftFiniteSide

open Classical

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- The angle Hessian paired against the squared displacements. -/
@[expose] noncomputable def angleResponse (d2 : G → ℝ) (f : (G → ℝ) → ℝ) : ℝ :=
  averageResponse d2 (fun x y => angleHessian f (Pi.single x 1) (Pi.single y 1))

theorem angleResponse_eq_average [DecidableEq G] (d2 : G → ℝ) (f : (G → ℝ) → ℝ) :
    angleResponse d2 f =
      averageResponse d2 (fun x y => angleHessian f (Pi.single x 1) (Pi.single y 1)) := by
  unfold angleResponse
  congr 1
  funext x y
  apply congrArg₂ (fun u v : G → ℝ => angleHessian f u v)
  · funext z
    by_cases hz : z = x <;> simp [hz]
  · funext z
    by_cases hz : z = y <;> simp [hz]

theorem angleResponse_scale (d2 : G → ℝ) {f : (G → ℝ) → ℝ}
    (hf : ContDiffAt ℝ 2 f 0) (c : ℝ) :
    angleResponse d2 (fun x => c * f x) = c * angleResponse d2 f := by
  simp only [angleResponse, angleHessian_scale hf, averageResponse]
  simp_rw [show ∀ d j : ℝ, d * (c * j) = c * (d * j) from fun d j => by ring,
    ← Finset.mul_sum]
  ring

theorem angleResponse_sum (d2 : G → ℝ) {I : Type*} (S : Finset I) {f : I → (G → ℝ) → ℝ}
    (hf : ∀ i ∈ S, ContDiffAt ℝ 2 (f i) 0) :
    angleResponse d2 (fun x => ∑ i ∈ S, f i x) = ∑ i ∈ S, angleResponse d2 (f i) := by
  unfold angleResponse averageResponse
  simp only [angleHessian_sum S hf, Finset.mul_sum]
  calc
    _ = ∑ x, ∑ i ∈ S, ∑ y, -(1 / 4) / Fintype.card G *
        (d2 (y - x) * angleHessian (f i) (Pi.single x 1) (Pi.single y 1)) :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

theorem angleResponse_sub (d2 : G → ℝ) {f g : (G → ℝ) → ℝ}
    (hf : ContDiffAt ℝ 2 f 0) (hg : ContDiffAt ℝ 2 g 0) :
    angleResponse d2 (fun x => f x - g x) = angleResponse d2 f - angleResponse d2 g := by
  simp only [angleResponse, averageResponse, angleHessian_sub hf hg, mul_sub,
    Finset.sum_sub_distrib]

theorem angleResponse_add (d2 : G → ℝ) {f g : (G → ℝ) → ℝ}
    (hf : ContDiffAt ℝ 2 f 0) (hg : ContDiffAt ℝ 2 g 0) :
    angleResponse d2 (fun x => f x + g x) = angleResponse d2 f + angleResponse d2 g := by
  simp only [angleResponse, averageResponse, angleHessian_add hf hg, mul_add,
    Finset.sum_add_distrib]

theorem angleResponse_const (d2 : G → ℝ) (c : ℝ) :
    angleResponse d2 (fun _ => c) = 0 := by
  simp only [angleResponse, angleHessian_constant, averageResponse, mul_zero,
    Finset.sum_const_zero]

theorem angleResponse_grouped {I A : Type*} [Fintype A] (d2 : G → ℝ) (π : I → A)
    {a : I → ℝ} (ha : Summable fun i => |a i|) (g : A → (G → ℝ) → ℝ)
    (hg : ∀ z, ContDiffAt ℝ 2 (g z) 0) :
    angleResponse d2 (fun x => ∑' i, a i * g (π i) x) =
      ∑' i, a i * angleResponse d2 (g (π i)) := by
  have he : (fun x => ∑' i, a i * g (π i) x) =
      fun x => ∑ i, (∑' j : {j : I // π j = i}, a j) * g i x :=
    funext fun x => tsum_group_by π a ha (fun z => g z x)
  rw [he, angleResponse_sum d2 Finset.univ (fun i _ => contDiffAt_const.mul (hg i)),
    tsum_group_by π a ha (fun z => angleResponse d2 (g z))]
  exact Finset.sum_congr rfl fun i _ => angleResponse_scale d2 (hg i) _

end SigmaModel.DriftFiniteSide
