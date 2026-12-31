module

public import SigmaModel.Proofs.Drift.FiniteSide.Alignment
public import SigmaModel.Proofs.Model.Plane.StepGeometrySeries
import SigmaModel.Proofs.Obs.Classes.SquareTorus

/-!
# The finite kinetic form in `DriftFiniteSide`

L2664 uses the quadratic branch of the energy. The root identity of L932–L946
can be applied coordinatewise to the spins on this branch.
-/

public section

namespace SigmaModel.DriftFiniteSide

open scoped Matrix

private theorem apply_coordinate {n L : ℕ} [NeZero L] {φ : ℝ → ℝ} {C : ℝ}
    {S : StepGeometry} (hS : S.IsValid φ L C) (i : ℕ) (f : Bond 0)
    (q : Config (Site 0 0) n) (a : Fin n) :
    (S.apply i (bondDiff q) f) a = S.apply i (fun e => (bondDiff q e) a) f := by
  have hB (e : Bond 0) : ‖bondDiff q e‖ ≤ 2 := by
    exact (norm_sub_le _ _).trans_eq (by simp; norm_num)
  have hs := (StepGeometrySeries.proof (Amb n) S φ L C hS i f (bondDiff q) 2 hB).2
  let P : Amb n →L[ℝ] ℝ := EuclideanSpace.proj a
  change P (∑' y, ∑ ν, S.edge i y f.2 ν • bondDiff q (f.1 + y, ν)) = _
  rw [P.map_tsum hs]
  simp only [StepGeometry.apply, map_sum, map_smul, P]
  rfl

theorem square_bareEnergy_eq_gram {n L w : ℕ} [NeZero L] [NeZero w]
    {φ : ℝ → ℝ} {C : ℝ} {S : StepGeometry} (hS : S.IsValid φ L C)
    (i : ℕ) (hw : 3 ≤ w) (q : Config (Site w w) n) :
    bareEnergy (Periods.square w w) S i q =
      (∑ a : Fin n, (fun x => (q x : Amb n) a) ⬝ᵥ
        (freeKernel φ L w i *ᵥ (fun x => (q x : Amb n) a))) / 2 := by
  let T := Periods.square w w
  let q' (a : Fin n) (x : Site w w) := (q x : Amb n) a
  have hline (f : Bond w) :
      S.c₀ * ‖T.diff q f‖ ^ 2 +
          ‖S.apply i (bondDiff (T.extend q)) (T.liftBond f)‖ ^ 2 =
      ∑ a : Fin n, (S.c₀ * (q' a f.tip - q' a f.1) ^ 2 +
        S.apply i (fun e' : Bond 0 => q' a (toTorus w e'.tip) - q' a (toTorus w e'.1))
          (liftSite f.1, f.2) ^ 2) := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [apply_coordinate hS]
    have hd : (T.diff q f) a = q' a f.tip - q' a f.1 := by
      rw [show T.diff q f = bondDiff q f from SquareTorus.diff_eq q f]
      rfl
    rw [hd]
    rfl
  change (∑ f : Bond w, (S.c₀ * ‖T.diff q f‖ ^ 2 +
    ‖S.apply i (bondDiff (T.extend q)) (T.liftBond f)‖ ^ 2) / 2) = _
  simp_rw [hline]
  rw [← Finset.sum_div, Finset.sum_comm]
  exact congrArg (fun z : ℝ => z / 2) (Finset.sum_congr rfl fun a _ => hS.root i w hw (q' a))

theorem square_bareEnergy_eq_inner {n L w : ℕ} [NeZero L] [NeZero w]
    {φ : ℝ → ℝ} {C : ℝ} {S : StepGeometry} (hS : S.IsValid φ L C)
    (i : ℕ) (hw : 3 ≤ w) (q : Config (Site w w) n) :
    bareEnergy (Periods.square w w) S i q =
      (∑ x, ∑ y, freeKernel φ L w i x y * inner ℝ (q x : Amb n) (q y : Amb n)) / 2 := by
  rw [square_bareEnergy_eq_gram hS i hw]
  congr 1
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [PiLp.inner_apply, RCLike.inner_apply, RCLike.conj_to_real, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by ring

theorem square_bareEnergy_eq_cosine {n L w : ℕ} [NeZero L] [NeZero w]
    {φ : ℝ → ℝ} {C : ℝ} {S : StepGeometry} (hS : S.IsValid φ L C)
    (i : ℕ) (hw : 3 ≤ w) {e v : Amb n} (h : IsFrame e v) (θ : Site w w → ℝ) :
    bareEnergy (Periods.square w w) S i (fun x => tilt h (θ x)) =
      (∑ x, ∑ y, freeKernel φ L w i x y * Real.cos (θ x - θ y)) / 2 := by
  rw [square_bareEnergy_eq_inner hS i hw]
  have he : inner ℝ e e = 1 := by rw [real_inner_self_eq_norm_sq, h.norm_e, one_pow]
  have hv : inner ℝ v v = 1 := by rw [real_inner_self_eq_norm_sq, h.norm_v, one_pow]
  have he' : inner ℝ v e = 0 := (real_inner_comm _ _).trans h.orth
  congr 1
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  congr 1
  simp only [tilt, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, he, hv, h.orth, he', mul_one, mul_zero, add_zero, zero_add]
  rw [Real.cos_sub]
  ac_rfl

end SigmaModel.DriftFiniteSide
