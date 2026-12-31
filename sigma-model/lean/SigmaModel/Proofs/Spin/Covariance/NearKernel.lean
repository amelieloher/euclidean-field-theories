module

public import SigmaModel.Proofs.Spin.Covariance.PeriodGeometry
public import SigmaModel.Proofs.Spin.Covariance.NearRows
public import SigmaModel.Proofs.Spin.Covariance.RowComparison

/-! L3688–L3691. The covariance entries of the auxiliary and actual
period differ by exponentially small tails on the near supports. -/

public section

namespace SigmaModel.SpinCovarianceProof

open ObsTorus SpinSource SpinContraction
open scoped Matrix

/-- Tail comparison allowing any planar representative of the first site. -/
theorem folded_short_invariant {Γ G : Type} [AddGroup Γ] [AddCommGroup G]
    (T : Periods G) (P : PeriodQuotient Γ Lattice G) (hproj : P.proj = T.proj)
    (hlift : P.lift = T.lift) (C : Lattice → Lattice → ℝ) (hCi : P.Invariant P C)
    {a B R S : ℝ} (ha : 0 ≤ a) (hC : KernelLe (fun x y => euclNorm (x-y)) a C B B)
    (hLong : T.Long S) (u v : Lattice) (huv : euclNorm (u-v) ≤ S-R) :
    |foldKernel T.lift T.proj C (T.proj u) (T.proj v)-C u v| ≤ Real.exp (-a*R)*B := by
  have h := period_fold_representative P P C hCi u (P.proj v)
  rw [show P.fold P C (P.proj u) (P.proj v) =
    foldKernel T.lift T.proj C (T.proj u) (T.proj v) by
    unfold PeriodQuotient.fold; rw [hproj,hlift]] at h
  rw [hproj] at h
  rw [h]
  obtain ⟨hs,hb⟩ := hC.1 u
  apply folded_fiber_error T.proj v ha (fun z => euclNorm (u-z)) (C u)
    (fun _ => euclNorm_nonneg _) (by simpa only [Real.norm_eq_abs] using hs)
    (by simpa only [Real.norm_eq_abs] using hb)
  intro z hz hne
  have hp : T.proj (z-v) = 0 := by rw [map_sub,hz,sub_self]
  have hd := hLong (z-v) (sub_ne_zero.mpr hne) hp
  have ht := euclNorm_add_le (z-u) (u-v)
  rw [show z-u+(u-v)=z-v by abel,show z-u = -(u-z) by abel,euclNorm_neg] at ht
  linarith only [huv,hd,ht]

/-- Auxiliary labels preserve the actual near centre distance. -/
theorem auxiliary_near_distance {L r : ℕ} [NeZero L] (g : StepGrid)
    (hr : 0 < r) (o y : Lattice) (hy : euclNorm (y-o) ≤ (r:ℝ)/2) :
    ((spinAux L r).per 0).dist (inputLabel g o o) (inputLabel g o y) =
      euclNorm (y-o) := by
  let T := (spinAux L r).per 0
  have he : inputLabel (L := L) (r := r) g o y-inputLabel g o o = T.proj (y-o) := by
    unfold inputLabel
    rw [← map_sub,sub_sub_sub_cancel_right]
  change T.dist (inputLabel g o o) (inputLabel g o y) = _
  rw [square_dist_eq_lift,he]
  rw [LiftGluingProof.square_lift_proj _]
  have hs := aux_fine_side (L := L) (r := r)
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  linarith

/-- A pair of finite rows may both be pushed through the same auxiliary
label map. The double sum is unchanged. -/
theorem pushforward_bilinear {I J : Type} [Fintype I] [Fintype J]
    (p q : I → ℝ) (P Q : J → ℝ) (ι : I → J) (C : J → J → ℝ)
    (hP : ∀ f : J → ℝ, (∑ u, P u*f u) = ∑ x, p x*f (ι x))
    (hQ : ∀ f : J → ℝ, (∑ u, Q u*f u) = ∑ x, q x*f (ι x)) :
    (∑ u, ∑ v, P u*C u v*Q v) = ∑ x, ∑ y, p x*C (ι x) (ι y)*q y := by
  have he (u : J) : (∑ v, P u*C u v*Q v) = P u*(∑ v, Q v*C u v) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by ring
  simp_rw [he,hP (fun u => ∑ v, Q v*C u v)]
  apply Finset.sum_congr rfl
  intro x _
  rw [hQ (C (ι x)),Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ => by ring

end SigmaModel.SpinCovarianceProof
