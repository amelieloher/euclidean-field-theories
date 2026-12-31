module

public import SigmaModel.Proofs.Drift.MapMatching.RawSeries
import SigmaModel.Proofs.Drift.MapMatching.ChartQuadraticMore
import SigmaModel.Proofs.Drift.MapMatching.HessianMoments
import all SigmaModel.Proofs.Drift.MapMatching.VertexMoments
import all SigmaModel.Proofs.Drift.FiniteSide.Moment
import all SigmaModel.Proofs.Drift.MapMatching.LocalVertex
import SigmaModel.Proofs.Obs.FreeStep.Symbol

/-!
# Leading kinetic row of the unmasked energy, L2182–L2192

Higher tangent products have zero Hessian. The kinetic Gram vertex yields
the scalar convolution after summing its translates.
-/

public section

namespace SigmaModel.DriftMapMatching

open DriftFiniteSide FreeStep

private theorem kinetic_vertex_entry {d : ℕ} (v : Amb d) (hv : ‖v‖ = 1)
    (i j : Fin 2) :
    driftDerivative kineticVertex (![i,j]) (fun _ => v) =
      if i = j then -1/2 else 1/2 := by
  have hf : ContDiffAt ℝ 2 (kineticVertex (d := d)) 0 :=
    kineticVertex_smooth.contDiffAt
  have h := hessian_polarize hf (Pi.single i v : Fin 2 → Amb d) (Pi.single j v)
  have he : (![Pi.single i v,Pi.single j v] : Fin 2 → Fin 2 → Amb d) =
      fun l => Pi.single ((![i,j] : Fin 2 → Fin 2) l) v := by
    funext l
    fin_cases l <;> rfl
  rw [he] at h
  change 2 * driftDerivative kineticVertex ![i,j] (fun _ => v) = _ at h
  simp only [rayTwo, kinetic_vertex_ray_two, scaledChord_zero] at h
  fin_cases i <;> fin_cases j <;>
    norm_num [Pi.add_apply, Pi.single_apply] at h ⊢ <;>
    norm_num [← two_smul ℝ v, norm_smul, hv] at h <;> linarith

private theorem kinetic_vertex_row {d : ℕ} (v : Amb d) (hv : ‖v‖ = 1) (z x : Lattice) :
    localVertexTensor (kineticLabels z) (driftDerivative kineticVertex) ![0,x] (fun _ => v) =
      -(if x=0 then 1 else 0) + (if x=z then 1/2 else 0) + (if x=-z then 1/2 else 0) := by
  rw [localVertex_row]
  let e := finTwoArrowEquiv (Fin 2)
  rw [← e.symm.sum_comp]
  simp only [Fintype.sum_prod_type]
  have he (i j : Fin 2) : e.symm (i,j) = ![i,j] := rfl
  simp only [he, kinetic_vertex_entry v hv, Matrix.cons_val_zero, Matrix.cons_val_one]
  simp only [Fin.sum_univ_two, kineticLabels, Matrix.cons_val_zero, Matrix.cons_val_one]
  simp
  split_ifs <;> ring

private theorem rawKinetic_row {d : ℕ} (v : Amb d) (hv : ‖v‖ = 1)
    {κ : Lattice → ℝ} (hκ : Summable (fun z => |κ z|)) (hz : ∑' z, κ z = 0)
    (he : ∀ z, κ (-z) = κ z) (x : Lattice) :
    rawKinetic (m := 1) κ ![0,x] (fun _ => v) = κ x := by
  unfold rawKinetic vertexFamilyTensor
  simp_rw [kinetic_vertex_row v hv, mul_add, mul_neg]
  let f (z : Lattice) := κ z * (if x=0 then 1 else 0)
  let g (z : Lattice) := κ z * (if x=z then 1/2 else 0)
  let h (z : Lattice) := κ z * (if x=-z then 1/2 else 0)
  have hf : Summable f := hκ.of_abs.mul_right _
  have hg : Summable g := summable_of_ne_finset_zero (s := {x}) (fun z hz => by
    have hzx : x ≠ z := fun hh => hz (by simp [hh])
    simp [g,hzx])
  have hh : Summable h := summable_of_ne_finset_zero (s := {-x}) (fun z hz => by
    have hzx : x ≠ -z := fun hh => hz (by simp [hh])
    simp [h,hzx])
  change (∑' z, (-f z + g z + h z)) = κ x
  rw [(hf.neg.add hg).tsum_add hh, hf.neg.tsum_add hg, tsum_neg]
  have hf' : ∑' z, f z = 0 := by
    unfold f
    rw [tsum_mul_right, hz, zero_mul]
  have hg' : ∑' z, g z = κ x / 2 := by
    rw [tsum_eq_single x]
    · simp [g]; ring
    · intro z hzx
      simp [g,Ne.symm hzx]
  have hh' : ∑' z, h z = κ x / 2 := by
    rw [tsum_eq_single (-x)]
    · simp [h,he]; ring
    · intro z hzx
      have hz' : x ≠ -z := by
        intro hx
        apply hzx
        rw [hx, neg_neg]
      simp [h,hz']
  rw [hf',hg',hh']
  ring

private theorem poly_hessian_zero {d k : ℕ} (hk : 2 ≤ k)
    (I : Fin 2 → PolySlots k) (w : Fin 2 → Amb d) :
    driftDerivative polyVertex I w = 0 := by
  have hf : ContDiffAt ℝ 2 (polyVertex (d := d) (k := k)) 0 := polyVertex_smooth.contDiffAt
  have h := hessian_polarize hf (Pi.single (I 0) (w 0) : PolySlots k → Amb d)
    (Pi.single (I 1) (w 1))
  have he : (![Pi.single (I 0) (w 0),Pi.single (I 1) (w 1)] :
      Fin 2 → PolySlots k → Amb d) = fun i => Pi.single (I i) (w i) := by
    funext i
    fin_cases i <;> rfl
  rw [he] at h
  simp only [rayTwo, poly_vertex_ray_high hk, sub_self] at h
  change 2 * driftDerivative polyVertex I w = 0 at h
  linarith

private theorem rawPolynomialFamily_hessian_zero {d : ℕ} (a : PolyCoef)
    (p : ℕ × ℕ) (hp : 2 ≤ p.2) :
    rawPolynomialFamily (d := d) (m := 1) a p = 0 := by
  have hP (g : Bool × Bool × Bool) : rawPoly (d := d) (m := 1) a p g = 0 := by
    funext I w
    simp [rawPoly,vertexFamilyTensor,localVertexTensor,poly_hessian_zero hp]
  have hC : rawCompensation (d := d) (m := 1) a p = 0 := by
    have h : affineSubtractionCoeff a p = 0 := by
      unfold affineSubtractionCoeff
      simp [show p.2 ≠ 1 by omega]
    funext I w
    simp [rawCompensation,h,vertexFamilyTensor]
  simp [rawPolynomialFamily,hP,hC]

theorem rawSeries_leading {d : ℕ} (hd : 0 < d) {F : FormClass} {κ : Lattice → ℝ}
    (hκ : IsForm F κ) {a : PolyCoef} {σ : ℕ → ℕ → ℝ} {K : ℝ}
    (ha : CoefBound a σ K) {h : ℝ} (hh : 0 ≤ h) (hr : h ≤ F.rate)
    (hσ : ∀ p ∈ polyOrders, 2*h ≤ σ p.1 p.2) :
    (rawSeries d hd κ a).K 0 = convKer κ := by
  rw [rawSeries_conv hd hκ ha hh hr hσ 0]
  congr 1
  funext x
  change rawEnergyTensor (m := 1) κ a 0 ![0,x]
    (fun _ => EuclideanSpace.single ⟨0,hd⟩ 1) = κ x
  have hsum : ∑ p ∈ polyOrders.filter (fun p => 1+p.1-p.2=0),
      rawPolynomialFamily (d := d) (m := 1) a p = 0 := by
    apply Finset.sum_eq_zero
    intro p hp
    apply rawPolynomialFamily_hessian_zero
    rcases p with ⟨i,j⟩
    simp [polyOrders, Prod.mk.injEq] at hp
    omega
  simp only [rawEnergyTensor, ite_true, hsum, add_zero]
  exact rawKinetic_row _ (by simp) (summable_abs_of_decay F.rate_pos.le hκ.decay)
    (form_sum_zero hκ) (even_of_turn hκ.turn) x

end SigmaModel.DriftMapMatching
