module

public import SigmaModel.Proofs.Drift.MapMatching.VertexLocality
public import SigmaModel.Proofs.Drift.MapMatching.VertexMoments
import all SigmaModel.Proofs.Drift.MapMatching.VertexMoments
public import SigmaModel.Proofs.Drift.MapMatching.HessianMoments
import all SigmaModel.Proofs.Drift.MapMatching.VertexLocality

/-!
# Row mass and affine coefficient of a translated vertex family, L2304–L2308

Absolute weighted sums pass both scalar moments to the labelled local
Hessians. The degree-two affine test becomes its diagonal on an affine field.
-/

public section

namespace SigmaModel.DriftMapMatching

noncomputable section

private theorem coord_sq_le (z : Lattice) (i : Fin 2) :
    (z i : ℝ)^2 ≤ euclNorm z ^ 2 := by
  unfold euclNorm
  rw [Real.sq_sqrt (by positivity)]
  fin_cases i
  · change (z 0 : ℝ)^2 ≤ (z 0 : ℝ)^2 + (z 1 : ℝ)^2
    linarith [sq_nonneg (z 1 : ℝ)]
  · change (z 1 : ℝ)^2 ≤ (z 0 : ℝ)^2 + (z 1 : ℝ)^2
    linarith [sq_nonneg (z 0 : ℝ)]

theorem moment_family_summable {R J : Type} [Fintype J] [Nonempty J]
    (a : R → ℝ) (η : R → J → Lattice) {h : ℝ}
    (ha : Summable (fun r => |a r| * Real.exp (h * vertexDiameter (η r))))
    (D : (Fin 2 → J) → ℝ) (H : Lattice → ℝ) {C : ℝ}
    (hH : ∀ r z y, |H (η r y-η r z)| ≤ C * Real.exp (h * vertexDiameter (η r))) :
    Summable (fun r => |a r| * ∑ U : Fin 2 → J,
      |H (η r (U 1)-η r (U 0)) * D U|) := by
  refine (ha.mul_right (C * ∑ U, |D U|)).of_nonneg_of_le (fun _ => by positivity) fun r => ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  calc
    _ ≤ ∑ U : Fin 2 → J, (C * Real.exp (h * vertexDiameter (η r))) * |D U| :=
      Finset.sum_le_sum fun U _ => by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hH _ _ _) (abs_nonneg _)
    _ = _ := by rw [← Finset.mul_sum]; ring

private theorem family_moment_abs {R J : Type} [Fintype J] {d : ℕ}
    (a : R → ℝ) (η : R → J → Lattice) (D : DriftTensor d J 2)
    (w : Fin 2 → Amb d) (H : Lattice → ℝ)
    (ha : Summable (fun r => |a r| * ∑ U : Fin 2 → J,
      |H (η r (U 1)-η r (U 0)) * D U w|)) :
    Summable (fun x => |H x * vertexFamilyTensor a η D ![0,x] w|) := by
  let f (r : R) (x : Lattice) := a r * (H x * localVertexTensor (η r) D ![0,x] w)
  have hsum : Summable (fun p : R × Lattice => |f p.1 p.2|) := by
    apply (summable_prod_of_nonneg (fun _ => abs_nonneg _)).mpr
    have hm (r : R) := localVertex_moment (η r) D w H
    refine ⟨fun r => by simpa only [f, abs_mul] using (hm r).1.mul_left |a r|, ?_⟩
    refine ha.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => abs_nonneg _) fun r => ?_
    simp only [f, abs_mul, tsum_mul_left]
    simpa only [abs_mul] using mul_le_mul_of_nonneg_left (hm r).2.1 (abs_nonneg (a r))
  obtain ⟨hs,hss⟩ := (summable_prod_of_nonneg (fun _ => abs_nonneg _)).mp hsum.prod_symm
  refine hss.of_nonneg_of_le (fun _ => abs_nonneg _) fun x => ?_
  have he : H x * vertexFamilyTensor a η D ![0,x] w = ∑' r, f r x := by
    unfold vertexFamilyTensor
    rw [← tsum_mul_left]
    exact tsum_congr fun r => by dsimp [f]; ring
  rw [he]
  change |∑' r, f r x| ≤ ∑' r, |f r x|
  simpa only [Real.norm_eq_abs] using (norm_tsum_le_tsum_norm
    (f := fun r => f r x) (by simpa only [Real.norm_eq_abs] using
      (show Summable (fun r => |f r x|) from hs x)))

theorem vertex_family_row_affine {R J : Type} [Fintype J] [DecidableEq J] [Nonempty J]
    {d : ℕ} (a : R → ℝ) (η : R → J → Lattice) {h : ℝ} (hh : 0 < h)
    (ha : Summable (fun r => |a r| * Real.exp (h * vertexDiameter (η r))))
    (f : (J → Amb d) → ℝ) (hf : ContDiffAt ℝ 2 f 0) (v : Amb d)
    (hconst : ∀ (u : J → Amb d), rayTwo f (u + fun _ => v) = rayTwo f u) :
    let k (x : Lattice) := vertexFamilyTensor a η (driftDerivative f) ![0,x] (fun _ => v)
    (∑' x, k x) = 0 ∧
      driftAffine k = (∑' r, a r * rayTwo f (fun j => (η r j 0 : ℝ) • v)) ∧
      Summable (fun x => |k x|) ∧ Summable (fun x => |(x 0 : ℝ)^2 * k x|) ∧
      Summable (fun r => a r * rayTwo f (fun j => (η r j 0 : ℝ) • v)) := by
  intro k
  let D (U : Fin 2 → J) := driftDerivative f U (fun _ => v)
  have h₁ := moment_family_summable a η ha D (fun _ => 1) (C := 1)
    (fun r _ _ => by
      simpa using Real.one_le_exp (mul_nonneg hh.le (vertexDiameter_nonneg (η r))))
  have h₂ := moment_family_summable a η ha D (fun z => (z 0 : ℝ)^2)
    (C := 2/h^2) (fun r z y => by
      rw [abs_of_nonneg (sq_nonneg _)]
      have hd : euclNorm (η r y-η r z) ≤ vertexDiameter (η r) :=
        (Finite.le_ciSup (fun j => euclNorm (η r j-η r z)) y).trans
          (Finite.le_ciSup (fun i => ⨆ j, euclNorm (η r j-η r i)) z)
      refine (coord_sq_le _ 0).trans ((pow_le_pow_left₀ (Real.sqrt_nonneg _) hd 2).trans ?_)
      have he := Real.pow_div_factorial_le_exp (h * vertexDiameter (η r))
        (mul_nonneg hh.le (vertexDiameter_nonneg _)) 2
      norm_num at he
      rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hh)]
      nlinarith only [he])
  refine ⟨?_,?_,?_,?_,?_⟩
  · have he := vertex_family_moment a η (driftDerivative f) (fun _ => v) (fun _ => 1) h₁
    simp only [one_mul] at he
    change (∑' x, k x) = _ at he
    rw [he]
    simp only [hessian_slot_row_sum f hf v hconst, mul_zero, tsum_zero]
  · unfold driftAffine
    have he := vertex_family_moment a η (driftDerivative f) (fun _ => v) (fun z => (z 0 : ℝ)^2) h₂
    change (∑' x, (x 0 : ℝ)^2 * k x) = _ at he
    rw [he, ← tsum_neg, ← tsum_div_const]
    apply tsum_congr
    intro r
    have h := hessian_slot_affine f hf v hconst (fun j => (η r j 0 : ℝ))
    simp only [Pi.sub_apply, Int.cast_sub] 
    rw [← h]
    ring
  · simpa only [one_mul] using family_moment_abs a η (driftDerivative f) (fun _ => v)
      (fun _ => 1) h₁
  · exact family_moment_abs a η (driftDerivative f) (fun _ => v) (fun z => (z 0 : ℝ)^2) h₂
  · apply Summable.of_abs
    refine (h₂.div_const 2).of_nonneg_of_le (fun _ => abs_nonneg _) fun r => ?_
    rw [hessian_slot_affine f hf v hconst (fun j => (η r j 0 : ℝ)) |>.symm]
    rw [abs_mul, abs_div, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    apply div_le_div_of_nonneg_right _ (by norm_num)
    simp only [Pi.sub_apply,Int.cast_sub]
    exact Finset.abs_sum_le_sum_abs _ _

end
end SigmaModel.DriftMapMatching

