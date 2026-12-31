module

public import SigmaModel.Proofs.Drift.MapMatching.LocalVertex
import all SigmaModel.Proofs.Drift.MapMatching.LocalVertex
public import SigmaModel.Defs.Drift.Map
import SigmaModel.Proofs.Drift.PlaneMap.TensorLimit
import SigmaModel.Proofs.Drift.MapRegularity.DirectionNormalization
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Absolute sums of translated chart vertices, L2182–L2192 and L2275

A summable weighted family of local label patterns retains its entry
localization and folds by summing the patterns with their projected labels.
-/

public section

open Filter
open scoped ENNReal Topology

namespace SigmaModel.DriftMapMatching

noncomputable section

variable {R J : Type} [Fintype J]

/-- Translation-invariant tensor of an absolutely summable family of vertices. -/
@[expose] def vertexFamilyTensor {d m : ℕ} (a : R → ℝ) (η : R → J → Lattice)
    (D : DriftTensor d J (m+1)) : DriftTensor d Lattice (m+1) :=
  fun I w => ∑' r, a r * localVertexTensor (η r) D I w

private theorem vertex_entry_abs {d m : ℕ} (η : J → Lattice)
    (D : DriftTensor d J (m+1)) (I : Fin (m+1) → Lattice) (w : Fin (m+1) → Amb d) :
    |localVertexTensor η D I w| ≤ ∑ U : Fin (m+1) → J, |D U w| := by
  unfold localVertexTensor
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun U _ => ?_)
  split_ifs <;> simp

theorem vertex_family_summable {d m : ℕ} (a : R → ℝ)
    (ha : Summable fun r => |a r|) (η : R → J → Lattice) (D : DriftTensor d J (m+1))
    (I : Fin (m+1) → Lattice) (w : Fin (m+1) → Amb d) :
    Summable (fun r => a r * localVertexTensor (η r) D I w) := by
  apply Summable.of_norm
  exact (ha.mul_right (∑ U : Fin (m+1) → J, |D U w|)).of_nonneg_of_le
    (fun _ => norm_nonneg _) (fun r => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (vertex_entry_abs _ _ _ _) (abs_nonneg _))

private theorem vertex_fiber_summable {d m : ℕ} {X : Type} [AddCommGroup X]
    (P : Periods X) (I : Fin (m+1) → X) (w : Fin (m+1) → Amb d)
    (η : J → Lattice) (D : DriftTensor d J (m+1)) :
    let Z := ∀ i : Fin m, {z : Lattice // P.proj z = I i.succ}
    let K (z : Z) : Fin (m+1) → Lattice := Fin.cons (P.lift (I 0)) fun i => (z i).val
    Summable (fun z : Z => |localVertexTensor η D (K z) w|) ∧
      (∑' z : Z, |localVertexTensor η D (K z) w|) ≤ ∑ U : Fin (m+1) → J, |D U w| := by
  classical
  intro Z K
  let p (U : Fin (m+1) → J) (z : Z) := ∀ i, K z i - K z 0 = η (U i) - η (U 0)
  let b (U : Fin (m+1) → J) (z : Z) := if p U z then |D U w| else 0
  have h (U : Fin (m+1) → J) : Summable (b U) ∧ ∑' z, b U z ≤ |D U w| := by
    by_cases hU : ∃ z, p U z
    · obtain ⟨z,hz⟩ := hU
      have hneq (z' : Z) (hn : z' ≠ z) : ¬ p U z' := by
        intro hp
        apply hn
        funext i
        exact Subtype.ext (sub_left_inj.mp ((hp i.succ).trans (hz i.succ).symm))
      have hzero (z' : Z) (hz' : z' ≠ z) : b U z' = 0 := ite_eq_right (hneq z' hz')
      exact ⟨summable_of_ne_finset_zero (s := {z}) (fun z' hz' => hzero z' (by simpa using hz')),
        by rw [tsum_eq_single z hzero]; simp [b, hz]⟩
    · simp only [not_exists] at hU
      simp [b, hU]
  have hs : Summable (fun z => ∑ U, b U z) := summable_sum fun U _ => (h U).1
  have hp (z : Z) : |localVertexTensor η D (K z) w| ≤ ∑ U, b U z := by
    unfold localVertexTensor
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun U _ => ?_)
    change |if p U z then D U w else 0| ≤ b U z
    dsimp only [b]
    split_ifs <;> simp
  have hsum := hs.of_nonneg_of_le (fun _ => abs_nonneg _) hp
  refine ⟨hsum, (hsum.tsum_le_tsum hp hs).trans ?_⟩
  rw [Summable.tsum_finsetSum (fun U _ => (h U).1)]
  exact Finset.sum_le_sum fun U _ => (h U).2

private theorem vertex_fiber_prod_summable {d m : ℕ} {X : Type} [AddCommGroup X]
    (P : Periods X) (a : R → ℝ) (ha : Summable fun r => |a r|)
    (η : R → J → Lattice) (D : DriftTensor d J (m+1))
    (I : Fin (m+1) → X) (w : Fin (m+1) → Amb d) :
    let Z := ∀ i : Fin m, {z : Lattice // P.proj z = I i.succ}
    let K (z : Z) : Fin (m+1) → Lattice := Fin.cons (P.lift (I 0)) fun i => (z i).val
    Summable (fun p : R × Z => |a p.1 * localVertexTensor (η p.1) D (K p.2) w|) := by
  intro Z K
  apply (summable_prod_of_nonneg (fun _ => abs_nonneg _)).mpr
  have hf (r : R) := vertex_fiber_summable P I w (η r) D
  refine ⟨fun r => by simpa only [abs_mul] using (hf r).1.mul_left |a r|, ?_⟩
  refine (ha.mul_right (∑ U : Fin (m+1) → J, |D U w|)).of_nonneg_of_le
    (fun _ => tsum_nonneg fun _ => abs_nonneg _) fun r => ?_
  simp only [abs_mul, tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (hf r).2 (abs_nonneg _)

private theorem swap_absolute_sums {Z : Type} (f : R → Z → ℝ)
    (hf : Summable (fun p : R × Z => f p.1 p.2))
    (g : R → ℝ) (he : ∀ r, (∑' z, f r z) = g r) :
    (∑' z, ∑' r, f r z) = ∑' r, g r := by
  rw [hf.tsum_comm]
  exact tsum_congr he

/-- An absolute sum of labelled vertices folds by projecting every slot. -/
theorem vertex_family_fold {d m : ℕ} {X : Type} [AddCommGroup X] [DecidableEq X]
    (P : Periods X) (a : R → ℝ) (ha : Summable fun r => |a r|)
    (η : R → J → Lattice) (D : DriftTensor d J (m+1))
    (I : Fin (m+1) → X) (w : Fin (m+1) → Amb d) :
    driftFoldTensor P (vertexFamilyTensor a η D) I w =
      ∑' r, a r * (∑ U : Fin (m+1) → J,
        if ∀ i, I i - I 0 = P.proj (η r (U i) - η r (U 0)) then D U w else 0) := by
  classical
  let Z := ∀ i : Fin m, {z : Lattice // P.proj z = I i.succ}
  let K (z : Z) : Fin (m+1) → Lattice := Fin.cons (P.lift (I 0)) fun i => (z i).val
  let f (r : R) (z : Z) := a r * localVertexTensor (η r) D (K z) w
  have hsum : Summable (fun p : R × Z => f p.1 p.2) :=
    (vertex_fiber_prod_summable P a ha η D I w).of_abs
  unfold driftFoldTensor vertexFamilyTensor
  change (∑' z : Z, ∑' r, f r z) = _
  apply swap_absolute_sums f hsum
  intro r
  change (∑' z : Z, a r * localVertexTensor (η r) D (K z) w) = _
  rw [tsum_mul_left]
  exact congrArg (a r * ·) (localVertex_fold P (η r) D I w)

private theorem finite_pattern_sum {S : Type} [Fintype S] (a : R → ℝ)
    (ha : Summable (fun r => |a r|)) (label : R → S) (f : S → ℝ) :
    (∑' r, a r * f (label r)) = ∑ s, (∑' r : {r // label r = s}, a r) * f s := by
  classical
  have hs : Summable (fun r => a r * f (label r)) := by
    apply Summable.of_norm
    refine (ha.mul_right (∑ s, |f s|)).of_nonneg_of_le (fun _ => norm_nonneg _) fun r => ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := fun s => |f s|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ (label r))) (abs_nonneg _)
  rw [← (hs.hasSum.tsum_fiberwise label).tsum_eq, tsum_fintype]
  apply Finset.sum_congr rfl
  intro s _
  rw [← tsum_mul_right]
  exact tsum_congr fun r => congrArg (a r * ·) (congrArg f r.property)

/-- The chart energy of a weighted label family, written using the finitely
many projected patterns. -/
def vertexFamilyEnergy {d : ℕ} {X : Type} [AddCommGroup X] [Fintype X] [DecidableEq J]
    (P : Periods X) (a : R → ℝ) (η : R → J → Lattice) (f : (J → Amb d) → ℝ)
    (u : X → Amb d) : ℝ :=
  ∑ l : J → X, (∑' r : {r // (fun j => P.proj (η r j)) = l}, a r) *
    ∑ o : X, f (fun j => u (o + l j))

theorem vertexFamilyEnergy_eq {d : ℕ} {X : Type} [AddCommGroup X] [Fintype X] [DecidableEq J]
    (P : Periods X) (a : R → ℝ) (ha : Summable (fun r => |a r|))
    (η : R → J → Lattice) (f : (J → Amb d) → ℝ) (u : X → Amb d) :
    vertexFamilyEnergy P a η f u =
      ∑' r, a r * ∑ o : X, f (fun j => u (o + P.proj (η r j))) :=
  (finite_pattern_sum a ha (fun r j => P.proj (η r j))
    (fun l => ∑ o : X, f (fun j => u (o + l j)))).symm

theorem vertexFamilyEnergy_jet {d m : ℕ} {X : Type} [AddCommGroup X] [Fintype X]
    [DecidableEq X] [DecidableEq J] (P : Periods X) (a : R → ℝ)
    (ha : Summable (fun r => |a r|)) (η : R → J → Lattice)
    (f : (J → Amb d) → ℝ) (hf : ContDiff ℝ (m+1 : ℕ) f)
    (I : Fin (m+1) → X) (w : Fin (m+1) → Amb d) :
    driftDerivative (vertexFamilyEnergy P a η f) I w =
      driftFoldTensor P (vertexFamilyTensor a η (driftDerivative f)) I w := by
  classical
  let b (l : J → X) := ∑' r : {r // (fun j => P.proj (η r j)) = l}, a r
  let E (l : J → X) (u : X → Amb d) := ∑ o : X, f (fun j => u (o+l j))
  have hs (l : J → X) : ContDiff ℝ (m+1 : ℕ) (E l) := by
    apply ContDiff.sum
    intro o _
    apply hf.comp
    exact (contDiff_pi.mpr fun j =>
      (ContinuousLinearMap.proj (o+l j) : (X → Amb d) →L[ℝ] Amb d).contDiff)
  have he (l : J → X) :
      driftDerivative (E l) I w =
        ∑ U : Fin (m+1) → J,
          if ∀ i, I i-I 0 = l (U i)-l (U 0) then driftDerivative f U w else 0 := by
    have h := localVertex_derivative_fold P (fun j => P.lift (l j)) f hf I w
    rw [localVertex_fold] at h
    simpa only [P.proj_lift, map_sub, E] using h
  unfold vertexFamilyEnergy driftDerivative
  rw [iteratedFDeriv_fun_sum_apply (fun l _ => contDiffAt_const.mul (hs l).contDiffAt),
    sum_apply]
  have hterm (l : J → X) :
      iteratedFDeriv ℝ (m+1) (fun u => b l * E l u) 0 (fun i => Pi.single (I i) (w i)) =
        b l * driftDerivative (E l) I w := by
    change iteratedFDeriv ℝ (m+1) (fun u => b l • E l u) 0 _ = _
    rw [iteratedFDeriv_const_smul_apply' (hs l).contDiffAt]
    rfl
  change (∑ l : J → X,
      iteratedFDeriv ℝ (m+1) (fun u => b l * E l u) 0 (fun i => Pi.single (I i) (w i))) = _
  simp_rw [hterm, he]
  rw [vertex_family_fold P a ha]
  simp_rw [map_sub]
  exact (finite_pattern_sum a ha (fun r j => P.proj (η r j))
    (fun l => ∑ U : Fin (m+1) → J,
      if ∀ i, I i-I 0 = l (U i)-l (U 0) then driftDerivative f U w else 0)).symm

end
end SigmaModel.DriftMapMatching
