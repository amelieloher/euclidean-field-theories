module

public import SigmaModel.Defs.Drift.Tensors

/-!
# Slots of the tensor and area vertices in `DriftMapFolding`

L2252–L2262. The ordered site and colour labels keep all occurrences
when a vertex is expanded in coordinates.
-/

public section

namespace SigmaModel.DriftMapFold

theorem tensor_diag_eq_slot_sum {d m : ℕ} {X : Type} [Fintype X]
    (T : DriftTensor d X m) (u : X → Amb d)
    (hT : ∀ I, ∃ A : ContinuousMultilinearMap ℝ (fun _ : Fin m => Amb d) ℝ,
      ∀ w, T I w = A w) :
    T.diag u = ∑ I : Fin m → X, ∑ k : Fin m → Fin d,
      T I (fun a => EuclideanSpace.single (k a) 1) * ∏ a, u (I a) (k a) := by
  classical
  unfold DriftTensor.diag
  apply Finset.sum_congr rfl
  intro I _
  obtain ⟨A, hA⟩ := hT I
  simp only [hA]
  have hu (i : Fin m) : (∑ j, u (I i) j • EuclideanSpace.single j 1) = u (I i) := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr (u (I i))
  conv_lhs => rw [← funext hu]
  rw [A.map_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [A.map_smul_univ, smul_eq_mul, mul_comm]

theorem area_quadratic_eq_slot_sum {d : ℕ} {X : Type} [Fintype X] (u : X → Amb d) :
    (∑ x, ‖u x‖ ^ 2) = ∑ x, ∑ j : Fin d, u x j * u x j := by
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [pow_two]

theorem area_quartic_eq_slot_sum {d : ℕ} {X : Type} [Fintype X] (u : X → Amb d) :
    (∑ x, ‖u x‖ ^ 4) =
      ∑ x, ∑ i : Fin d, ∑ j : Fin d, (u x i * u x i) * (u x j * u x j) := by
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, EuclideanSpace.real_norm_sq_eq, pow_two,
    Finset.sum_mul]
  simp only [Finset.mul_sum, pow_two]

/-- The mean part of a fine tangent coordinate, as a linear functional in the
outer field. -/
noncomputable def predictedCoord {d : ℕ} {X Y : Type} [Fintype Y]
    (P : X → Y → ℝ) (x : X) (b : Fin d) : (Y → Amb d) →L[ℝ] ℝ :=
  ∑ y, P x y • (PiLp.proj 2 (fun _ : Fin d => ℝ) b).comp (ContinuousLinearMap.proj y)

theorem predictedCoord_apply {d : ℕ} {X Y : Type} [Fintype Y]
    (P : X → Y → ℝ) (x : X) (b : Fin d) (v : Y → Amb d) :
    predictedCoord P x b v = (∑ y, P x y • v y) b := by
  classical
  let p : Amb d →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin d => ℝ) b
  change ((∑ y, P x y • p.comp (ContinuousLinearMap.proj y)) v) =
    p (∑ y, P x y • v y)
  simp only [_root_.sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, map_sum, map_smul]

theorem predictedCoord_single {d : ℕ} {X Y : Type} [Fintype Y] [DecidableEq Y]
    (P : X → Y → ℝ) (x : X) (b : Fin d) (y : Y) (w : Amb d) :
    predictedCoord P x b (Pi.single y w) = P x y * w b := by
  rw [predictedCoord_apply, Finset.sum_eq_single y]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

end SigmaModel.DriftMapFold

