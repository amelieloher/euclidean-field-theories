module

public import SigmaModel.Proofs.Drift.MapFolding.CoarseVertexFamilies
public import SigmaModel.Proofs.Drift.MapFolding.FoldEntries
public import SigmaModel.Proofs.Drift.OneStep.TensorNorm
import SigmaModel.Proofs.Drift.FiniteDeterminant.Input

/-!
# Uniform time-coefficient vertices, L2190–2191 and L2257–2263.
The kinetic insertions are degree-two vertices of the same type as the area.
-/

public section

open Finset
open scoped Matrix ENNReal
namespace SigmaModel.DriftScalarWick
open DriftMapFold DriftMapOneStepBounds DriftVertices DriftMapFold.CoarseTensor

noncomputable section

theorem kernel_entry_weighted {X : Type} {a M : ℝ} {dist : X → X → ℝ}
    {C : X → X → ℝ} (hC : KernelLe dist a C M M) (x y : X) :
    Real.exp (a * dist x y) * |C x y| ≤ M := by
  rw [← Real.norm_eq_abs]
  exact ((hC.1 x).1.le_tsum y (fun _ _ => by positivity)).trans (hC.1 x).2

@[expose] def kineticTensor (d : ℕ) (K : Lattice → Lattice → ℝ) : DriftTensor d Lattice 2 :=
  fun I w => K (I 0) (I 1) * inner ℝ (w 0) (w 1)

theorem kineticTensor_multilinear {d : ℕ} (K : Lattice → Lattice → ℝ) (I : Fin 2 → Lattice) :
    ∃ A : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Amb d) ℝ,
      ∀ w, kineticTensor d K I w = A w := by
  let P (i : Fin d) : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Amb d) ℝ :=
    (ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin 2) ℝ).compContinuousLinearMap
      (fun _ => PiLp.proj 2 (fun _ : Fin d => ℝ) i)
  refine ⟨K (I 0) (I 1) • ∑ i, P i, fun w => ?_⟩
  simp only [kineticTensor, smul_apply, _root_.sum_apply,
    smul_eq_mul, P, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiAlgebra_apply, Fin.prod_univ_two, PiLp.proj_apply]
  congr 1
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]

theorem kineticTensor_norm {d : ℕ} {a M : ℝ} (ha : 0 ≤ a)
    {K : Lattice → Lattice → ℝ} (hK : KernelLe (fun x y => euclNorm (x-y)) a K M M) :
    driftTensorNorm (fun x y => euclNorm (y-x)) a (kineticTensor d K) ≤ ENNReal.ofReal M := by
  refine iSup_le fun I => iSup_le fun w => iSup_le fun hw => ENNReal.ofReal_le_ofReal ?_
  have hD : (⨆ (i : Fin 2) (j : Fin 2), euclNorm (I j-I i)) ≤ euclNorm (I 0-I 1) := by
    refine ciSup_le fun i => ciSup_le fun j => ?_
    fin_cases i <;> fin_cases j
    · simp [euclNorm]
    · change euclNorm (I 1 - I 0) ≤ euclNorm (I 0 - I 1)
      rw [← neg_sub (I 0) (I 1), ObsTorus.euclNorm_neg]
    · rfl
    · simp [euclNorm]
  have hinner : |inner ℝ (w 0) (w 1)| ≤ 1 := (abs_real_inner_le_norm _ _).trans
    (by simpa only [one_mul] using mul_le_mul (hw 0) (hw 1) (norm_nonneg _) zero_le_one)
  unfold kineticTensor
  rw [abs_mul]
  calc
    _ ≤ Real.exp (a * euclNorm (I 0-I 1)) * |K (I 0) (I 1)| := by
      refine mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hD ha)) ?_
        (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (Real.exp_pos _).le
      exact mul_le_of_le_one_right (abs_nonneg _) hinner
    _ ≤ M := kernel_entry_weighted hK _ _

theorem kineticTensor_local {d : ℕ} {a M : ℝ} (ha : 0 ≤ a)
    {K : Lattice → Lattice → ℝ} (hK : KernelLe (fun x y => euclNorm (x-y)) a K M M)
    (htr : ∀ z x y, K (z+x) (z+y) = K x y) :
    IsDriftTensor a (kineticTensor d K) :=
  ⟨(kineticTensor_norm ha hK).trans_lt ENNReal.ofReal_lt_top,
    kineticTensor_multilinear K, fun z I w => by simp only [kineticTensor, htr]⟩

theorem kineticTensor_diag {d : ℕ} {X : Type} [Fintype X] [AddCommGroup X]
    (P : Periods X) (K : Lattice → Lattice → ℝ) (u : X → Amb d) :
    (driftFoldTensor P (kineticTensor d K)).diag u / 2 =
      driftFiniteQuadratic (Matrix.of (foldKernel P.lift P.proj K)) u := by
  let T : DriftTensors d Lattice := ⟨K, 0, 0⟩
  have hf : driftFoldTensor P (kineticTensor d K) = (T.fold P).entry 2 := by
    funext I w
    exact fold_quadratic_entry P T I w
  rw [hf]
  unfold driftFiniteQuadratic DriftTensor.diag
  congr 1
  let e : (Fin 2 → X) ≃ X × X := finTwoArrowEquiv X
  rw [← e.symm.sum_comp]
  simp [e, T, DriftTensors.entry, DriftTensors.fold, Fintype.sum_prod_type]

theorem tensor_family {d n : ℕ} {g : StepGrid} (hg : g.IsLawful)
    {r h B : ℝ} (hr : 0 ≤ r) (hh : 0 < h) (hside : r / g.side * n < h) (hB : 0 ≤ B)
    (a : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : DriftTensor d Lattice (n+1), IsDriftTensor h T →
      driftTensorNorm (fun x y => euclNorm (y-x)) h T ≤ ENNReal.ofReal B →
      ∃ b : (Fin (n+1) → DriftVertexSlot d) → ℝ, CoarseVertexBound g r C b ∧
        ∀ {X Y : Type} [Fintype X] [Fintype Y] [AddCommGroup X] [AddCommGroup Y]
          (P : Periods X) (Q : Periods Y), P.IsCoarse g Q →
          ∀ u v, familySum g P Q b u v = a * (driftFoldTensor P T).diag u := by
  obtain ⟨C, hC, hb⟩ := tensor_coarse_weighted (d := d) (n := n) hg hr hside hB a
  refine ⟨C, hC, fun T hT hN => ?_⟩
  let b := pushCoefficients (coarseTensorSlots (g := g)) (coarseTensorCoeff T a)
  obtain ⟨_, _, hw⟩ := coarse_tensor_weighted_fine (g := g) (d := d) (n := n) le_rfl
    (by simpa using hh : (0 : ℝ) * (n : ℝ) < h) hB a
  have hs : Summable fun p : CoarseTensorIndex g d n => |coarseTensorCoeff T a p| := by
    simpa only [vertexWeight, zero_mul, Real.exp_zero, mul_one] using (hw T hN).1
  refine ⟨b, hb T hN, ?_⟩
  intro X Y _ _ _ _ P Q hPQ u v
  exact coarse_tensor_family_eval hg hPQ hh hB T hT hN a hs u v

theorem coarse_bound_add {d n : ℕ} {g : StepGrid} {r A B : ℝ}
    {b b' : (Fin n → DriftVertexSlot d) → ℝ}
    (hb : CoarseVertexBound g r A b) (hb' : CoarseVertexBound g r B b') :
    CoarseVertexBound g r (A+B) (b+b') := by
  have h (J : Fin n → DriftVertexSlot d) :
      |(b+b') J| * coarseVertexWeight g r J ≤
        |b J| * coarseVertexWeight g r J + |b' J| * coarseVertexWeight g r J := by
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (Real.exp_pos _).le
  have hs := (hb.1.add hb'.1).of_nonneg_of_le
    (fun _ => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le) h
  refine ⟨hs, (hs.tsum_le_tsum h (hb.1.add hb'.1)).trans ?_⟩
  rw [hb.1.tsum_add hb'.1]
  exact add_le_add hb.2 hb'.2

end
end SigmaModel.DriftScalarWick
