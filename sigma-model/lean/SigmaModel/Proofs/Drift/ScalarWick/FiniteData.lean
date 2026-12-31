module

public import SigmaModel.Proofs.Drift.ScalarWick.Coefficients
import SigmaModel.Proofs.Drift.MapFolding.FoldEstimate
import SigmaModel.Proofs.Drift.MapFolding.FoldedPositivity
import SigmaModel.Proofs.Drift.MapRegularity.CovarianceFold
import SigmaModel.Proofs.Lift.FlatKinetic.Kernel
import SigmaModel.Proofs.Obs.Energy.BlockSites
import SigmaModel.Proofs.Obs.FreeStep.Symbol

/-!
# Finite reference Gaussian for scalar Wick, L2250 and L2257.
The covariance is the exact fold and the precision is positive definite.
-/

public section

open Finset
open scoped Matrix
namespace SigmaModel.DriftScalarWick
open DriftMapFold DriftMapOneStepBounds DriftFiniteConditionalAux

theorem folded_path_data {d : ℕ} {h : ℝ} (hh : 0 < h) (T : DriftSeries d Lattice)
    (hT : IsDriftJetLocal h T) {X : Type} [AddCommGroup X] (P : Periods X) :
    let V t := (T.eval t).fold P
    (∀ x y, ContDiffAt ℝ 2 (fun t => (V t).K x y) 0) ∧
    (∀ I w, ContDiffAt ℝ 2 (fun t => (V t).F I w) 0) ∧
    (∀ I w, ContDiffAt ℝ 2 (fun t => (V t).G I w) 0) ∧
    (∀ t x y, (V t).K x y = (V t).K y x) ∧
    (∀ t I, ∃ A : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => Amb d) ℝ,
      ∀ w, (V t).F I w = A w) ∧
    (∀ t I, ∃ A : ContinuousMultilinearMap ℝ (fun _ : Fin 6 => Amb d) ℝ,
      ∀ w, (V t).G I w = A w) := by
  intro V
  have he t := folded_eval_polynomial hh hT P t
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y
    simp only [V, he, finiteJetEval]
    fun_prop
  · intro I w
    simp only [V, he, finiteJetEval]
    fun_prop
  · intro I w
    change ContDiffAt ℝ 2 (fun _ : ℝ => driftFoldTensor P T.G I w) 0
    exact contDiffAt_const
  · intro t x y
    simp only [V, fold_eval_K hh hT]
    refine sum_congr rfl fun j _ => ?_
    obtain ⟨κ, hk, _, _, hs⟩ := hT.1 j
    rw [hk, LiftChartBounds.fold_conv_symmetric P (FreeStep.even_of_turn fun z => (hs z).1)]
  · intro t I
    obtain ⟨A,hA⟩ := periodized_tensor_multilinear P hh (T.F 0) (hT.2.1 0) I
    obtain ⟨B,hB⟩ := periodized_tensor_multilinear P hh (T.F 1) (hT.2.1 1) I
    refine ⟨A + t • B, fun w => ?_⟩
    simp only [V, he, finiteJetEval, hA, hB, add_apply, smul_apply, smul_eq_mul]
  · intro t I
    change ∃ A : ContinuousMultilinearMap ℝ (fun _ : Fin 6 => Amb d) ℝ,
      ∀ w, driftFoldTensor P T.G I w = A w
    exact periodized_tensor_multilinear P hh T.G hT.2.2 I

theorem average_rows {g : StepGrid} {A : ℕ → ℝ} (hg : g.IsRegular A)
    {X Y : Type} [Fintype X] [Fintype Y] [AddCommGroup X] [AddCommGroup Y]
    [DecidableEq X] (P : Periods X) (Q : Periods Y) (y : Y) :
    ∑ x, driftAverageMatrix g P Q y x = 1 := by
  classical
  unfold driftAverageMatrix
  rw [sum_comm]
  simp only [Finset.sum_ite_eq, mem_univ, ite_true]
  rw [← Finset.sum_coe_sort g.block g.weight]
  exact ObsEnergy.grid_weight_sum hg

theorem zero_fold_K {d : ℕ} {h : ℝ} {T : DriftSeries d Lattice}
    (hh : 0 < h) (hT : IsDriftJetLocal h T)
    {X : Type} [AddCommGroup X] (P : Periods X) :
    ((T.eval 0).fold P).K = foldKernel P.lift P.proj (T.K 0) := by
  funext x y
  rw [fold_eval_K hh hT]
  simp [Fin.sum_univ_three]

theorem positive_fold {g : StepGrid} {A : ℕ → ℝ} (hg : g.IsRegular A)
    {F : FormClass} {κ : Lattice → ℝ} (hκ : IsForm F κ)
    {C : Lattice → Lattice → ℝ} (hC : g.IsCovariance κ C)
    {X Y : Type} [Fintype X] [Fintype Y] [AddCommGroup X] [AddCommGroup Y]
    [DecidableEq X] (P : Periods X) (Q : Periods Y) (hPQ : P.IsCoarse g Q) :
    let K : Matrix X X ℝ := foldKernel P.lift P.proj (convKer κ)
    let A := driftAverageMatrix g P Q
    (K + Aᵀ * A).PosDef ∧ (K + Aᵀ * A)⁻¹ = Matrix.of (foldKernel P.lift P.proj C) := by
  intro K A
  have hs := LiftFlatProof.form_abs_summable hκ
  have hfold := DriftMapRegularity.covariance_fold hg
    (by simpa only [Real.norm_eq_abs] using hs) hC P Q hPQ
  have hnonneg (p : Fin 2 → ℝ) (hp : ∀ i, |p i| ≤ Real.pi) : 0 ≤ formSymbol κ p := by
    have hω : 0 ≤ latticeSymbol p := sum_nonneg fun i _ => by linarith [Real.cos_le_one (p i)]
    exact (mul_nonneg F.lower_pos.le hω).trans (hκ.elliptic p hp).1
  have hK : K.PosSemidef := fold_conv_posSemidef P hs (FreeStep.even_of_turn hκ.turn) hnonneg
  have hA : (Aᵀ * A).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self A
  exact ⟨(hK.add hA).posDef_iff_isUnit.mpr hfold.1, hfold.2.1⟩

@[expose] noncomputable def makeData {d : ℕ} {h : ℝ} (hh : 0 < h) (T : DriftSeries d Lattice)
    (hT : IsDriftJetLocal h T) {g : StepGrid} {A : ℕ → ℝ} (hg : g.IsRegular A)
    {X Y : Type} [Fintype X] [Fintype Y] [AddCommGroup X] [AddCommGroup Y]
    [DecidableEq X] [DecidableEq Y] (P : Periods X) (Q : Periods Y)
    (hpos : (Matrix.of ((T.eval 0).fold P).K +
      (driftAverageMatrix g P Q)ᵀ * driftAverageMatrix g P Q).PosDef) :
    Data d X Y := by
  obtain ⟨hk,hf,hG,hs,hmF,hmG⟩ := folded_path_data hh T hT P
  refine ⟨driftAverageMatrix g P Q, fun t => (T.eval t).fold P,
    average_rows hg P Q, hk, hf, hG, fun t => ?_, hmF, hmG, hpos⟩
  ext x y
  exact hs t y x

end SigmaModel.DriftScalarWick
