module

public import SigmaModel.Proofs.Drift.OneStep.QuarticTimeDiagonal
public import SigmaModel.Proofs.Drift.OneStep.TimePathPositivity
import SigmaModel.Proofs.Drift.MapFolding.SchurFold
import SigmaModel.Proofs.Drift.OneStep.QuarticFold
import SigmaModel.Proofs.Obs.FreeStep.Grid

/-!
# Fixed-precision first quartic coefficient on squares

L2400–L2402. The first-time quartic difference with common
scalar path has the finite prediction at the leading covariance.
-/

public section

open Filter
open scoped Topology Matrix Matrix.Norms.Operator

namespace SigmaModel.DriftMapOneStepBounds

open DriftWard DriftMapRegularity FreeStep

theorem first_quartic_time_fold {d L : ℕ} [NeZero L]
    {φ : ℝ → ℝ} {Ag : ℕ → ℝ} (hg : (ordinaryGrid φ L).IsRegular Ag)
    {F : FormClass} {h : ℝ} (hh : 0 < h)
    (T T' : DriftSeries d Lattice) (hT : IsDriftJetLocal h T) (hT' : IsDriftJetLocal h T')
    (hK : T.K = T'.K) (hF : T.F 0 = T'.F 0)
    {k : Lattice → ℝ} (hk : T.K 0 = convKer k) (hForm : IsForm F k)
    (C : Lattice → Lattice → ℝ) (hC : (ordinaryGrid φ L).IsCovariance k C)
    (s : ℕ)
    (hPos : ∀ᶠ t in 𝓝 (0 : ℝ),
      let P := Periods.square (L*(s+3)) (L*(s+3))
      let V := squarePeriods s
      let Q := driftAverageMatrix (ordinaryGrid φ L) P V
      let H := Matrix.of ((T.eval t).fold P).K + Qᵀ*Q
      IsUnit H ∧ H⁻¹.PosSemidef)
    (hSym : ∀ I w (p : Equiv.Perm (Fin 4)),
      let P := Periods.square (L*(s+3)) (L*(s+3))
      driftFoldTensor P (T.F 1-T'.F 1) (I ∘ p) (w ∘ p) =
        driftFoldTensor P (T.F 1-T'.F 1) I w) :
    let P := Periods.square (L*(s+3)) (L*(s+3))
    let V := squarePeriods s
    let Q := driftAverageMatrix (ordinaryGrid φ L) P V
    let A := fun I w => deriv (fun t => (driftFiniteCorrections Q ((T.eval t).fold P) 4).1 I w) 0
    let B := fun I w => deriv (fun t => (driftFiniteCorrections Q ((T'.eval t).fold P) 4).1 I w) 0
    A-B = driftTensorPrediction (foldKernel P.lift V.proj ((ordinaryGrid φ L).pred C))
      (driftFoldTensor P (T.F 1-T'.F 1)) := by
  intro P V Q A B
  let U (t : ℝ) := (T.eval t).fold P
  let U' (t : ℝ) := (T'.eval t).fold P
  have hK' (t : ℝ) : (U t).K = (U' t).K := by
    simp [U,U',DriftTensors.fold,DriftSeries.eval,hK]
  have hPos' : ∀ᶠ t in 𝓝 (0 : ℝ),
      IsUnit (Matrix.of (U' t).K + Qᵀ*Q) ∧
        ((Matrix.of (U' t).K + Qᵀ*Q)⁻¹ : Matrix _ _ ℝ).PosSemidef :=
    hPos.mono fun t ht => by rw [← hK']; exact ht
  obtain ⟨hSmooth,hEntry⟩ := square_time_corrections_smooth hg hh T hT s hPos
  obtain ⟨hSmooth',hEntry'⟩ := square_time_corrections_smooth hg hh T' hT' s hPos'
  let D := driftFoldTensor P (T.F 1-T'.F 1)
  have hInput : ∀ᶠ t in 𝓝 (0:ℝ), (U t).K = (U' t).K ∧
      (U t).F-(U' t).F = t • D ∧
      (∀ I, ∃ M : (Amb d) [×4]→L[ℝ] ℝ, ∀ w, (U t).F I w = M w) ∧
      (∀ I, ∃ M : (Amb d) [×4]→L[ℝ] ℝ, ∀ w, (U' t).F I w = M w) ∧
      (∀ I, ∃ M : (Amb d) [×6]→L[ℝ] ℝ, ∀ w, (U t).G I w = M w) ∧
      ∀ I, ∃ M : (Amb d) [×6]→L[ℝ] ℝ, ∀ w, (U' t).G I w = M w := by
    filter_upwards [hEntry,hEntry'] with t ht ht'
    refine ⟨hK' t,?_,ht 4 (.inl rfl),ht' 4 (.inl rfl),ht 6 (.inr rfl),ht' 6 (.inr rfl)⟩
    dsimp only [U,U']
    rw [folded_eval_polynomial hh hT,folded_eval_polynomial hh hT']
    funext I w
    simp only [finiteJetEval,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,hF,D,
      foldTensor_sub P hh (hT.2.1 1) (hT'.2.1 1)]
    ring
  let H (t : ℝ) : Matrix (Site (L*(s+3)) (L*(s+3))) _ ℝ := Matrix.of (U t).K+Qᵀ*Q
  have hH : ContinuousAt H 0 := by
    have he (t : ℝ) : H t =
        Matrix.of (foldKernel P.lift P.proj (T.K 0)) +
        t • Matrix.of (foldKernel P.lift P.proj (T.K 1)) +
        t^2 • Matrix.of (foldKernel P.lift P.proj (T.K 2)) + Qᵀ*Q := by
      dsimp only [H,U]
      rw [folded_eval_polynomial hh hT]
      rfl
    rw [funext he]
    fun_prop
  have hH₀ : IsUnit (H 0) := (mem_of_mem_nhds hPos).1
  have hP : ∀ x y, ContinuousAt (fun t => ((H t)⁻¹*Qᵀ : Matrix _ _ ℝ) x y) 0 := by
    obtain ⟨g,hg'⟩ := hH₀
    have hinv : ContinuousAt (fun t => (H t)⁻¹) 0 := by
      simp only [Matrix.nonsing_inv_eq_ringInverse]
      exact (hg' ▸ (contDiffAt_ringInverse ℝ g (n := 1)).continuousAt).comp hH
    intro x y
    simp only [Matrix.mul_apply]
    have hentry (z : Site (L*(s+3)) (L*(s+3))) :
        ContinuousAt (fun t => (H t)⁻¹ x z) 0 :=
      (Matrix.entryLinearMap ℝ ℝ x z).toContinuousLinearMap.continuous.continuousAt.comp hinv
    fun_prop
  let weight (j : ↥(ordinaryGrid φ L).block) := (ordinaryGrid φ L).weight j.val
  let site (y : Site (s+3) (s+3)) (j : ↥(ordinaryGrid φ L).block) :=
    P.siteOf (ordinaryGrid φ L) V y j.val
  have hw : ∑ j, weight j = 1 := by
    rw [show (∑ j, weight j) = ∑ j : ↥(ordinaryGrid φ L).block,
      (ordinaryGrid φ L).weight j.val from rfl,
      Finset.sum_coe_sort (ordinaryGrid φ L).block (fun j => (ordinaryGrid φ L).weight j),
      FreeStep.weight_sum hg]
  have hQ : Q = (fun y x => ∑ j, if site y j = x then weight j else 0) := by
    funext y x
    rw [Finset.sum_coe_sort (ordinaryGrid φ L).block
      (fun j => if P.siteOf (ordinaryGrid φ L) V y j = x then (ordinaryGrid φ L).weight j else 0)]
    rfl
  obtain ⟨hInv,hPred,_⟩ := DriftMapFold.fold_linear_step hg hForm hC P V
    (ObsFold.square_coarse φ L (s+3))
  have hHpred : (H 0)⁻¹*Qᵀ = Matrix.of (foldKernel P.lift V.proj
      ((ordinaryGrid φ L).pred C)) := by
    dsimp only [H,U]
    rw [eval_zero_coefficients]
    change (Matrix.of (foldKernel P.lift P.proj (T.K 0))+Qᵀ*Q)⁻¹*Qᵀ = _
    rw [hk]
    exact (hPred.trans (congrArg (· * Qᵀ) hInv)).symm
  funext I w
  have h := time_quartic_diagonal weight hw site U U' D hSym hInput Q hQ hP I w
    ((hSmooth 4 0 I w).differentiableAt (by decide))
    ((hSmooth' 4 0 I w).differentiableAt (by decide))
  change A I w-B I w = _
  change A I w-B I w = driftTensorPrediction (Matrix.of (foldKernel P.lift V.proj
    ((ordinaryGrid φ L).pred C))) D I w
  rw [← hHpred]
  exact h

end SigmaModel.DriftMapOneStepBounds
