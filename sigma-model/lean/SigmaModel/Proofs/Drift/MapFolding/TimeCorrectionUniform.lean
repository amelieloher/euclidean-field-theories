module

public import SigmaModel.Proofs.Drift.MapFolding.TimeCorrectionEstimate
public import SigmaModel.Proofs.Drift.MapFolding.PeriodInput
public import SigmaModel.Proofs.Drift.MapFolding.TimeScalarUniform
public import SigmaModel.Proofs.Drift.MapRegularity.FoldLineEnvironment
import SigmaModel.Proofs.Drift.OneStep.FoldTimePath

/-!
# Uniform correction bounds on the evaluated coefficient path

L2430. Higher tensors vary affinely, while the scalar precision is
quadratic. The uniform covariance jets bound all differentiated diagrams.
-/

public section

open Filter
open scoped ENNReal Matrix Topology

namespace SigmaModel.DriftMapFold

open SigmaModel.DriftMapRegularity

theorem folded_time_higher_mix {d : ℕ} {h : ℝ} (hh : 0 < h)
    (T : DriftSeries d Lattice) (hT : IsDriftJetLocal h T)
    {X : Type} [AddCommGroup X] (P : Periods X) (t : ℝ) :
    ((T.eval t).fold P).F = (((T.eval 0).fold P).mix ((T.eval 1).fold P) t).F ∧
    ((T.eval t).fold P).G = (((T.eval 0).fold P).mix ((T.eval 1).fold P) t).G := by
  constructor
  · funext I w
    change ((T.eval t).fold P).F I w =
      (1 - t) * ((T.eval 0).fold P).F I w + t * ((T.eval 1).fold P).F I w
    simp only [DriftMapOneStepBounds.fold_eval_F hh hT, Fin.sum_univ_two,
      Fin.val_zero, Fin.val_one, pow_zero, one_mul, pow_one, zero_mul, add_zero]
    ring
  · funext I w
    change driftFoldTensor P T.G I w = (1 - t) * driftFoldTensor P T.G I w +
      t * driftFoldTensor P T.G I w
    ring

theorem folded_time_higher_multilinear {d : ℕ} {h B : ℝ} (hh : 0 < h) (hB : 0 ≤ B)
    (T : DriftSeries d Lattice) (hT : IsDriftJetLocal h T)
    (hN : driftSeriesNorm h T ⟨0,0,0⟩ ≤ ENNReal.ofReal B)
    {X : Type} [AddCommGroup X] (P : Periods X) (t : ℝ) :
    (∀ I, ∃ A : (Amb d) [×4]→L[ℝ] ℝ, ∀ w, ((T.eval t).fold P).F I w = A w) ∧
    (∀ I, ∃ A : (Amb d) [×6]→L[ℝ] ℝ, ∀ w, ((T.eval t).fold P).G I w = A w) := by
  have h₀ := eval_local_tensor_bounds_signed T hB
    (by norm_num : |(0 : ℝ)| ≤ 1) hT hN
  have h₁ := eval_local_tensor_bounds_signed T hB (by norm_num : |(1 : ℝ)| ≤ 1) hT hN
  have he := folded_time_higher_mix hh T hT P t
  constructor
  · rw [he.1]
    exact folded_mix_multilinear P hh h₀.1 h₁.1 t
  · rw [he.2]
    exact folded_mix_multilinear P hh h₀.2.1 h₁.2.1 t

theorem finite_time_correction_uniform {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {g : StepGrid} {Ag : ℕ → ℝ} (hg : g.IsRegular Ag)
    (P : Periods X) (Q : Periods Y) (hPQ : P.IsCoarse g Q)
    {d q n : ℕ} (hq : q + 1 ≤ 6) {h B a M : ℝ} (hh : 0 < h)
    (hB : 0 ≤ B) (ha : 0 < a) (hM : 1 ≤ M) (hscale : a * 6 ≤ h / 4 * g.side)
    (T : DriftSeries d Lattice) (hT : IsDriftJetLocal h T)
    (hN : driftSeriesNorm h T ⟨0,0,0⟩ ≤ ENNReal.ofReal B)
    (u : ℝ) (hu : |u| ≤ 1) (I : Fin (q+1) → Y) (w : Fin (q+1) → Amb d)
    (hw : ∀ i, ‖w i‖ ≤ 1) :
    let V (t : ℝ) := (T.eval t).fold P
    let Qm := driftAverageMatrix g P Q
    let C (t : ℝ) : Matrix X X ℝ := (Matrix.of (V t).K + Qmᵀ * Qm)⁻¹
    let R (t : ℝ) := C t * Qmᵀ
    let site := ObsEnergy.blockSiteEquiv hg.lawful hPQ
    let S := 2 * B * foldLineFactor h
    let δ := max 1 (2 * S)
    let J := correctionBudget g d (q+1) n a S M * δ ^ n
    (∀ᶠ t in 𝓝 u, (C t).PosSemidef) →
    (∀ x y, ContDiffAt ℝ n (fun t => C t x y) u) →
    (∀ x y, ContDiffAt ℝ n (fun t => R t x y) u) →
    (∀ j ≤ n, ∀ x y k l, |iteratedDeriv j (fun t => C t (site (x,k)) (site (y,l))) u| ≤
      M * Real.exp (-a * Q.dist x y)) →
    (∀ j ≤ n, ∀ x y k, |iteratedDeriv j (fun t => R t (site (x,k)) y) u| ≤
      M * Real.exp (-a * Q.dist x y)) →
    ∀ p : Fin 2,
      let f (t : ℝ) := if p = 0 then (driftFiniteCorrections Qm (V t) (q+1)).1 I w
        else (driftFiniteCorrections Qm (V t) (q+1)).2 I w
      ContDiffAt ℝ n f u ∧ ∀ j ≤ n,
        Real.exp (a/18/2 * ⨆ i, ⨆ l, Q.dist (I i) (I l)) *
          |iteratedDeriv j f u| ≤ J := by
  intro V Qm C R site S δ J hPSD hsC hsR hbC hbR p f
  let T₀ := T.eval 0
  let T₁ := T.eval 1
  have h₀ := eval_local_tensor_bounds_signed T hB (by norm_num : |(0 : ℝ)| ≤ 1) hT hN
  have h₁ := eval_local_tensor_bounds_signed T hB (by norm_num : |(1 : ℝ)| ≤ 1) hT hN
  have h₂B : 0 ≤ 2 * B := by positivity
  have heB : ENNReal.ofReal B ≤ ENNReal.ofReal (2 * B) := ENNReal.ofReal_le_ofReal (by linarith)
  have hS : 0 ≤ S := mul_nonneg h₂B (zero_le_one.trans (foldLineFactor_ge_one h))
  have hb₀ := folded_higher_bounds P hh h₂B T₀ h₀.2.2.1 (h₀.2.2.2.trans heB)
  have hb₁ := folded_higher_bounds P hh h₂B T₁ h₁.2.2.1 (h₁.2.2.2.trans heB)
  have hδ : 1 ≤ δ := le_max_left _ _
  have hSδ : S + S ≤ δ := by
    change S + S ≤ max 1 (2 * S)
    rw [← two_mul]
    exact le_max_right _ _
  have hFd : driftTensorNorm P.dist (h / 4) ((T₁.fold P).F - (T₀.fold P).F) ≤
      ENNReal.ofReal δ :=
    (tensor_norm_sub_le P.dist (h / 4) (T₁.fold P).F (T₀.fold P).F
      hS hS hb₁.1 hb₀.1).trans (ENNReal.ofReal_le_ofReal hSδ)
  have hGd : driftTensorNorm P.dist (h / 4) ((T₁.fold P).G - (T₀.fold P).G) ≤
      ENNReal.ofReal δ :=
    (tensor_norm_sub_le P.dist (h / 4) (T₁.fold P).G (T₀.fold P).G
      hS hS hb₁.2 hb₀.2).trans (ENNReal.ofReal_le_ofReal hSδ)
  have hFm := fun t => folded_mix_multilinear P hh h₀.1 h₁.1 t
  have hGm := fun t => folded_mix_multilinear P hh h₀.2.1 h₁.2.1 t
  have h := time_correction_entry_estimate hg P Q hPQ hq (T₀.fold P) (T₁.fold P) V
    (fun t => (folded_time_higher_mix hh T hT P t).1)
    (fun t => (folded_time_higher_mix hh T hT P t).2)
    ha (by positivity) hS hM (zero_le_one.trans hδ) hscale
    hb₀.1 hb₁.1 hb₀.2 hb₁.2 hFd hGd u
    (by have h := abs_le.mp hu; exact ⟨h.1, h.2.trans (by norm_num)⟩)
    hFm hGm I w hw p hPSD hsC hsR
    (fun j hj x y k l => (hbC j hj x y k l).trans (le_mul_of_one_le_right
      (by positivity) (one_le_pow₀ hδ)))
    (fun j hj x y k => (hbR j hj x y k).trans (le_mul_of_one_le_right
      (by positivity) (one_le_pow₀ hδ)))
  exact ⟨h.1, fun j hj => (h.2 j hj).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hδ hj) (correction_budget_pos g d _ n a S M
      (zero_le_one.trans hM)).le)⟩

end SigmaModel.DriftMapFold
