module

public import SigmaModel.Proofs.Drift.JetDefects.TimeFold
public import SigmaModel.Proofs.Drift.JetDefects.TimeSmooth
public import SigmaModel.Proofs.Drift.JetDefects.Action
import SigmaModel.Proofs.Drift.FiniteSide.Grid
import SigmaModel.Proofs.Drift.FiniteConditional.Density
import all SigmaModel.Proofs.Drift.TorusIntegrals.Kinetic
import all SigmaModel.Proofs.Model.Free.FreeInverse
import SigmaModel.Proofs.Drift.MapFolding.FoldEstimate
import SigmaModel.Proofs.Lift.Chart.Fourier
import SigmaModel.Proofs.Obs.FreeStep.Symbol
import SigmaModel.Proofs.Drift.PlaneMap.Grid
import SigmaModel.Proofs.Obs.FreeStep.Grid

/-!
# Folded local series on a square, L2264–2271 and L2424–2440

The input path has positive precision near zero, and its map entries
are smooth in the time parameter.
-/

public section

open Filter
open scoped Matrix Topology

namespace SigmaModel.DriftJetDefects

noncomputable section

theorem fold_scalar_zero {d : ℕ} {h : ℝ} {T : DriftSeries d Lattice}
    (hh : 0 < h) (hT : IsDriftJetLocal h T) {X : Type} [AddCommGroup X]
    (P : Periods X) (x y : X) :
    ((T.eval 0).fold P).K x y = foldKernel P.lift P.proj (T.K 0) x y := by
  rw [scalar_fold_path hh hT]
  simp [Fin.sum_univ_three]

theorem fold_scalar_smooth {d : ℕ} {h : ℝ} {T : DriftSeries d Lattice}
    (hh : 0 < h) (hT : IsDriftJetLocal h T) {X : Type} [AddCommGroup X]
    (P : Periods X) (x y : X) (n : ℕ) :
    ContDiffAt ℝ n (fun t => ((T.eval t).fold P).K x y) 0 := by
  simp_rw [scalar_fold_path hh hT]
  exact ContDiffAt.sum fun j _ => (contDiffAt_id.pow _).mul contDiffAt_const

theorem fold_quartic_smooth {d : ℕ} {h : ℝ} {T : DriftSeries d Lattice}
    (hh : 0 < h) (hT : IsDriftJetLocal h T) {X : Type} [AddCommGroup X]
    (P : Periods X) (I : Fin 4 → X) (w : Fin 4 → Amb d) (n : ℕ) :
    ContDiffAt ℝ n (fun t => ((T.eval t).fold P).F I w) 0 := by
  simp_rw [quartic_fold_path hh hT]
  exact ContDiffAt.sum fun j _ => (contDiffAt_id.pow _).mul contDiffAt_const

theorem fold_quartic_mix {d : ℕ} {h : ℝ} {T : DriftSeries d Lattice}
    (hh : 0 < h) (hT : IsDriftJetLocal h T) {X : Type} [AddCommGroup X]
    (P : Periods X) (t : ℝ) :
    ((T.eval t).fold P).F =
      (((T.eval 0).fold P).mix ((T.eval 1).fold P) t).F := by
  funext I w
  simp only [DriftTensors.mix, quartic_fold_path hh hT, Fin.sum_univ_two, Fin.val_zero,
    Fin.val_one, pow_zero, one_mul, pow_one, zero_mul, add_zero, one_pow]
  ring

theorem fold_sextic_mix {d : ℕ} (T : DriftSeries d Lattice)
    {X : Type} [AddCommGroup X] (P : Periods X) (t : ℝ) :
    ((T.eval t).fold P).G = (((T.eval 0).fold P).mix ((T.eval 1).fold P) t).G := by
  funext I w
  change driftFoldTensor P T.G I w =
    (1 - t) * driftFoldTensor P T.G I w + t * driftFoldTensor P T.G I w
  ring

theorem fold_scalar_symmetric {d : ℕ} {h : ℝ} {T : DriftSeries d Lattice}
    (hh : 0 < h) (hT : IsDriftJetLocal h T) {X : Type} [AddCommGroup X]
    (P : Periods X) (t : ℝ) : (Matrix.of ((T.eval t).fold P).K).IsSymm := by
  apply Matrix.ext
  intro x y
  change ((T.eval t).fold P).K y x = ((T.eval t).fold P).K x y
  rw [scalar_fold_path hh hT, scalar_fold_path hh hT]
  apply Finset.sum_congr rfl
  intro j _
  obtain ⟨κ, hK, _, _, hturn⟩ := hT.1 j
  rw [hK, LiftChartBounds.fold_conv_symmetric P (FreeStep.even_of_turn fun x => (hturn x).1)]

theorem fold_quartic_multilinear {d : ℕ} {h : ℝ} {T : DriftSeries d Lattice}
    (hh : 0 < h) (hT : IsDriftJetLocal h T) {X : Type} [AddCommGroup X]
    (P : Periods X) (t : ℝ) (I : Fin 4 → X) :
    ∃ A : (Amb d) [×4]→L[ℝ] ℝ, ∀ w, ((T.eval t).fold P).F I w = A w := by
  obtain ⟨A, hA⟩ := DriftMapFold.periodized_tensor_multilinear P hh (T.F 0) (hT.2.1 0) I
  obtain ⟨B, hB⟩ := DriftMapFold.periodized_tensor_multilinear P hh (T.F 1) (hT.2.1 1) I
  refine ⟨A + t • B, fun w => ?_⟩
  rw [quartic_fold_path hh hT]
  simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, pow_zero, one_mul, pow_one, hA, hB]
  rfl

theorem fold_sextic_multilinear {d : ℕ} {h : ℝ} {T : DriftSeries d Lattice}
    (hh : 0 < h) (hT : IsDriftJetLocal h T) {X : Type} [AddCommGroup X]
    (P : Periods X) (t : ℝ) (I : Fin 6 → X) :
    ∃ A : (Amb d) [×6]→L[ℝ] ℝ, ∀ w, ((T.eval t).fold P).G I w = A w :=
  DriftMapFold.periodized_tensor_multilinear P hh T.G hT.2.2 I

/-- Finite square path data bundled with the hypotheses used in its map. -/
structure SquareInput (d L s : ℕ) [NeZero L] [NeZero s] where
  φ : ℝ → ℝ
  T : DriftSeries d Lattice
  h : ℝ
  hh : 0 < h
  hT : IsDriftJetLocal h T
  hφ : IsBump φ
  hL : 8 ≤ L
  F : FormClass
  κ : Lattice → ℝ
  hκ : IsForm F κ
  hK : T.K 0 = convKer κ

namespace SquareInput

variable {d L s : ℕ} [NeZero L] [NeZero s] (D : SquareInput d L s)

@[expose] def P (_ : SquareInput d L s) := Periods.square (L * s) (L * s)
@[expose] def P' (_ : SquareInput d L s) := Periods.square s s
@[expose] def g := ordinaryGrid D.φ L
@[expose] def Q := driftAverageMatrix D.g D.P D.P'
@[expose] def V (t : ℝ) := (D.T.eval t).fold D.P
@[expose] def H (t : ℝ) := Matrix.of (D.V t).K + D.Qᵀ * D.Q
@[expose] def C (t : ℝ) := (D.H t)⁻¹

private theorem grid_regular : ∃ A, D.g.IsRegular A :=
  DriftFiniteSide.ordinary_grid_regular D.hφ D.hL

theorem weight_sum : ∑ k : D.g.block, D.g.weight k = 1 := by
  obtain ⟨A, hA⟩ := D.grid_regular
  exact (Finset.sum_coe_sort D.g.block D.g.weight).trans (FreeStep.weight_sum hA)

theorem q_eq : D.Q = fun y x =>
    ∑ k : D.g.block, if D.P.siteOf D.g D.P' y k = x then D.g.weight k else 0 := by
  funext y x
  unfold Q driftAverageMatrix
  exact (Finset.sum_coe_sort D.g.block _).symm

theorem row_sum (y : Site s s) : ∑ x, D.Q y x = 1 := by
  obtain ⟨A, hA⟩ := D.grid_regular
  exact DriftPlaneMap.average_matrix_row_sum hA D.P D.P' y

theorem initial_precision : (D.H 0).PosDef := by
  have he : Matrix.of (D.V 0).K = DriftTorus.kinetic (L * s) D.κ := by
    ext x y
    change ((D.T.eval 0).fold D.P).K x y = _
    rw [fold_scalar_zero D.hh D.hT, D.hK]
    rfl
  unfold H
  rw [he]
  let K := DriftTorus.kinetic (L * s) D.κ
  have hK : K.PosSemidef := by
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨Matrix.IsHermitian.ext ?_, ?_⟩
    · intro i j
      rw [star_trivial]
      exact DriftTorus.kinetic_symm D.κ (FreeStep.even_of_turn D.hκ.turn) j i
    · simpa only [star_trivial] using DriftTorus.kinetic_nonneg D.hκ
  have hker (x : Site (L * s) (L * s) → ℝ) : K *ᵥ x = 0 ↔ ∃ c : ℝ, ∀ y, x y = c := by
    constructor
    · intro hx
      obtain ⟨c, hc⟩ := DriftTorus.kinetic_constant D.hκ x hx
      exact ⟨c, congrFun hc⟩
    · rintro ⟨c, hc⟩
      funext y
      simp only [Matrix.mulVec, dotProduct, hc, ← Finset.sum_mul, K,
        DriftTorus.kinetic_row_zero D.hκ, zero_mul, Pi.zero_apply]
  have hQ : D.Q *ᵥ (fun _ => 1) = fun _ => 1 := by
    funext y
    simpa only [Matrix.mulVec, dotProduct, mul_one] using D.row_sum y
  exact add_gram_posDef hK hker D.Q hQ

theorem precision_near : ∀ᶠ t in 𝓝 0, (D.H t).PosDef := by
  apply DriftFiniteConditionalAux.precision_positive D.H D.initial_precision
  · intro t
    have hq : (D.Qᵀ * D.Q).IsSymm := by
      change (D.Qᵀ * D.Q)ᵀ = D.Qᵀ * D.Q
      rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    exact (fold_scalar_symmetric D.hh D.hT D.P t).add hq
  · intro x y
    exact ((fold_scalar_smooth D.hh D.hT D.P x y 2).add contDiffAt_const).continuousAt

theorem cov_near : ∀ᶠ t in 𝓝 0, (D.C t).PosSemidef :=
  D.precision_near.mono fun _ ht => ht.inv.posSemidef

theorem quartic_multilinear (t : ℝ) (I : Fin 4 → Site (L * s) (L * s)) :
    ∃ A : (Amb d) [×4]→L[ℝ] ℝ, ∀ w, (D.V t).F I w = A w :=
  fold_quartic_multilinear D.hh D.hT D.P t I

theorem sextic_multilinear (t : ℝ) (I : Fin 6 → Site (L * s) (L * s)) :
    ∃ A : (Amb d) [×6]→L[ℝ] ℝ, ∀ w, (D.V t).G I w = A w :=
  fold_sextic_multilinear D.hh D.hT D.P t I

theorem map_smooth (m : ℕ) (hm : m = 2 ∨ m = 4 ∨ m = 6)
    (I : Fin m → Site s s) (w : Fin m → Amb d) :
    ContDiffAt ℝ 2 (fun t => driftFiniteMap D.Q (D.V t) t m I w) 0 :=
  map_path_smooth (fun k : D.g.block => D.g.weight k) D.weight_sum
    (fun y k => D.P.siteOf D.g D.P' y k) D.Q D.q_eq D.V 2 m hm
    D.quartic_multilinear D.sextic_multilinear (fold_quartic_mix D.hh D.hT D.P)
    (fold_sextic_mix D.T D.P) I w (fun x y => fold_scalar_smooth D.hh D.hT D.P x y 2)
    D.initial_precision D.cov_near

theorem action_reconstruct (fallback : Site (L * s) (L * s) × Fin d)
    (v : Site s s → Amb d) :
    ∀ᶠ t in 𝓝 0, driftFiniteOutputAction D.Q (D.V t) t v =
      (driftFiniteMap D.Q (D.V t) t 2).diag v / 2 +
      t * (driftFiniteMap D.Q (D.V t) t 4).diag v / 24 +
      t ^ 2 * (driftFiniteMap D.Q (D.V t) t 6).diag v / 720 + driftFiniteAreaAction t v := by
  filter_upwards [D.cov_near] with t ht
  exact output_action_reconstruct (fun k : D.g.block => D.g.weight k) D.weight_sum
    (fun y k => D.P.siteOf D.g D.P' y k) (D.V t) D.Q D.q_eq
    (D.quartic_multilinear t) (D.sextic_multilinear t) ht fallback t v

end SquareInput

end

end SigmaModel.DriftJetDefects
