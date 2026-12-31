module

public import SigmaModel.Proofs.Drift.OneStep.TimeCorrectionDerivative
public import SigmaModel.Proofs.Drift.OneStep.FirstHessianCoefficient
import SigmaModel.Proofs.Drift.PlaneMap.Grid

/-!
# The second scalar time coefficient on squares

L2406–L2408. The finite order-two coefficient is the second
scalar direction, half the curvature in the first direction,
the first derivative of the first correction and the leading
second correction.
-/

public section

open Filter
open scoped Topology Matrix

namespace SigmaModel.DriftMapOneStepBounds

open DriftWard DriftMapRegularity FreeStep

theorem square_second_hessian_coefficient {d L : ℕ} [NeZero L] (hd : 0 < d)
    {φ : ℝ → ℝ} {Ag : ℕ → ℝ} (hg : (ordinaryGrid φ L).IsRegular Ag)
    {F : FormClass} {h ε a R : ℝ} (hh : 0 < h) (hε : 0 < ε) (ha : 0 < a) (hR : 0 ≤ R)
    (hsetup : ∀ k, IsDriftScalar F h ε k →
      (∀ p : Fin 2 → ℝ, (∀ i, |p i| ≤ Real.pi) → 0 ≤ formSymbol k p) ∧
      ∃ C, (ordinaryGrid φ L).IsCovariance k C ∧
        ∀ x y, |C x y| ≤ R * Real.exp (-a * euclNorm (y-x)))
    (T : DriftSeries d Lattice) (hT : IsDriftJetLocal h T)
    (hForm : IsForm F (T.K 0 0)) (hA₁ : driftAffine (T.K 1 0) = 0)
    (hA₂ : driftAffine (T.K 2 0) = 0) (s : ℕ) (x : Site (s+3) (s+3)) :
    let e : Amb d := EuclideanSpace.single ⟨0,hd⟩ 1
    let W := localized_series_direction T hT 1 hA₁ (T.F 1) (hT.2.1 1)
    iteratedDeriv 2 (fun t => driftSquareMap φ L (s+3) (T.eval t) t 2 ![0,x]
      (fun _ => e)) 0 / 2 =
      squareSchurDirection φ L s (T.K 0 0) (T.K 2 0) 1 x +
      squareSchurDirection φ L s (T.K 0 0) (T.K 1 0) 2 x / 2 +
      squareCorrectionDerivative (L := L) φ s (T.eval 0) W 2 0 ![0,x] (fun _ => e) +
      squareCorrections φ L s (T.eval 0) 2 1 ![0,x] (fun _ => e) := by
  intro e W
  have he : ‖e‖ = 1 := by simp [e]
  have hPos := time_path_positive hg hh hε ha hR hsetup T hT hForm hA₁ hA₂
  let P := Periods.square (L*(s+3)) (L*(s+3))
  let V := squarePeriods s
  let Q := driftAverageMatrix (ordinaryGrid φ L) P V
  let U (t : ℝ) := (T.eval t).fold P
  let k := T.K 0 0
  let v := T.K 1 0
  let w := T.K 2 0
  have hAbs (j : Fin 3) : Summable (fun x => |T.K j 0 x|) :=
    (localized_row_data hT j).1.of_nonneg_of_le (fun _ => abs_nonneg _) fun x =>
      le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp (mul_nonneg hh.le
        (Finset.sum_nonneg fun _ _ => abs_nonneg _)))
  have hU : ∀ᶠ t in 𝓝 (0 : ℝ),
      IsUnit (Matrix.of (U t).K + Qᵀ*Q) ∧
        ((Matrix.of (U t).K+Qᵀ*Q)⁻¹ : Matrix _ _ ℝ).PosSemidef :=
    hPos.mono fun t ht => ht s
  obtain ⟨hSmooth,hEntries⟩ := square_time_corrections_smooth hg hh T hT s hU
  have hQ : ∀ y, (∑ z,Q y z) ≠ 0 := by
    intro y
    rw [DriftPlaneMap.average_matrix_row_sum hg]
    exact one_ne_zero
  have hInput : ∀ᶠ t in 𝓝 (0:ℝ),
      (∀ I, ∃ A : (Amb d) [×4]→L[ℝ] ℝ, ∀ w, (U t).F I w = A w) ∧
      ∀ I, ∃ A : (Amb d) [×6]→L[ℝ] ℝ, ∀ w, (U t).G I w = A w :=
    hEntries.mono fun t ht => ⟨ht 4 (.inl rfl),ht 6 (.inr rfl)⟩
  have hSym := hU.mono fun t ht => square_schur_symmetric Q _ ht.2
  have hU₀ : IsUnit (Matrix.of (foldKernel P.lift P.proj (convKer k)) + Qᵀ*Q) := by
    have h := (mem_of_mem_nhds hU).1
    change IsUnit (Matrix.of ((T.eval 0).fold P).K + Qᵀ*Q) at h
    rw [eval_zero_coefficients] at h
    change IsUnit (Matrix.of (foldKernel P.lift P.proj (T.K 0)) + Qᵀ*Q) at h
    rw [scalar_row_conv hT 0] at h
    exact h
  have hSch := finite_schur_quadratic_path s k v w (hAbs 0) (hAbs 1) (hAbs 2) x hU₀
  have hSchEq (t : ℝ) :
      (1-Q*(Matrix.of (U t).K+Qᵀ*Q)⁻¹*Qᵀ : Matrix _ _ ℝ) 0 x =
        squareSchur φ L s (k+t • v+t^2 • w) 0 x := by
    change (1-Q*(Matrix.of (foldKernel P.lift P.proj (T.eval t).K)+Qᵀ*Q)⁻¹*Qᵀ :
      Matrix _ _ ℝ) 0 x = _
    rw [eval_scalar_row hT]
    rfl
  have hS : ContDiffAt ℝ 2
      (fun t => (1-Q*(Matrix.of (U t).K+Qᵀ*Q)⁻¹*Qᵀ : Matrix _ _ ℝ) 0 x) 0 := by
    simp_rw [hSchEq]
    exact hSch.1
  have hA := hSmooth 2 0 ![0,x] (fun _ => e)
  have hH := hSmooth 2 1 ![0,x] (fun _ => e)
  have h := (finite_scalar_time_coefficients Q U hQ hInput 0 x e he hSym
    hS (by simpa using hA) (by simpa using hH)).2
  simp_rw [hSchEq] at h
  rw [hSch.2.2] at h
  have hDeriv := time_correction_derivative_eq hg hh hε ha hR hsetup T hT hForm hA₁ hA₂
    s 2 0 ![0,x] (fun _ => e)
  simp only [squareCorrections,ite_true] at hDeriv
  rw [hDeriv] at h
  exact h

end SigmaModel.DriftMapOneStepBounds
