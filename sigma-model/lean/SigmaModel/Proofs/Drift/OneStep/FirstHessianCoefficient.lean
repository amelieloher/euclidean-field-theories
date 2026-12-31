module

public import SigmaModel.Proofs.Drift.OneStep.TimePathPositivity
public import SigmaModel.Proofs.Drift.OneStep.FiniteSchurTime
public import SigmaModel.Proofs.Drift.OneStep.ScalarCorrectionRow
public import SigmaModel.Proofs.Drift.OneStep.MatchedJetLimit
import SigmaModel.Proofs.Drift.PlaneMap.Grid

/-!
# The actual first Hessian coefficient equation

L2387–L2390. The matched first Hessian is the directional Schur
coefficient plus the leading Gaussian correction, with the affine
normalization supplied by the matching.
-/

public section

open Filter
open scoped Topology Matrix

namespace SigmaModel.DriftMapOneStepBounds

open DriftWard DriftMapRegularity FreeStep

theorem first_hessian_coefficient {d L : ℕ} [NeZero L] (hd : 0 < d)
    {φ : ℝ → ℝ} {Ag : ℕ → ℝ} (hg : (ordinaryGrid φ L).IsRegular Ag)
    {h : ℝ} (hh : 0 < h) (T T' : DriftSeries d Lattice)
    (hT : IsDriftJetLocal h T) (hT' : IsDriftJetLocal h T')
    (M : ℝ → DriftTensors d Lattice) {α ζ E c : ℝ} (hE : 0 ≤ E) (hc : 0 < c)
    (hMatch : DriftMapMatches M T' α ζ) (hJet : DriftMapJetBound φ L T M E c)
    (hPos : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ s : ℕ,
      let P := Periods.square (L * (s+3)) (L * (s+3))
      let V := squarePeriods s
      let Q := driftAverageMatrix (ordinaryGrid φ L) P V
      let H := Matrix.of ((T.eval t).fold P).K + Qᵀ * Q
      IsUnit H ∧ H⁻¹.PosSemidef)
    (D : Lattice → ℝ)
    (hD : ∀ x, Tendsto (fun s => squareSchurDirection φ L s (T.K 0 0) (T.K 1 0) 1
      ((squarePeriods s).proj x)) atTop (𝓝 (D x)))
    (R : Fin 2 → DriftTensor d Lattice 2)
    (hR : IsDriftPlaneCorrections φ L (⟨T.K 0,T.F 0,0⟩ : DriftTensors d Lattice) 2 R) :
    T'.K 1 0 = D + scalarCorrectionRow hd (R 0) - α • T'.K 0 0 := by
  let k := T.K 0 0
  let v := T.K 1 0
  let w := T.K 2 0
  let e : Amb d := EuclideanSpace.single ⟨0,hd⟩ 1
  have he : ‖e‖ = 1 := by simp [e]
  have hAbs (j : Fin 3) : Summable fun x => |T.K j 0 x| := by
    obtain ⟨k, hk, hs, _, _⟩ := hT.1 j
    rw [hk]
    simp only [convKer, sub_zero]
    exact hs.of_nonneg_of_le (fun _ => abs_nonneg _) fun x =>
      le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp
        (mul_nonneg hh.le (Finset.sum_nonneg fun _ _ => abs_nonneg _)))
  funext x
  let F (s : ℕ) := iteratedDeriv 1 (fun t =>
    driftSquareMap φ L (s+3) (T.eval t) t 2
      ((squarePeriods s).proj ∘ ![0,x]) (fun _ => e)) 0
  let A (s : ℕ) := (driftFiniteCorrections
    (driftAverageMatrix (ordinaryGrid φ L) (Periods.square (L*(s+3)) (L*(s+3))) (squarePeriods s))
      ((T.eval 0).fold (Periods.square (L*(s+3)) (L*(s+3)))) 2).1
      ((squarePeriods s).proj ∘ ![0,x]) (fun _ => e)
  have hA : Tendsto A atTop (𝓝 (scalarCorrectionRow hd (R 0) x)) := by
    have h := hR 0 ![0,x] (fun _ => e)
    refine h.congr fun s => ?_
    simp only [ite_true, A, squarePeriods, eval_zero_coefficients]
    rw [firstCorrection_forget_sextic, firstCorrection_forget_sextic _
      ((⟨T.K 0,T.F 0,T.G⟩ : DriftTensors d Lattice).fold _)]
    rfl
  have heq (s : ℕ) : F s =
      squareSchurDirection φ L s k v 1 ((squarePeriods s).proj x) + A s := by
    let P := Periods.square (L*(s+3)) (L*(s+3))
    let V := squarePeriods s
    let Q := driftAverageMatrix (ordinaryGrid φ L) P V
    let U (t : ℝ) := (T.eval t).fold P
    have hU : ∀ᶠ t in 𝓝 (0 : ℝ),
        IsUnit (Matrix.of (U t).K + Qᵀ * Q) ∧
          ((Matrix.of (U t).K + Qᵀ * Q)⁻¹ : Matrix _ _ ℝ).PosSemidef :=
      hPos.mono fun t ht => ht s
    obtain ⟨hSmooth,hEntries⟩ := square_time_corrections_smooth hg hh T hT s hU
    have hQ : ∀ y, (∑ z, Q y z) ≠ 0 := by
      intro y
      rw [DriftPlaneMap.average_matrix_row_sum hg]
      exact one_ne_zero
    have hInput : ∀ᶠ t in 𝓝 (0 : ℝ),
        (∀ I, ∃ A : (Amb d) [×4]→L[ℝ] ℝ, ∀ w, (U t).F I w = A w) ∧
        ∀ I, ∃ A : (Amb d) [×6]→L[ℝ] ℝ, ∀ w, (U t).G I w = A w :=
      hEntries.mono fun t ht => ⟨ht 4 (.inl rfl), ht 6 (.inr rfl)⟩
    have hSym := hU.mono fun t ht => square_schur_symmetric Q _ ht.2
    have hU₀ : IsUnit (Matrix.of (foldKernel P.lift P.proj (convKer k)) + Qᵀ * Q) := by
      have h := (mem_of_mem_nhds hU).1
      change IsUnit (Matrix.of ((T.eval 0).fold P).K + Qᵀ * Q) at h
      rw [eval_zero_coefficients] at h
      change IsUnit (Matrix.of (foldKernel P.lift P.proj (T.K 0)) + Qᵀ * Q) at h
      rw [scalar_row_conv hT 0] at h
      exact h
    have hSch := finite_schur_quadratic_path s k v w (hAbs 0) (hAbs 1) (hAbs 2) (V.proj x) hU₀
    have hSchEq (t : ℝ) :
        (1 - Q * (Matrix.of (U t).K + Qᵀ * Q)⁻¹ * Qᵀ : Matrix _ _ ℝ) 0 (V.proj x) =
        squareSchur φ L s (k+t • v+t^2 • w) 0 (V.proj x) := by
      change (1 - Q * (Matrix.of (foldKernel P.lift P.proj (T.eval t).K) + Qᵀ * Q)⁻¹ * Qᵀ :
        Matrix _ _ ℝ) 0 (V.proj x) = _
      rw [eval_scalar_row hT]
      rfl
    have hS : ContDiffAt ℝ 2
        (fun t => (1 - Q * (Matrix.of (U t).K + Qᵀ * Q)⁻¹ * Qᵀ : Matrix _ _ ℝ) 0 (V.proj x)) 0 := by
      simp_rw [hSchEq]
      exact hSch.1
    have hA₁ := hSmooth 2 0 ![0,V.proj x] (fun _ => e)
    have hH₁ := hSmooth 2 1 ![0,V.proj x] (fun _ => e)
    have h := (finite_scalar_time_coefficients Q U hQ hInput 0 (V.proj x) e he hSym
      hS (by simpa using hA₁) (by simpa using hH₁)).1
    simp_rw [hSchEq] at h
    rw [hSch.2.1] at h
    have hI : V.proj ∘ (![0,x] : Fin 2 → Lattice) = ![0,V.proj x] := by
      funext j
      fin_cases j <;> simp
    simpa only [F, A, U, P, V, Q, hI, driftSquareMap, iteratedDeriv_one, squarePeriods] using h
  have hLim : Tendsto F atTop (𝓝 (T'.K 1 0 x + α * T'.K 0 0 x)) := by
    have h := scalar_finite_jet_limit hd hE hc hT' hMatch hJet 1 0 x
    simp only [driftMapTimeJet, matching_scalar_entry hd hMatch] at h
    simpa [F, e] using h
  have hLim' := ((hD x).add hA).congr (fun s => (heq s).symm)
  have hEq := tendsto_nhds_unique hLim hLim'
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  linarith

end SigmaModel.DriftMapOneStepBounds
