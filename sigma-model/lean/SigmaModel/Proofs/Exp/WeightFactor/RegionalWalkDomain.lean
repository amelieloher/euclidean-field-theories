module

public import SigmaModel.Proofs.Exp.WeightFactor.WalkSetup
import SigmaModel.Proofs.Exp.WindowDomain.Domain
import SigmaModel.Proofs.Obs.Energy.PrecisionSupport

/-! # The restricted windows and matrix domain furnish the finite readout domain (L7073–L7078). -/

public section

namespace SigmaModel.WeightFactor

open Classical MeasureTheory
open scoped Matrix Matrix.Norms.Operator

variable {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']

theorem regionalWalk_of_domain (X : StepOn ℝ n G G') (s : StepState n G G') (R : Finset G')
    (K Km : ℝ) (p : ℕ) (hK : 1 ≤ K) (hKm : 1 ≤ Km)
    (hWindow :
      let E := X.free s.B s.m
      let d := fun x y : X.freeIn s R => X.T.dist x y
      let W := fun v => Matrix.of fun x y : X.freeIn s R =>
        windowCov X.prec X.T.dist E X.range v x y
      let U := fun v => Matrix.of fun x y : X.freeIn s R =>
        windowDefect X.prec X.T.dist E X.range v x y
      let ε := K * Real.exp (-(X.M : ℝ) / K)
      ε ≤ 1 / 8 ∧ (X.walkC s R).PosDef ∧ (X.walkA s R).PosDef ∧
        IsUnit (1 + U 0) ∧
        (Bg.KernelBound d K⁻¹ (X.walkA s R) K K) ∧
        ∀ v ≥ 0, (W v).PosDef ∧
          Bg.KernelBound d K⁻¹ (W v) (K / (1 + v)) (K / (1 + v)) ∧
          Bg.KernelBound d K⁻¹ (U v) (ε / (1 + v)) (ε / (1 + v)))
    (hMatrix :
      let E := X.free s.B s.m
      let T := X.walkT s R
      let abs := fun (D : Matrix (X.freeIn s R) (X.freeIn s R) ℝ) =>
        Matrix.of fun x y => |D x y| * Real.exp (X.T.dist x y / Km)
      let A := abs (X.walkA s R)
      let C := abs (X.walkC s R)
      let U := abs (Matrix.of fun x y : X.freeIn s R =>
        windowDefect X.prec X.T.dist E X.range 0 x y)
      let ε := Km * Real.exp (-(X.M : ℝ) / Km)
      let h := fun k : ℕ => U ^ k * A
      let N := fun k : ℕ => Matrix.of fun x y : X.freeIn s R =>
        (h k) x y / 2 * ‖(T x : Amb n) - T y‖ ^ 2
      let J := fun k : ℕ => Matrix.of fun x y : X.freeIn s R =>
        (h k) x y * ‖(T x : Amb n) - T y‖
      let a := Km * X.big ^ p * X.u ^ 2
      a + Km * ε ≤ 1 / 8 ∧
        (∀ x y, Summable fun k => (h k) x y) ∧
        (∀ x, ∑ y, (C * N 0) x y ≤ a) ∧
        (∀ y, ∑ x, (C * N 0) x y ≤ a) ∧
        (∀ x, ∑ y, J 0 x y ≤ Km * X.big ^ p * X.u) ∧
        (∀ y, ∑ x, J 0 x y ≤ Km * X.big ^ p * X.u) ∧
        ∀ k : ℕ, 1 ≤ k →
          (∀ x, ∑ y, (h k) x y ≤ Km * ε ^ k) ∧
          (∀ y, ∑ x, (h k) x y ≤ Km * ε ^ k) ∧
          (∀ x, ∑ y, (C * N k) x y ≤ Km * ε ^ k) ∧
          (∀ y, ∑ x, (C * N k) x y ≤ Km * ε ^ k) ∧
          (∀ x, ∑ y, J k x y ≤ Km * ε ^ k) ∧
          (∀ y, ∑ x, J k x y ≤ Km * ε ^ k))
    (hScalar : ∀ x : X.freeIn s R,
      let E := X.free s.B s.m
      let C := windowCov X.prec X.T.dist E X.range
      let U := windowDefect X.prec X.T.dist E X.range
      let g := fun (j : ℕ) (v : ℝ) => walkDiag (X.freeIn s R) (C v)
        (fun x y => -U v x y) (j + 1) x
      (Summable fun j : ℕ => |walkDiag (X.freeIn s R) kerOne (U 0) (j + 1) x|) ∧
      (∀ j, IntegrableOn (g j) (Set.Ioi 0)) ∧
      Summable fun j => ∫ v in Set.Ioi (0 : ℝ), |g j v|) :
    RegionalWalk X s R K := by
  obtain ⟨he,_,_,hunit,_,hw⟩ := hWindow
  obtain ⟨hsmall,hs,h0,_,_,_,hk⟩ := hMatrix
  have hK' : 0 ≤ K := zero_le_one.trans hK
  have hε : 0 ≤ K*Real.exp (-(X.M:ℝ)/K) := by positivity
  have hd (x y : X.freeIn s R) : 0 ≤ X.T.dist x y := ObsEnergy.dist_nonneg X.T x y
  have hki : 0 ≤ K⁻¹ := inv_nonneg.mpr hK'
  have hcontract (res : Bool) :
      ‖X.walkC s R*chordMat (if res then X.walkH s R else X.walkA s R) (X.walkT s R)‖ ≤ 1/4 := by
    rcases isEmpty_or_nonempty (X.freeIn s R) with hE|hE
    · let _ : IsEmpty (X.freeIn s R) := hE
      have hh : X.walkC s R*chordMat
          (if res then X.walkH s R else X.walkA s R) (X.walkT s R) = 0 :=
        Subsingleton.elim _ _
      rw [hh,norm_zero]; norm_num
    · obtain ⟨x⟩ := hE
      exact walk_contraction X s R Km p hKm x hunit hsmall hs h0
        (fun k hk' => (hk k hk').2.2.1) res
  have hI (x : X.freeIn s R) := scalarRead_integrable X s R (X.freeIn s R) rfl x
    (hScalar x).2.1 (hScalar x).2.2
  refine ⟨?_,?_,hcontract false,hcontract true,fun x => (hI x).1,fun x => (hI x).2⟩
  · intro v hv
    exact norm_le_rows _ (by positivity)
      (fun i => ExpWindowDomain.absolute_row_le hd hki (hw v hv).2.1 i)
  · intro v hv
    refine (norm_le_rows _ (by positivity : 0 ≤ K*Real.exp (-(X.M:ℝ)/K)/(1+v))
      (fun i => ExpWindowDomain.absolute_row_le hd hki (hw v hv).2.2 i)).trans ?_
    exact div_le_div_of_nonneg_right (he.trans (by norm_num)) (by linarith)

end SigmaModel.WeightFactor

