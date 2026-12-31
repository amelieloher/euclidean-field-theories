module

public import YMFlow.M1.Proofs.Fe.Mono
public import YMFlow.M1.Proofs.Fe.Deriv
public import YMFlow.M1.Proofs.Fe.Local
public import YMFlow.M1.Proofs.Fe.Poly
public import YMFlow.M1.Proofs.Fe.Bound
public import YMFlow.M1.Proofs.Fe.Gauss
public import YMFlow.M1.Proofs.Fe.Count
public import YMFlow.M1.Proofs.Fe.Lie
public import YMFlow.M1.Proofs.Fe.LieD
public import YMFlow.M1.Proofs.Fe.LieG
public import YMFlow.M1.Proofs.Fe.LieB
public import YMFlow.M1.Proofs.Fe.LieF
public import YMFlow.M1.Proofs.Fe.Final
public import YMFlow.M1.Proofs.Fe.Core
public import Mathlib.Analysis.Complex.ExponentialBounds
public import YMFlow.M1.Statements.Compare
public import YMFlow.M1.Statements.OneStep
public import YMFlow.M1.Statements.Gauss
public import YMFlow.M1.Statements.Facts
public import Mathlib.Analysis.Distribution.TemperateGrowth
import YMFlow.Lib.Graphs.Graphs01
import YMFlow.Lib.Poly.PA1

/-!
# Statement 6.13 (Fe, note:1608-1621)

The note's proof: the moments of the Gaussian field `Z^Λ` (Fact 2.3, `MomentStmt`) and the uniform
bounds of Statement 4.9 (`PartVI`, with the constants of Statement 6.1) give the bounds for the
interpolated gradient; here the argument is organised through the algebra of polynomials in the
coordinates of the path `ϑA + (1-ϑ)J^Λ B + (1-ϑ²)^{1/2} Z^Λ` (helper files `Fe/*.lean`).
-/

public section

namespace YMFlow.M1.Fe

open YMFlow

theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε),
    (_root_.YMFlow.Facts.Gauss.MomentStmt ∧ _root_.YMFlow.Facts.Gauss.IbpStmt ∧
      _root_.YMFlow.Facts.Gauss.ModelIntegralStmt ∧ _root_.YMFlow.Facts.Gauss.LimitStmt ∧
      _root_.YMFlow.Facts.Gauss.RealizeStmt) →
    (_root_.YMFlow.Fluctuation.Stmt N ε K) → (_root_.YMFlow.KForm.Stmt N ε K) →
    (_root_.YMFlow.Interpolation.Stmt N ε K) → _root_.YMFlow.Fe.Stmt N ε K := by
  intro N ε K hGauss hFl hKF _
  obtain ⟨hMom, -, -, -, -⟩ := hGauss
  obtain ⟨η₀, ν₀, hη, hη1, hν₀, hKFall⟩ := hKF
  obtain ⟨c, C, hc, hbody⟩ := hFl η₀ ν₀ hη hη1 hν₀
  intro d
  refine ⟨M0 (Kmom C) (4 * |C| * Lib.Graphs.B1 (c / 4) ^ 4) d, fun D hD => ?_⟩
  refine ⟨(Fintype.card (LieIdx N) : ℝ) ^ 2 * (d : ℝ) ^ 2 *
    M0 (Kmom C) (4 * |C| * Lib.Graphs.B1 (c / 4) ^ 4) d * 2 ^ d,
    fun ν hν c₁ χ₀ F m hm1 S 𝒴 f hAdm hdeg hloc => ?_⟩
  have hVI := (hbody _ (hKFall F m hm1.prev).1).2.2.2.2.2
  have hG := gdata_of_partVI (N := N) hMom hVI hc K.b_pos (F.side (m + 1)) (F.side m)
    (F.side_succ hm1)
  have h3 : 3 ≤ F.βs m := by
    cases m with
    | zero => exact F.data0.three_le
    | succ m' => exact (F.data m' hm1.prev).three_le
  have hL : 1 ≤ Real.log (F.βs m) := by
    exact ((Real.lt_log_iff_exp_lt (by linarith)).2 (lt_of_lt_of_le Real.exp_one_lt_three h3)).le
  refine ⟨Lib.Poly.interpHyp_localEval F m f, fun e he => ?_, fun B r hr hB => ?_⟩
  · obtain ⟨hq, hmeas, hcd, hb⟩ := fe_link hG f hdeg hν
      (LocalVar.dist (F.side_succ hm1) 𝒴) hloc e he (fineDist (F.side_succ hm1) 𝒴 e)
      (fun a => rfl)
    refine ⟨hq, hmeas, hcd, fun A B _ hA hB' => ?_⟩
    obtain ⟨h1, h2⟩ := hb (one_le_two_mul_rpow hL (by linarith)) A B hA hB'
    have hR := rpow_scale_le (D := D) hL d
    have hcoef : 0 ≤ (Fintype.card (LieIdx N) : ℝ) ^ 2 * (d : ℝ) ^ 2 *
        M0 (Kmom C) (4 * |C| * Lib.Graphs.B1 (c / 4) ^ 4) d := by
      have := M0_nonneg (Kmom C) (fun l => Kmom_nonneg C l) (CJ := 4 * |C| * Lib.Graphs.B1 (c / 4) ^ 4)
        (by have := Lib.Graphs.B1_nonneg (c / 4); positivity) d
      positivity
    have hexp := (Real.exp_pos (-(ν * (fineDist (F.side_succ hm1) 𝒴 e : ℝ)))).le
    have key : (Fintype.card (LieIdx N) : ℝ) ^ 2 * (d : ℝ) ^ 2 *
        M0 (Kmom C) (4 * |C| * Lib.Graphs.B1 (c / 4) ^ 4) d * (2 * Real.log (F.βs m) ^ (2 * D + 7)) ^ d *
          Real.exp (-(ν * (fineDist (F.side_succ hm1) 𝒴 e : ℝ))) ≤
        (Fintype.card (LieIdx N) : ℝ) ^ 2 * (d : ℝ) ^ 2 *
          M0 (Kmom C) (4 * |C| * Lib.Graphs.B1 (c / 4) ^ 4) d * 2 ^ d *
          Real.log (F.βs m) ^ ((2 * D + 8) * (d : ℝ)) *
          Real.exp (-(ν * (fineDist (F.side_succ hm1) 𝒴 e : ℝ))) := by
      calc _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR hcoef) hexp
        _ = _ := by ring
    refine ⟨h1.trans key, fun e' he' => ?_⟩
    exact ⟨(h2 e' he').1, (h2 e' he').2.trans key⟩
  · have := fe_zexp hG f hdeg hν (LocalVar.dist (F.side_succ hm1) 𝒴) hloc B hr hB
    exact this

end YMFlow.M1.Fe
