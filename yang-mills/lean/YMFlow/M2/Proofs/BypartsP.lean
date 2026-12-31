module

public import YMFlow.M2.Statements.OneStep
public import YMFlow.M2.Statements.Contraction
public import YMFlow.M1.Statements.OneStep
public import YMFlow.M1.Statements.Energy
public import YMFlow.M1.Statements.Gauss
public import YMFlow.M1.Statements.Step
public import YMFlow.M2.Proofs.BypartsP.Asym
public import YMFlow.M1.Defs.Derivs
public import YMFlow.M1.Defs.Gauge
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import YMFlow.Defs.LocalTerms
public import YMFlow.M1.Defs.Nodes
public import YMFlow.Defs.Lattice
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Ring
public import YMFlow.M1.Statements.Basics
public import YMFlow.M1.Statements.Laws
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import YMFlow.M1.Defs.Common
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import YMFlow.Lib.SUChart.SUChart03
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.LinearAlgebra.Projection
public import YMFlow.M1.Defs.GaussStep
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import YMFlow.Defs.Admissible
public import YMFlow.Paper.Defs.Perturbative
public import YMFlow.Defs.Deriv
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import YMFlow.Defs.Group
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import YMFlow.Lib.Gaussian.Gaussian01
import YMFlow.Lib.Graphs.Graphs01
import YMFlow.Lib.Graphs.Graphs05
import YMFlow.Lib.Laplace.Laplace01
import YMFlow.Lib.Misc.Misc09
import YMFlow.Lib.Misc.Misc10
import YMFlow.Lib.Misc.Misc19
import YMFlow.Lib.Resolvent.Resolvent06
import YMFlow.Lib.Resolvent.Resolvent08
import YMFlow.Lib.SUChart.SUChart06
import YMFlow.Lib.Series.Series03
import YMFlow.Lib.Taylor.Taylor03
import YMFlow.Lib.Taylor.Taylor38
import YMFlow.Lib.Torus.Torus08

/-!
# l.byparts (Lemma 9.3): conditional integration by parts

`lhs(V) = Σ_{e'} Γ(e,e') 𝓔_V[Ψ_{e'}]` (`lhs_eq`, Statement 4.9(vi) for the kernel of `W_0`); at a near
link `e'` (`|e - e'| ≤ ℓ⁵`) the link variable is resampled and integrated by parts on the slice
(`near_link`), with the logarithmic derivative of the weight compared with `-P̃ = -(P + ∂Y^{≤n})` up to
`s(ΔS + ∂(S - S̄)) + s^{n+1}` (`lam_deriv`: x.remainder (Periodisation), x.omission (Difference), the
Taylor expansion of `Y^s`); far links by the decay of `Γ`; the `L^p(𝒰)` norm by Minkowski and x.jensen
(`normPU_le`). `bound_setting` collects the bound `Fb Q(β)` and `ev_Qb` shows `Q(β) ≤ β^{-(n+1)/2+ε}`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.BypartsP

open YMFlow Filter MeasureTheory Matrix
open scoped ENNReal

theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε),
    (_root_.YMFlow.M2.Remainder.Stmt N ε K) → (_root_.YMFlow.M2.Omission.Stmt N ε K) →
    (_root_.YMFlow.M2.JensenP.Stmt N ε K) → (_root_.YMFlow.SmallFine.Stmt N ε K) →
    (_root_.YMFlow.SmoothEnergy.Stmt N ε K) → (_root_.YMFlow.Fluctuation.Stmt N ε K) →
    (_root_.YMFlow.Byparts.Stmt N ε K) → (_root_.YMFlow.CondLaw.Stmt N ε K) →
    _root_.YMFlow.M2.BypartsP.Stmt N ε K := by
  intro N ε K hRem hOm hJen _ hSE hFl _ hCond c Cj q u CW CR H c₁ hc χ₀ hχ D hD n p hp ε₁ hε₁
  by_cases hcp : 0 < c
  swap
  · exact ⟨0, fun W _ F m hm1 _ _ => absurd (W F m hm1.prev 0).c_pos hcp⟩
  have hN : 0 < N := by have := K.two_le_N; omega
  have hPer := hRem.2.2.2.2.2.2.2
  obtain ⟨hA, hB, -, hDc⟩ := hCond
  obtain ⟨-, hJG, hJB⟩ := hJen
  obtain ⟨A₀b, hbad⟩ := hJB c₁ hc χ₀ D hD
  obtain ⟨CJ, hCJ⟩ := hJG p hp (D + 1) (by linarith)
  obtain ⟨Cmix, hmix⟩ := hSE.1 1 le_rfl
  have hDN : DerivNorm.Stmt N := Lib.Torus.DerivNorm_proof N (Lib.Misc.commutant N)
  obtain ⟨Cχ, hCχ, hcut⟩ := Lib.Gaussian.radial_cutoff (F := Lie N) hχ.1 hχ.2.2.1 hχ.2.2.2
  obtain ⟨r, hr0, Kψ, hKψ, hr⟩ := exists_slice_radius (N := N)
  obtain ⟨rT, hrT, CT, hCT, hTay⟩ := Lib.Taylor.taylor_Ys (q := q) (Cj := Cj) K H hcp n
  obtain ⟨rC, hrC, hYs⟩ := ys_contDiffAt (q := q) (Cj := Cj) K H hcp
  obtain ⟨CY, hCY0, hLY⟩ := Lib.Taylor.ly_bound (q := q) (Cj := Cj) K H hcp n
  obtain ⟨CO, hCO, hOC⟩ := omission_grad hOm.2.2 ((n : ℝ) / 2) (by positivity)
  obtain ⟨K₁, hK₁, htail⟩ := exists_tail_bound (N := N) K.c_pos
  obtain ⟨ηc, hηc, hηc1, hcl⟩ := Lib.Resolvent.exists_class (N := N) hcp Cj CW
  obtain ⟨cF, CF, hcF, hBody⟩ := hFl ηc (c / 2) hηc hηc1 (half_pos hcp)
  set rY := min rT rC with hrY
  set r₀ := min (min H.r c₁) (min (K.δ₀ / 4) (min r rY)) with hr₀
  have hr₀0 : 0 < r₀ := lt_min (lt_min H.r_pos hc.1)
    (lt_min (by linarith [K.δ₀_pos]) (lt_min hr0 (lt_min hrT hrC)))
  set GS := |CF| * (4 * Lib.Graphs.B1 (cF / 4) ^ 4)
  set GT := |CF| * (4 * Lib.Graphs.B1 (cF / 2 / 4) ^ 4)
  set Col := 4 * |CF| * Lib.Graphs.B1 (cF / 4) ^ 4
  set MR := (Fintype.card (LieIdx N) : ℝ) * max (CR (2 * D + 8) (1 / 2)) 0
  have hB1 := Lib.Graphs.B1_nonneg (cF / 4)
  have hev := (Lib.Laplace.ev_log_ge 2).and ((ev_scale (2 * D + 7) hr₀0).and ((ev_R (K.R₀ : ℝ) (Nat.cast_nonneg _)).and
    (ev_Qb (GS := GS) (GT := GT) (cF := cF) (Cχ := Cχ) (Kψ := Kψ) (K₁ := K₁)
      (C1 := (ENNReal.ofReal (K.Cj 1)).toReal) (cK := K.c) (CO := CO) (CT := CT) (D := D) (cM := cF)
      (Col := Col) (CY := CY) (MR := MR) (CJ := CJ) (p := p) (ε₁ := ε₁) n K.b (by positivity)
      (mul_nonneg (abs_nonneg _) (by positivity [Lib.Graphs.B1_nonneg (cF / 2 / 4)])) hcF hCχ hKψ hK₁
      ENNReal.toReal_nonneg K.c_pos (by linarith) hcF (by positivity) hCY0 (by positivity) hp hε₁)))
  obtain ⟨A, hAev⟩ := eventually_atTop.1 hev
  refine ⟨max A A₀b, fun W hW F m hm1 S hβ => ?_⟩
  obtain ⟨hL2, ⟨hbig, h3⟩, hR6, hQ⟩ := hAev (F.βs m) ((le_max_left _ _).trans hβ)
  intro Γ J Y R e he he5 f Fb hf g₁ g₂ Φ
  have h3' : 3 * (S.s * Lib.Misc.L7 S) < r₀ := h3
  have hr1 : r₀ ≤ H.r := (min_le_left _ _).trans (min_le_left _ _)
  have hr2 : r₀ ≤ c₁ := (min_le_left _ _).trans (min_le_right _ _)
  have hr3 : r₀ ≤ K.δ₀ / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hr4 : r₀ ≤ r := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hr5 : r₀ ≤ rY := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨hu, -, hSD, hDat⟩ := hW
  have hL : 0 < Real.log (F.βs m) := by linarith
  have hβ1 : 1 ≤ F.βs m := by linarith [Lib.Misc.three_le_beta hm1.prev]
  have hs1 : S.s ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hβ1 (by norm_num)
  have hRs : ContDiff ℝ 1 (remainderR F m hm1.prev (W F m hm1.prev)) :=
    (Lib.Taylor.contDiff_of_smoothSlices (hPer q c Cj F m hm1.prev (W F m hm1.prev) 0).1).of_le (by norm_num)
  have hYd : ∀ B, ContDiff ℝ 1 (Yfun (W F m hm1.prev) H n S.s hm1.prev B) := fun B =>
    contDiff_Yfun hcp (W F m hm1.prev) H n S.s hm1 hRs B
  have hPV := (hBody (W F m hm1.prev 0).kernel
    (hcl (W F m hm1.prev 0).toLocalTerms (hSD F m hm1.prev))).2.2.2.2.2 (F.side (m + 1)) (F.side m)
    (F.side_succ hm1)
  obtain ⟨hPD, hq, -, -, -, -, -, -, hΓ, hJd, -⟩ := hPV
  set eF : FreeT K.b (F.side m) := ⟨e, he⟩
  refine ⟨fun V _ => (lhs_eq S hA hDc hN hc hχ hL (W F m hm1.prev 0).kernel hPD f
      (fun B => Yfun (W F m hm1.prev) H n S.s hm1.prev B) V (hf.2.1 _) (hYd _) eF).1,
    (measurable_Phi hA hDc hN hc hχ S f hf (fun B => Yfun (W F m hm1.prev) H n S.s hm1.prev B)
      (continuous_Yfun_pair hcp (W F m hm1.prev) H n S.s hm1 hRs.continuous) hYd Γ J e).aemeasurable, ?_⟩
  have hb := bound_setting hA hDc hDN hN hc hχ (Lib.Resolvent.absSU_mul hN) Lib.Resolvent.absSU_inv (Lib.SUChart.absSU_expSU_le hN) S H
    hCχ hcut hr hKψ W hu hDat hPer hcp n (rY := rY) (CT := CT)
    (fun e' A B hlt => hTay (W F m hm1.prev) (F.side m) (F.side (m + 1)) (F.side_succ hm1) e' A B S.s
      (Lib.Graphs.s_pos S) hs1 (hlt.trans_le (min_le_left _ _))) hCT
    (fun P hP => hYs (W F m hm1.prev) (F.side m) (F.side (m + 1)) (F.side_succ hm1) P S.s (Lib.Graphs.s_pos S)
      (hP.trans_le (min_le_right _ _)))
    (hmix F m hm1.prev).1 hCO (fun U e => hOC F m hm1.prev U e) hK₁ htail
    (Lib.Misc.gaugeInv_energy F hA hB m hm1.prev) hPD hcF (fun y => (hq y).1) (Col := Col) (by positivity)
    (fun f => (Lib.Series.sum_free_le _ fun _ => abs_nonneg _).trans (Lib.Graphs.colsum_le (F.side_succ hm1) hcF _ hJd f))
    hcF hΓ hCY0
    (fun e' A B j hj L hL Z => hLY (W F m hm1.prev) (F.side m) (F.side (m + 1)) (F.side_succ hm1) e' A B j hj
      L hL Z) hp (hbad p hp F m hm1 S ((le_max_right _ _).trans hβ)) (CJ := CJ)
    (fun e' => hCJ c₁ χ₀ D F m hm1 S e') hL2 hbig
    (h3'.trans_le hr1) (h3'.trans_le hr2) (by linarith) (by linarith) (by linarith)
    hR6 f hf eF he5
  exact hb.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hQ hf.2.2.1))

end YMFlow.M2.Proofs.BypartsP
