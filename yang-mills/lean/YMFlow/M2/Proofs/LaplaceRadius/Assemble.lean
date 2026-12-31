module

public import YMFlow.M2.Proofs.LaplaceRadius.QGrad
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
public import YMFlow.M1.Statements.Gauss
public import YMFlow.Defs.Admissible
public import YMFlow.Paper.Defs.Perturbative
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import YMFlow.Paper.Defs.Formal
public import YMFlow.M1.Defs.Torus
public import YMFlow.Lib.Torus.Torus07
public import YMFlow.Lib.OneStep.OneStep04
import YMFlow.Lib.Gaussian.Gaussian05
import YMFlow.Lib.OneStep.OneStep06
import YMFlow.Lib.OneStep.OneStep12
import YMFlow.Lib.SUChart.SUChart07
import YMFlow.Lib.Series.Series05
import YMFlow.Lib.Series.Series10
import YMFlow.Lib.Taylor.Taylor02
public import YMFlow.Lib.Taylor.Taylor10
import YMFlow.Lib.Taylor.Taylor35
import YMFlow.Lib.Torus.Torus04

/-!
# The Hessian of `Φ` near the flat field, and the coercivity

`D²Φ(A)[D,D] ≥ D²Φ(0)[D,D] - (C_W S |A| + M_Q (|A| + |B|) 4|XB|) Σ|D_e|²` and
`D²Φ(0)[D,D] = ⟨D, M^Λ D⟩ ≥ c_M Σ|D_e|²` (free links), so `D²Φ(A) ≥ ½ M^Λ` when the bracket is at
most `c_M/2`. Taylor along `t ↦ Φ(tA)`: `Φ(0) ≥ 0`, `DΦ(0)A = Dχ_B(0)A` (`DW^Λ(0) = 0`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.LaplaceRadius

variable {N : ℕ} {ε : ℝ}

theorem ray_deriv2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E → ℝ} {A : E}
    {t : ℝ} (hF : ContDiffAt ℝ 2 F (t • A)) :
    ContDiffAt ℝ 2 (fun s : ℝ => F (s • A)) t ∧
      iteratedDeriv 2 (fun s : ℝ => F (s • A)) t = iteratedFDeriv ℝ 2 F (t • A) ![A, A] := by
  set L : ℝ →L[ℝ] E := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) A with hLdef
  have hL : ∀ s : ℝ, L s = s • A := fun s => rfl
  have hF' : ContDiffAt ℝ (2 : ℕ) F (L t) := by rw [hL]; exact hF
  have hfun : (fun s : ℝ => F (s • A)) = F ∘ L := by
    funext s; simp only [Function.comp_apply, hL]
  rw [hfun]
  refine ⟨hF'.comp t L.contDiff.contDiffAt, ?_⟩
  rw [iteratedDeriv_eq_iteratedFDeriv, Lib.Taylor.iteratedFDeriv_comp_clm_at L hF' le_rfl,
    ContinuousMultilinearMap.compContinuousLinearMap_apply, hL]
  congr 1
  funext i
  rw [hL, one_smul]
  fin_cases i <;> rfl

/-- `D²Φ(0)[D, D] = ⟨D, M^Λ D⟩` for `D` vanishing on the tree. -/
theorem sum_stepMat (p : BlockParams) {Lc Lf : ℕ+} (Kk : Kern) (D : Field (Torus Lf) (Lie N))
    (hD : ∀ e, inTreeT p.b e → D e = 0) :
    ∑ e, ∑ e', perKern Lf Lf Kk e e' * inner ℝ (D e) (D e') +
      ∑ e, ∑ e', (∑ f, TbT p Lc Lf f e * TbT p Lc Lf f e') * inner ℝ (D e) (D e') =
      ∑ e : FreeT p.b Lf, ∑ e' : FreeT p.b Lf,
        stepMatT p Lc Lf Kk e e' * inner ℝ (D e.1) (D e'.1) := by
  rw [← Finset.sum_add_distrib]
  rw [(@Lib.Gaussian.sum_free p.b _ _ (fun e he => by simp [hD e he]))]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← Finset.sum_add_distrib]
  rw [(@Lib.Gaussian.sum_free p.b _ _ (fun e' he' => by simp [hD e' he']))]
  refine Finset.sum_congr rfl fun e' _ => ?_
  simp only [stepMatT, KMat, TbMat, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply]
  ring

variable (K : Construction N ε) {c : ℝ} {Cj : ℕ → ℝ} (W : LocalAction N c Cj)
  {rW CW : ℝ} (hch : Lib.OneStep.ChartBound N rW CW) (hCW : 0 ≤ CW) {rQ MQ : ℝ} (hH : Lib.Torus.HqBound K rQ MQ)
  {S : ℝ} (hS : ∑' X, (cNorm (W.a X) X 3).toReal * (X.card : ℝ) ≤ S) {cM : ℝ}
  {Lc : ℕ+}
  (hM : ∀ D : FreeT K.params.b (K.fineSide Lc) → Lie N, cM * ∑ e, ‖D e‖ ^ 2 ≤
    ∑ e, ∑ e', stepMatT K.params Lc (K.fineSide Lc) W.kernel e e' * inner ℝ (D e) (D e'))

include hch hCW hH hS hM in
/-- **The Hessian bound** at `A` for the direction `D`. -/
theorem hess_at {A : Field (Torus (K.fineSide Lc)) (Lie N)} {B : Field (Torus Lc) (Lie N)}
    (hAW : ‖A‖ < rW) (hAQ : ‖A‖ < rQ) (hB : ‖B‖ < rQ)
    (hsmall : CW * S * ‖A‖ + MQ * (‖A‖ + ‖B‖) * (4 * (Lib.Taylor.XB K).card) ≤ cM / 2)
    (D : Field (Torus (K.fineSide Lc)) (Lie N)) (hD : ∀ e, inTreeT K.b e → D e = 0) :
    ContDiffAt ℝ 2 (fun t : ℝ => torusPhi K W (expField (A + t • D)) (expField B)) 0 ∧
      (1 / 2 : ℝ) * ∑ e : FreeT K.params.b (K.fineSide Lc), ∑ e' : FreeT K.params.b (K.fineSide Lc),
          stepMatT K.params Lc (K.fineSide Lc) W.kernel e e' * inner ℝ (D e.1) (D e'.1) ≤
        iteratedDeriv 2 (fun t : ℝ => torusPhi K W (expField (A + t • D)) (expField B)) 0 := by
  have hrQ : 0 < rQ := lt_of_le_of_lt (norm_nonneg B) hB
  have hψ := Lib.OneStep.psi_contDiffAt hch hCW W.toLocalTerms (K.fineSide Lc) hAW
  have hχ := Lib.Torus.chiQ_contDiffAt hH B hB hAQ
  have hfun : (fun t : ℝ => torusPhi K W (expField (A + t • D)) (expField B)) =
      fun t : ℝ => (fun A' => W.onTorus (expField A') + Lib.Torus.chiQ K B A') (A + t • D) := rfl
  obtain ⟨h1, h2⟩ := Lib.Taylor.line_deriv2 (hψ.add hχ) D
  rw [hfun]
  refine ⟨h1, ?_⟩
  have e : (fun x => W.onTorus (expField x) + Lib.Torus.chiQ K B x) =
      (fun x : Field (Torus (K.fineSide Lc)) (Lie N) => W.onTorus (expField x)) + Lib.Torus.chiQ K B := rfl
  rw [h2, e, iteratedFDeriv_add_apply hψ hχ, add_apply]
  have hψl := Lib.OneStep.psi_lip hch hCW W.toLocalTerms (K.fineSide Lc) hAW D
  have hχl := Lib.Series.chiQ_lip hH B hB hAQ D
  rw [Lib.OneStep.psi_hess] at hψl
  rw [Lib.Taylor.chiQ_hess_zero hH hrQ, Lib.Series.sum_norm_sq_expand] at hχl
  have hsum := sum_stepMat (Lc := Lc) K.params W.kernel D hD
  set Q := ∑ e : FreeT K.params.b (K.fineSide Lc), ∑ e' : FreeT K.params.b (K.fineSide Lc),
    stepMatT K.params Lc (K.fineSide Lc) W.kernel e e' * inner ℝ (D e.1) (D e'.1)
  set T := ∑ e, ‖D e‖ ^ 2
  have hT : T = ∑ e : FreeT K.params.b (K.fineSide Lc), ‖D e.1‖ ^ 2 :=
    (@Lib.Gaussian.sum_free K.params.b _ _ (fun e he => by simp [hD e he]))
  have hQ : cM * T ≤ Q := by rw [hT]; exact hM (fun e => D e.1)
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hS' : CW * (∑' X, (cNorm (W.a X) X 3).toReal * (X.card : ℝ)) * ‖A‖ * T ≤ CW * S * ‖A‖ * T :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hS hCW)
      (norm_nonneg _)) hT0
  have hE : (CW * S * ‖A‖ + MQ * (‖A‖ + ‖B‖) * (4 * (Lib.Taylor.XB K).card)) * T ≤ cM / 2 * T :=
    mul_le_mul_of_nonneg_right hsmall hT0
  have a1 := (abs_le.1 hψl).1
  have a2 := (abs_le.1 hχl).1
  nlinarith

theorem onTorus_flat {L : ℕ+} : W.onTorus (expField (0 : Field (Torus L) (Lie N))) = 0 := by
  unfold LocalTerms.onTorus
  have h : ∀ x : Pt (Torus L), translate (liftPt x) (periodic L (expField (0 : Field (Torus L) (Lie N)))) =
      (1 : Field ℤ (SU N)) := by
    intro x; funext e; simp [translate, periodic, expField, Lib.SUChart.expSU_zero']
  simp [h, W.flat]

theorem chiQ_nonneg {Lf : ℕ+} (B : Field (Torus Lc) (Lie N)) (A : Field (Torus Lf) (Lie N)) :
    0 ≤ Lib.Torus.chiQ K B A := by
  rw [Lib.Torus.chiQ_eq]
  exact Finset.sum_nonneg fun f _ => Lib.Torus.Hq_nonneg K f.2 _

include hch hCW hH hS hM in
/-- **The coercivity**: `Φ(exp A, exp B) ≥ ¼ c_M Σ|A_e|² - |Λ_c| M_Q |B| |A|`. -/
theorem coerc_at {A : Field (Torus (K.fineSide Lc)) (Lie N)} {B : Field (Torus Lc) (Lie N)}
    (hAW : ‖A‖ < rW) (hAQ : ‖A‖ < rQ) (hB : ‖B‖ < rQ)
    (hsmall : CW * S * ‖A‖ + MQ * (‖A‖ + ‖B‖) * (4 * (Lib.Taylor.XB K).card) ≤ cM / 2)
    (hA : ∀ e, inTreeT K.b e → A e = 0) :
    cM / 4 * ∑ e, ‖A e‖ ^ 2 - Fintype.card (Link (Torus Lc)) * MQ * ‖B‖ * ‖A‖ ≤
      torusPhi K W (expField A) (expField B) := by
  set F := fun A' : Field (Torus (K.fineSide Lc)) (Lie N) => W.onTorus (expField A') + Lib.Torus.chiQ K B A'
  set f := fun s : ℝ => F (s • A)
  have hrQ : 0 < rQ := lt_of_le_of_lt (norm_nonneg B) hB
  have hMQ : 0 ≤ MQ := by
    have := (hH (0 : Dir) 0 (Metric.mem_ball_self hrQ)).2 0 (Nat.zero_le _)
    exact (norm_nonneg _).trans this
  have hS0 : 0 ≤ S := le_trans (tsum_nonneg fun X => mul_nonneg ENNReal.toReal_nonneg
    (Nat.cast_nonneg _)) hS
  have hnorm : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖t • A‖ ≤ ‖A‖ := fun t ht => by
    rw [norm_smul, Real.norm_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  have hFc : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 2 F (t • A) := fun t ht =>
    (Lib.OneStep.psi_contDiffAt hch hCW W.toLocalTerms (K.fineSide Lc) ((hnorm t ht).trans_lt hAW)).add
      (Lib.Torus.chiQ_contDiffAt hH B hB ((hnorm t ht).trans_lt hAQ))
  set T := ∑ e, ‖A e‖ ^ 2
  have hT : T = ∑ e : FreeT K.params.b (K.fineSide Lc), ‖A e.1‖ ^ 2 :=
    (@Lib.Gaussian.sum_free K.params.b _ _ (fun e he => by simp [hA e he]))
  have hm : ∀ t ∈ Set.Icc (0 : ℝ) 1, cM / 2 * T ≤ iteratedDeriv 2 f t := by
    intro t ht
    have hs' : CW * S * ‖t • A‖ + MQ * (‖t • A‖ + ‖B‖) * (4 * (Lib.Taylor.XB K).card) ≤ cM / 2 := by
      have h1 := hnorm t ht
      have h2 : CW * S * ‖t • A‖ ≤ CW * S * ‖A‖ := mul_le_mul_of_nonneg_left h1 (mul_nonneg hCW hS0)
      have h3 : MQ * (‖t • A‖ + ‖B‖) * (4 * (Lib.Taylor.XB K).card) ≤ MQ * (‖A‖ + ‖B‖) * (4 * (Lib.Taylor.XB K).card) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hMQ) (by positivity)
      linarith
    have h := (hess_at K W hch hCW hH hS hM ((hnorm t ht).trans_lt hAW) ((hnorm t ht).trans_lt hAQ)
      hB hs' A hA).2
    have h' := (Lib.Taylor.line_deriv2 (hFc t ht) A).2
    change _ ≤ iteratedDeriv 2 (fun s : ℝ => F (t • A + s • A)) 0 at h
    rw [h'] at h
    rw [(ray_deriv2 (hFc t ht)).2]
    have hQ := hM (fun e => A e.1)
    rw [← hT] at hQ
    linarith
  have hf : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 2 f t := fun t ht => (ray_deriv2 (hFc t ht)).1
  have htay := Lib.Taylor.taylor_lower hf hm
  obtain ⟨L, hL, hLb⟩ := chiQ_grad hH B hB (Lf := K.fineSide Lc)
  have hF' : HasFDerivAt F (0 + L) 0 := (Lib.OneStep.psi_hasFDerivAt_zero W.toLocalTerms _).add hL
  have hl : HasDerivAt (fun s : ℝ => s • A) A 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const A
  have hd : HasDerivAt f ((0 + L) A) 0 := by
    have h0 : HasFDerivAt F (0 + L) ((fun s : ℝ => s • A) 0) := by simpa using hF'
    exact h0.comp_hasDerivAt (0 : ℝ) hl
  rw [hd.deriv] at htay
  have hf0 : 0 ≤ f 0 := by
    simp only [f, F, zero_smul, onTorus_flat, zero_add]
    exact chiQ_nonneg K B 0
  have hf1 : f 1 = torusPhi K W (expField A) (expField B) := by simp only [f, F, one_smul]; rfl
  have hLA := (abs_le.1 (hLb A)).1
  simp only [zero_add] at htay
  rw [← hf1]
  linarith

end YMFlow.M2.Proofs.LaplaceRadius
