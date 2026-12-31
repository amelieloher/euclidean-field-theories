module

public import YMFlow.M2.Proofs.FormalTorus.TB.Fun
public import YMFlow.M2.Proofs.FormalTorus.TB.Per
public import YMFlow.M2.Proofs.FormalTorus.SB.Seed
public import YMFlow.M1.Statements.Gauss
public import YMFlow.Paper.Defs.S9
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Order
public import YMFlow.Lib.Majorant.Majorant01
public import YMFlow.Lib.Majorant.Majorant04
import YMFlow.Lib.Misc.Misc05
import YMFlow.Lib.Misc.Misc12
import YMFlow.Lib.Poly.Poly04
import YMFlow.Lib.Resolvent.Resolvent03
import YMFlow.Lib.Taylor.Taylor35
import YMFlow.Lib.Torus.Torus07
import YMFlow.Lib.Torus.Torus12
import YMFlow.Lib.Ward.Ward01

/-!
# x.formaltorus, helper: the exact identity `FormalTorus.PartExact`
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open Function MeasureTheory

namespace YMFlow.M2.Proofs.FormalTorus.TB

open YMFlow YMFlow.M2 FZ PU

variable {N : ℕ} {ε : ℝ}

/-- l.km and l.fluctuation (vi) for `K_m` on a pair of tori. -/
theorem level_torus (K : Construction N ε) (hKm : KmAll.Stmt N ε K) (hFl : _root_.YMFlow.Fluctuation.Stmt N ε K)
    (m : ℕ) {Lc Lf : ℕ+} (hL : (Lf : ℕ) = K.b * Lc) :
    (stepMatT K.params Lc Lf (Kseq K.params m)).PosDef ∧
    (∀ e e' : Link ℤ, gammaT K.params Lc Lf (Kseq K.params m) (projLink Lf e) (projLink Lf e') =
      ∑' v : Pt ℤ, (Kseq K.params m).gamma K.params e (e'.1 + (Lf : ℤ) • v, e'.2)) ∧
    ∀ e f : Link ℤ, jmapT K.params Lc Lf (Kseq K.params m) (projLink Lf e) (projLink Lc f) =
      ∑' v : Pt ℤ, (Kseq K.params m).jmap K.params e (f.1 + (Lc : ℤ) • v, f.2) := by
  obtain ⟨-, -, c₀, ν₀, C₀, hc₀, hc₀1, hν₀, -, hB, -⟩ := hKm
  obtain ⟨cF, CF, hcF, hF⟩ := hFl c₀ ν₀ hc₀ hc₀1 hν₀
  have h := (hF _ (hB m 0).1.2.1).2.2.2.2.2 Lc Lf hL
  exact ⟨h.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩

theorem PF_deg {Fi Co Fi' Co' : Type} (qF : Fi → Fi') (qC : Co → Co') {P : MFam Fi Co N} {D : ℕ}
    (hP : P.DegLE D) : (PF qF qC P).DegLE D := by
  intro d hd
  unfold PF
  rw [hP d hd]
  funext t
  simp [PA, pk_zero]

/-- The setting at one level: the domain of the recursion with two covariances. -/
theorem level_dom (K : Construction N ε) (Kq : Kern) {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (hΓ : ∀ e e', |Kq.gamma K.params e e'| ≤ C * Real.exp (-(c * ldist e e')))
    (hJ : ∀ e f, |Kq.jmap K.params e f| ≤ C * Real.exp (-(c * pdist e.1 (coarseZ K.params.b f.1)))) (Lf : ℕ+) :
    Dom (posZ K.b) (gammaZ K Kq) (perGammaZ K Kq Lf) (jZ K Kq) (Lib.Majorant.Gm K.b c C)
      (fun _ _ => ENNReal.ofReal (Lib.Majorant.mGc c C).toReal) (Lib.Majorant.Sm K.b c C) (Lib.Majorant.SJm K.b c C) (ENNReal.ofReal (Lib.Majorant.mGc c C).toReal)
      (1 + ENNReal.ofReal C) (1 + ENNReal.ofReal C) (1 + Lib.Majorant.mGc c C) (Lib.Majorant.mGc c C) :=
  FZ.dom_K K Kq hc hC hΓ hJ (perGammaZ K Kq Lf) (per_bound K Kq hc hC hΓ Lf)

theorem vproj_level (hH : HeatOps.Stmt N) (K : Construction N ε) {n : ℕ} (Fd : PertFlow K n) (H : HaarChart N)
    (m' : ℕ) {Lc Lf : ℕ+} (hL : (Lf : ℕ) = K.b * Lc) (i : ℕ) :
    VProj (qFi K.b Lf) (projLink Lc) (seedZ K H n (actionForms (Fd.W m')) (i + 1))
      (YT K H n (actionForms (Fd.W m')) Lc Lf (i + 1)) := by
  obtain ⟨B, hB⟩ := SB.level_bound Fd (ν := 0) (by have := Lib.Misc.flow_c_pos Fd; linarith) (j := i + 1) (by omega)
  exact vproj_seed hH K H n _ (fun k => Lib.Torus.heatTorusDomain_actionForms K (Fd.W m') hL k) i
    fun d => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hB H m' d)

theorem exact_proof (K : Construction N ε) (hH : HeatOps.Stmt N) (hKm : KmAll.Stmt N ε K)
    (hFl : _root_.YMFlow.Fluctuation.Stmt N ε K) : _root_.YMFlow.M2.FormalTorus.PartExact N ε K := by
  intro n Fd H m' Lc Lf f d j ν hL hν hf hfin B
  obtain ⟨c, C, hc, hC, hdec⟩ := Lib.Misc.decay_Km K hKm hFl
  obtain ⟨hΓ, hJ⟩ := hdec m'
  obtain ⟨hpd, hΓT, hJT⟩ := level_torus K hKm hFl m' hL
  set Kq := Kseq K.params m'
  have hcov : CovPSDT N (gammaT K.params Lc Lf Kq) := Lib.Resolvent.covPSDT_gammaT _ _ _ _ hpd
  have hsym := Lib.Resolvent.gammaT_symm _ _ _ _ hpd
  have hb : K.b ∣ (Lf : ℕ) := ⟨Lc, hL⟩
  have hd := level_dom K Kq hc hC hΓ hJ Lf
  obtain ⟨YB, hYB, hY⟩ := SB.seed_ybound Fd j le_rfl (by have := Lib.Misc.flow_c_pos Fd; linarith)
  have hF := Lib.Majorant.input_FN K.b hν.le f hf hfin
  have hFd := Lib.Majorant.toFine_degLE K.b hf
  have hs : ∀ d, Summable (f.toFine K.b d) := fun e =>
    summable_of_TS (fun _ => le_rfl) (ne_top_of_le_ne_top hF (Lib.Majorant.TS_le_FN (posZ K.b) _ e))
  have hpush := PU.push_avg (proj_K K Kq hL hΓT hJT) hd (fun i => seedZ K H n (actionForms (Fd.W m')) i)
    (YT K H n (actionForms (Fd.W m')) Lc Lf) (vproj_level hH K Fd H m' hL) _ (fun _ _ _ => le_rfl) hYB j
    (hY H m') (f.toFine K.b) _ d (fun _ _ => le_rfl) hFd hF
  have hdeg : ZPoly.DegLE (formalAvgZPer (gammaZ K Kq) (perGammaZ K Kq Lf) (jZ K Kq)
      (fun i => seedZ K H n (actionForms (Fd.W m')) i) j (f.toFine K.b)) (d + j) :=
    FZ.avg_deg _ _ _ _ (fun i e he => SB.seed_degLE H _ i e he) j _ d (fun e he => Lib.Ward.toFine_zero_of f e (hf e he))
  have hPF : (PF (qFi K.b Lf) (projLink Lc) (f.toFine K.b)).DegLE d :=
    PF_deg _ _ fun e he => Lib.Ward.toFine_zero_of f e (hf e he)
  have h0 : ∀ e, inTreeT K.b e → gammaT K.params Lc Lf Kq e e = 0 := fun e he => Lib.Torus.gammaT_tree K Kq he e
  have hJ0 : ∀ e f, inTreeT K.b e → jmapT K.params Lc Lf Kq e f = 0 := fun e f he => Lib.Torus.jmapT_tree K Kq he f
  have hYe : ∀ i, 1 ≤ i → ∀ A : Field (Torus Lf) (Lie N), (∀ e, inTreeT K.b e → A e = 0) →
      torusYj K (Fd.W m') H i A B =
        PolyBridge.polyFn (YT K H n (actionForms (Fd.W m')) Lc Lf i) (i + 2) A B := fun i hi A hA =>
    polyFn_YT (Lib.Taylor.SB.derivNorm N) K (Fd.W m') H hL hi A B hA
  have hfe : ∀ A : Field (Torus Lf) (Lie N), (∀ e, inTreeT K.b e → A e = 0) → f.eval (periodic Lf A) =
      PolyBridge.polyFn (PF (qFi K.b Lf) (projLink Lc) (f.toFine K.b)) d A B := fun A hA =>
    (polyFn_input hb f hf hs A B hA).symm
  refine ⟨hcov, per_summable K Kq hc hC hΓ Lf, ?_, ?_, fun d' => ?_, ?_⟩
  · exact FZ.conv_ind hd _ _ (fun _ _ _ => le_rfl) hYB j (hY H m') _ _ d (fun _ _ => le_rfl) hFd hF
  · exact formalIntegrable_congr K.b hcov h0 hJ0 hYe hfe (Lib.Poly.integ N Lc Lf _ _ _ _ d j B)
  · exact eval_summable (projLink Lc) (hpush d').1 B
  · rw [formalAvgT_congr K.b hcov h0 hJ0 hYe hfe j, Lib.Poly.bridge N Lc Lf _ _ _ _ d hcov hsym
      (fun i => YT_deg K H n _ Lc Lf i) hPF j B, ← polyEvalT_push _ hdeg (fun e => (hpush e).1) B]
    congr 1
    exact funext fun e => (hpush e).2.symm

end YMFlow.M2.Proofs.FormalTorus.TB
