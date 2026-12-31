module

public import YMFlow.M1.Statements.Volume
public import YMFlow.M1.Statements.Facts
public import YMFlow.M1.Proofs.LinkRP.Pos
public import YMFlow.M1.Proofs.LinkRP.Fixed
import YMFlow.Lib.Misc.Misc11

/-!
# Proof of Statement 9.2 (LinkRP, note:1998-2022)

Gauge fixing (`Fixed`), the action of the gauge fixed field and the series (`Pos`, `Series`), the independence of
the two halves (`Block`); here the integral for Wilson's law is reduced to the Haar product.
-/

public section

namespace YMFlow.M1.LinkRP

open YMFlow MeasureTheory

theorem nonneg_haar {N : ℕ} {L : ℕ+} {h : ℕ} (hInv : _root_.YMFlow.Facts.Haar.InvStmt N)
    (hL : (L : ℕ) = 2 * h) (hh : 2 ≤ h) {β : ℝ} (hβ : 0 ≤ β) {F : Field (Torus L) (SU N) → ℝ}
    (hFm : Measurable F) (hFb : ∃ C : ℝ, ∀ U, |F U| ≤ C)
    (hdep : DependsOn F (YMFlow.LinkRP.PlusLinks L h)) (hgauge : GaugeInv F) :
    0 ≤ ∫ U, Real.exp (-(β * wilsonAction U)) * (F U * F ((YMFlow.LinkRP.reflT L).pull U))
      ∂(haarField L) := by
  haveI := isProbabilityMeasure_haarField N L
  have hIm : Measurable fun U : Field (Torus L) (SU N) =>
      Real.exp (-(β * wilsonAction U)) * (F U * F ((YMFlow.LinkRP.reflT L).pull U)) :=
    (Real.continuous_exp.comp (continuous_neg.comp
      (continuous_const.mul (continuous_wilsonAction N L)))).measurable.mul
      (hFm.mul (hFm.comp measurable_pull))
  have hIg : ∀ (g : Gauge (Torus L) N) (U : Field (Torus L) (SU N)),
      Real.exp (-(β * wilsonAction (gaugeAct g U))) *
        (F (gaugeAct g U) * F ((YMFlow.LinkRP.reflT L).pull (gaugeAct g U))) =
      Real.exp (-(β * wilsonAction U)) * (F U * F ((YMFlow.LinkRP.reflT L).pull U)) := by
    intro g U
    rw [wilsonAction_gauge, hgauge g U, pull_gauge, hgauge]
  rw [integral_gaugefix hInv hL hh hIm hIg]
  simp_rw [integrand_theta hL (by omega) β hdep]
  rw [integral_const_mul]
  refine mul_nonneg (Real.exp_pos _).le ?_
  exact pos_exp (haarField L) (fun U => (YMFlow.LinkRP.reflT L).pull U) (Fam N L h)
    measurable_pull (fun f hf => hf.1) (fun f hf g hg => Fam.mul hf hg)
    (fun f hf => block_nonneg hInv hL hf.1.1 hf.2) (PQ L h ×ˢ (Finset.univ : Finset (Lib.Misc.Idx N)))
    (yf h) (fun i hi => yf_mem hL (by omega) (Finset.mem_product.mp hi).1)
    (aF_mem hFm hFb hdep) (div_nonneg hβ (Nat.cast_nonneg N))

theorem proof : ∀ (N : ℕ), (_root_.YMFlow.Facts.Haar.InvStmt N ∧ _root_.YMFlow.Facts.Haar.PosStmt N ∧
    _root_.YMFlow.Facts.Haar.ChartStmt N) → _root_.YMFlow.LinkRP.Stmt N := by
  intro N ⟨hInv, _, _⟩ L h hL hh β hβ F hFm hFb hdep hgauge
  have hpos := nonneg_haar hInv hL hh hβ hFm hFb hdep hgauge
  unfold wilsonLaw
  rw [integral_tilted]
  simp_rw [smul_eq_mul, div_mul_eq_mul_div]
  rw [integral_div]
  exact div_nonneg hpos (integral_nonneg fun _ => (Real.exp_pos _).le)

end YMFlow.M1.LinkRP
