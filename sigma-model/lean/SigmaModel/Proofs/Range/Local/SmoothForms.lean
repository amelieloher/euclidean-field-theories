module

public import SigmaModel.Proofs.Bg.Forms.Core.Proof
import all SigmaModel.Proofs.Bg.Forms.Core.Proof
public import SigmaModel.Proofs.Bg.Forms.Smoothing.Proof
public import SigmaModel.Proofs.Bg.Forms.Classes.SmoothFormClass
public import SigmaModel.Proofs.Bg.Forms.Codifferential.Adjoint
public import SigmaModel.Proofs.Bg.Forms.Graph.ExtGraphClosed

/-!
# Smooth approximation of an exact local form in finite volume (P2:L6497, L6526–L6528, L6536)

Let `y = d_I φ` be exact in the spins of `I`, with exterior part `d_N y = T` and divergence `h`. The
rotation averages `M_k` of `Bg.FormSmoothing` commute with `d_I` and `d_N`. So `M_k y = d_I (M_k φ)` is
smooth with labels in `I`, and its full derivative is `M_k T`. No regularity of the conditional wave
is used.
-/

public section

open MeasureTheory Filter
open scoped Topology ContDiff

namespace SigmaModel.RangeLocal

open Bg FormCalc

variable {ι : Type} [Fintype ι] {n : ℕ}

theorem ext_zero_apply (w : ι → ℝ) (a : Smooth ℂ ι n 0) (q : Config ι n) (J : Idx ι n 1) :
    a.ext w q J = (w (J 0).1 : ℂ) * a.ext (fun _ => 1) q J := by
  simp [Smooth.ext]

theorem ext_split {p : ℕ} (w w' : ι → ℝ) (h : ∀ x, w x + w' x = 1) (a : Smooth ℂ ι n p) :
    a.ext (fun _ => 1) = fun q J => a.ext w q J + a.ext w' q J := by
  funext q J
  simp only [Smooth.ext]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hc : (w (J k).1 : ℂ) + (w' (J k).1 : ℂ) = 1 := by exact_mod_cast h (J k).1
  rw [← add_mul, ← mul_add]
  congr 2
  exact Complex.ofReal_one.trans hc.symm

theorem exists_smooth_local_forms (hn : 2 ≤ n) {U : (ι → Amb n) → ℝ} (hU : ContDiff ℝ ∞ U)
    {w w' : ι → ℝ} (hw : ∀ x, w x + w' x = 1)
    {φ h : FormSp ℂ (expLaw U) 0} {y : FormSp ℂ (expLaw U) 1} {T : FormSp ℂ (expLaw U) 2}
    (hφ : WithLp.toLp 2 (φ, y) ∈ extGraph ℂ (expLaw U) w 0)
    (hT : WithLp.toLp 2 (y, T) ∈ extGraph ℂ (expLaw U) w' 1)
    (hh : GraphAdjoint (extGraph ℂ (expLaw U) (fun _ => 1) 0) y h) :
    ∃ a : ℕ → Smooth ℂ ι n 1, (∀ k q x i, w x = 0 → (a k).val q (fun _ => (x, i)) = 0) ∧
      Tendsto (fun k => cls (expLaw U) (a k).val) atTop (𝓝 y) ∧
      Tendsto (fun k => cls (expLaw U) ((a k).ext fun _ => 1)) atTop (𝓝 T) ∧
      Tendsto (fun k => cls (expLaw U) ((a k).codiff U fun _ => 1)) atTop (𝓝 h) := by
  let ν := expLaw (n := n) U
  have : IsFiniteMeasure ν := Codifferential.finite_expLaw hU.continuous
  obtain ⟨M, hSmooth, hStrong, hGraphs⟩ := FormSmoothing.proof ℂ ι n hn U hU
  obtain ⟨f, hfAdj, hfLim⟩ := (hGraphs 0 (fun _ => 1) h y).2 hh
  choose b hb using fun k => hSmooth 0 k φ
  let a (k : ℕ) : Smooth ℂ ι n 1 := (b k).d w
  have hval (k : ℕ) : (a k).val = (b k).ext w := Smooth.val_d w (b k)
  have hy (k : ℕ) : M 1 k y = cls ν (a k).val := by
    have h1 := (hGraphs 0 w φ y).1 hφ k
    rw [hb k] at h1
    have h2 := ((SmoothFormClass.proof ℂ ι n 0 (b k) w).2.2 ν).2.2
    rw [hval k]
    exact graph_output_eq (ExtGraphClosed.proof ℂ ι n 0 U hU w).1 h1 h2
  have hTk (k : ℕ) : M 2 k T = cls ν ((a k).ext fun _ => 1) := by
    have h1 := (hGraphs 1 w' y T).1 hT k
    rw [hy k] at h1
    have h2 := ((SmoothFormClass.proof ℂ ι n 1 (a k) w').2.2 ν).2.2
    have h3 : (a k).ext (fun _ => 1) = (a k).ext w' := by
      rw [ext_split w w' hw]
      funext q J
      have h0 : (a k).ext w = 0 := Smooth.ext_d w (b k)
      rw [h0]
      simp
    rw [h3]
    exact graph_output_eq (ExtGraphClosed.proof ℂ ι n 1 U hU w').1 h1 h2
  have hfk (k : ℕ) : f k = cls ν ((a k).codiff U fun _ => 1) := by
    have h1 := hfAdj k
    rw [hy k] at h1
    exact adjoint_output_eq (ExtGraphClosed.proof ℂ ι n 0 U hU fun _ => 1).2.1 h1
      (SmoothFormCodiff.proof ℂ ι n 0 U hU (fun _ => 1) (a k)).2
  refine ⟨a, fun k q x i hx => ?_, ?_, ?_, ?_⟩
  · rw [hval, ext_zero_apply]
    simp [hx]
  · exact (hStrong 1 y).congr hy
  · exact (hStrong 2 T).congr hTk
  · exact hfLim.congr hfk

end SigmaModel.RangeLocal
