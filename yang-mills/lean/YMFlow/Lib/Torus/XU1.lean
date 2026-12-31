module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.Matrix.Order
public import YMFlow.M1.Defs.Fourier
public import YMFlow.M1.Defs.Forms
import YMFlow.Lib.Misc.Misc08
import YMFlow.Lib.Misc.Misc09
import YMFlow.Lib.Torus.Torus06
import YMFlow.Lib.Torus.Torus13

/-!
# YMFlow.Lib.Torus.XU1

Library subject `Torus`: lemmas with the same type in an M1 proof and an M2 proof, or in two M2 proofs, copied here
unchanged except for their namespace (the M2 text, which already uses the library). Sources:

- `integrable_ewave_mul`: `YMFlow.M1.Proofs.Lift` (`Grad.lean`, this name) and `YMFlow.M2.Proofs.ScalingAll` (`Four/Ext.lean`:
  `integrableOn_wave_mul`, this proof)
- `K0_nonneg`, `D_nonneg`, `smul_mono`: `YMFlow.M1.Proofs.Km` (`Km.lean`) and `YMFlow.M2.Proofs.KmAll` (`Pre.lean`, this text)
- `finsum_row_le`: `YMFlow.M2.Proofs.KmAll` (`Kern.lean`, this text) and `YMFlow.M2.Proofs.LiftAll` (`Conv.lean`)
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Torus

open YMFlow Matrix MeasureTheory Filter
open scoped ENNReal NNReal ComplexOrder MatrixOrder

theorem integrable_ewave_mul {g : (Dir → ℝ) → ℂ} (hg : IntegrableOn g kbox) (x : Pt ℤ) :
    IntegrableOn (fun k => ewave k x * g k) kbox :=
  hg.bdd_mul (continuous_ewave x).aestronglyMeasurable
    (Filter.Eventually.of_forall fun k => (norm_ewave k x).le)

theorem K0_nonneg (k : Dir → ℝ) : 0 ≤ symbolK0 k := by
  by_cases hv : hvec k = 0
  · have : symbolK0 k = 0 := by simp [symbolK0, hsq, hv]
    rw [this]
  · rw [Matrix.nonneg_iff_posSemidef]
    exact Lib.Torus.psd_of_qf (Lib.Torus.symbolK0_herm hv) fun x => by
      rw [Lib.Torus.qf_K0 hv]; exact mul_nonneg (Lib.Misc.hsq_pos_of_ne hv).le (Lib.Torus.nsq_nonneg _)

theorem D_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ ((x : ℂ)⁻¹) • (1 : Matrix Dir Dir ℂ) := by
  rw [Matrix.nonneg_iff_posSemidef]
  refine Matrix.PosSemidef.smul Matrix.PosSemidef.one ?_
  rw [← Complex.ofReal_inv]
  exact Complex.zero_le_real.2 (inv_nonneg.2 hx)

theorem smul_mono {X : Matrix Dir Dir ℂ} (hX : 0 ≤ X) {r s : ℝ} (h : r ≤ s) :
    (r : ℂ) • X ≤ (s : ℂ) • X := by
  rw [Matrix.le_iff]
  have e : (s : ℂ) • X - (r : ℂ) • X = ((s - r : ℝ) : ℂ) • X := by push_cast; rw [sub_smul]
  rw [e]
  exact (Matrix.nonneg_iff_posSemidef.1 hX).smul (Complex.zero_le_real.2 (by linarith))

/-- A finite part of a weighted row sum is at most the norm. -/
theorem finsum_row_le (Y : Kern) (ν : ℝ) (e : Link ℤ) (s : Finset (Link ℤ)) :
    ENNReal.ofReal (∑ e' ∈ s, Real.exp (ν * ldist e e') * |Y e e'|) ≤ Y.wnorm ν := by
  rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
  simp only [ENNReal.ofReal_mul (Real.exp_pos _).le, ← Lib.Misc.enorm_eq]
  refine (ENNReal.sum_le_tsum s).trans ?_
  unfold Kern.wnorm
  exact (le_max_left _ _).trans (le_iSup (fun e => max
    (∑' e' : Link ℤ, ENNReal.ofReal (Real.exp (ν * ldist e e')) * (‖Y e e'‖₊ : ℝ≥0∞))
    (∑' e' : Link ℤ, ENNReal.ofReal (Real.exp (ν * ldist e' e)) * (‖Y e' e‖₊ : ℝ≥0∞))) e)

end YMFlow.Lib.Torus
