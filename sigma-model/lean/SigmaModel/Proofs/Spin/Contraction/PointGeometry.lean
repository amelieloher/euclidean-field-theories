module

public import SigmaModel.Proofs.Spin.Contraction.PointLaw
public import SigmaModel.Proofs.Spin.Contraction.StepMean
public import SigmaModel.Proofs.Spin.Contraction.AdjacentMean
public import SigmaModel.Proofs.Spin.Contraction.VelocityGoodEvent

/-!
# Geometry of the realized point and its velocity
L3439–L3445 and L3456–L3459. The two quadratic row bounds give the
mean differences and the velocity after a common rotation.
-/

@[expose] public section

namespace SigmaModel.SpinContraction

open Bg

noncomputable section

/-- Realized point on the ordinary-grid output window. -/
def stepPoint {L n : ℕ} [NeZero L] (b b' J : ℝ)
    (D : SpinAuxiliary L (spinRadius 1 b) n) (φ : ℝ → ℝ) (o : Lattice)
    (x : spinWindow o (spinRadius 1 b))
    (Y : spinWindow ((ordinaryGrid φ L).index o) (spinRadius 1 b'))
    (hS : ∀ y : (spinAux L (spinRadius 1 b)).Grp 1,
      (ordinaryGrid φ L).index o + ((spinAux L (spinRadius 1 b)).per 1).lift y ∈
        spinWindow ((ordinaryGrid φ L).index o) (spinRadius 1 b'))
    (V : Config (spinWindow ((ordinaryGrid φ L).index o) (spinRadius 1 b')) n) :
    PredictionPoint L (spinRadius 1 b) n (spinWindow o (spinRadius 1 b))
      (spinWindow ((ordinaryGrid φ L).index o) (spinRadius 1 b')) :=
  ⟨D, ordinaryGrid φ L, o, x, Y, J, b', hS, V⟩

/-- All output points are safely in the fixed-pole chart when the strength is large. -/
theorem point_output_geometry {L n : ℕ} [NeZero L] {b b' J : ℝ}
    (D : SpinAuxiliary L (spinRadius 1 b) n) (φ : ℝ → ℝ) (o : Lattice)
    (x : spinWindow o (spinRadius 1 b))
    (Y : spinWindow ((ordinaryGrid φ L).index o) (spinRadius 1 b'))
    (hY : Y.1 = (ordinaryGrid φ L).index o)
    (hS : ∀ y : (spinAux L (spinRadius 1 b)).Grp 1,
      (ordinaryGrid φ L).index o + ((spinAux L (spinRadius 1 b)).per 1).lift y ∈
        spinWindow ((ordinaryGrid φ L).index o) (spinRadius 1 b'))
    (V : Config (spinWindow ((ordinaryGrid φ L).index o) (spinRadius 1 b')) n)
    (hV : spinGood b' 3 V) (hb' : 1 < b') (hJ : 1 ≤ J)
    (hlog : 1 ≤ Real.log b') (hlog' : Real.log b' ≤ 4 * D.σ)
    (hσ : 1 ≤ D.σ) (hg : 0 < spinNoise D.b)
    (hRatio : spinNoise b' / spinNoise D.b ≤ 2)
    (hsmall : spinNoise D.b * ((48 * 4 ^ 12) * D.σ ^ 12) ≤ 1)
    (hlarge : (48 * 4 ^ 12 : ℝ) * D.σ ^ 12 < D.σ ^ 20) :
    let P := stepPoint b b' J D φ o x Y hS V
    1 ≤ P.outputSize ∧ P.outputSize ≤ 97 * D.σ ^ 2 ∧
    (∀ y, 0 < inner ℝ (P.pole : Amb n) (P.output y : Amb n)) ∧
    (∀ y, ‖D.coords P.output y‖ ≤ (48 * 4 ^ 12) * D.σ ^ 12) ∧
    (∀ y, ‖D.coords P.output y‖ < D.σ ^ 20) ∧
    ‖P.coords‖ < (1 + 48 * 4 ^ 12) * D.σ ^ 12 := by
  intro P
  obtain ⟨ha, ha'⟩ := output_size_poly hlog' hb' hσ hJ Y hY V hV
  have hzero : SpinVelocity Y b' V (fun _ => 0) := fun y => by
    constructor
    · simp
    · simp only [norm_zero]
      unfold spinNoise
      positivity
  obtain ⟨hw, _⟩ := lifted_output_polynomial D hb' hlog hlog' hσ hg hRatio
    ((ordinaryGrid φ L).index o) Y hY hS V hV _ hzero
  have he := P.pole_eq hY
  refine ⟨ha, ha', ?_, hw, fun y => (hw y).trans_lt hlarge, ?_⟩
  · intro y
    have h := SpinLinearBounds.chord_from_centre Y hY V hV (P.outLabel y)
    have hdist := (SpinLinearBounds.window_distance (P.outLabel y)).trans
      (show (2 : ℝ) * spinRadius 1 b' ≤ 4 * Real.log b' ^ 10 by
        have hh := SpinLinearBounds.radius_le_of_log_ge_one hlog
        linarith)
    have hnoise : spinNoise b' ≤ 2 * spinNoise D.b := (div_le_iff₀ hg).mp hRatio
    have hch : ‖(P.output y : Amb n) - P.pole‖ ≤ 1 := by
      rw [he]
      change ‖(V (P.outLabel y) : Amb n) - V Y‖ ≤ 1
      refine h.trans ?_
      calc
        _ ≤ 6 * (2 * spinNoise D.b) * (4 * D.σ) ^ 2 * (4 * (4 * D.σ) ^ 10) := by
          gcongr
          · exact ObsTorus.euclNorm_nonneg _
          · exact hdist.trans (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (zero_le_one.trans hlog) hlog' 10) (by norm_num))
        _ = spinNoise D.b * ((48 * 4 ^ 12) * D.σ ^ 12) := by ring
        _ ≤ 1 := hsmall
    have H := norm_sub_sq_real (P.output y : Amb n) (P.pole : Amb n)
    rw [show ‖(P.output y : Amb n)‖ = 1 by simp,
      show ‖(P.pole : Amb n)‖ = 1 by simp,
      real_inner_comm (P.pole : Amb n) (P.output y : Amb n)] at H
    nlinarith only [H, hch, norm_nonneg ((P.output y : Amb n) - P.pole)]
  · have h : ‖P.coords‖ ≤ (48 * 4 ^ 12) * D.σ ^ 12 := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
      exact (PiLp.norm_apply_le (D.coords P.output j.1) j.2).trans (hw j.1)
    exact h.trans_lt (by
      have h := pow_pos (zero_lt_one.trans_le hσ) 12
      linarith only [h])

end

end SigmaModel.SpinContraction
