module

public import SigmaModel.Proofs.Pin.Source.RotationBudget

/-! PinSourceAffine, L4407–L4434 and L4495–L4502. Convert the bounded affine
rotation model to the parent chart, retaining its diameter weights. -/

public section

open scoped Matrix

namespace SigmaModel

open PinSourceChart LiftSource

theorem PinSourceAffine.proof : PinSourceAffine.Stmt := by
  intro n L _ hn hL φ A F σpoly Bpoly d c C hσ hBpoly hc hcC
  obtain ⟨K, rate, hK, hrate, hrot⟩ :=
    rotation_affine_with_budget n L hn hL φ A F σpoly Bpoly d c C hσ hBpoly hc hcC
  obtain ⟨B, hB, hjet⟩ := actionCoeff_jets n
  obtain ⟨bG, hbG, hG⟩ := chart_scale n
  let q := (Fintype.card (Bg.RotPlane n) : ℝ)
  let K₀ := 1 + 2*q*B*K
  have hK₀ : 0 < K₀ := by dsimp [K₀, q]; positivity
  refine ⟨K₀, rate, hK₀, hrate, ?_⟩
  intro J Cjet
  obtain ⟨C', b₀, r, hC', hb₀, hmodel⟩ := hrot J Cjet
  let K' := 1 + q*B*((K + C')*(1 + (n + 1 : ℝ)^2) + 2*C'*(n + 1 : ℝ))
  have hK' : 0 < K' := by dsimp [K', q]; positivity
  refine ⟨K', max b₀ bG, r + 110, hK', hb₀.trans_le (le_max_left _ _), ?_⟩
  intro D hb hJ hupper hl hspec e S
  obtain ⟨W, hU, hM, hV, hW⟩ :=
    hmodel D ((le_max_left _ _).trans hb) hJ hupper hl hspec e S
  obtain ⟨hs, hg, hgR, hclip⟩ := hG D.strength ((le_max_right _ _).trans hb)
  let Q := transform D e W
  have hdec := transform_decay D e W S hB hK.le
    (fun τ i => hjet e 0 0 (by simp) (by simp) τ i) hU hM
  have hKle : 2*q*B*K ≤ K₀ := by dsimp [K₀]; linarith
  refine ⟨Q.leading, Q.offset, Q.input, Q.output, ?_, ?_, ?_, ?_⟩
  · intro a
    exact (hdec.1 a).trans (mul_le_mul_of_nonneg_right hKle (Real.exp_nonneg _))
  · intro a b
    exact (hdec.2 a b).trans (mul_le_mul_of_nonneg_right hKle (Real.exp_nonneg _))
  · intro a ha
    cases S with
    | inl α =>
      rw [show Q.leading = 0 from transform_vertical D e W α (hV α rfl)]
      rfl
    | inr αβ => exact False.elim ha
  · intro p hp
    obtain ⟨hA, hF⟩ := hW p hp
    have herr := transform_commonBox_error D e W S hB hK.le hC'.le hC'.le hrate.le r
      hs hg hgR hclip (hjet e) hU p hp hA hF
    have hK'le : q*B*((K+C')*(1+(n+1 : ℝ)^2)+2*C'*(n+1 : ℝ)) ≤ K' := by
      dsimp [K']
      linarith
    have hbnd := herr.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hK'le hg.le) (by positivity : 0 ≤ Real.log D.strength ^ (r+110)))
    simpa only [Q, AffineData.firstOrder, add_assoc] using hbnd

end SigmaModel
