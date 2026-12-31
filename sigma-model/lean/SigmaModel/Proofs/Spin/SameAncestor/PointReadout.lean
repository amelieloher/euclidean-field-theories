module

public import SigmaModel.Proofs.Spin.SameAncestor.PushedRows
public import SigmaModel.Proofs.Spin.SameAncestor.RankOne
public import SigmaModel.Proofs.Spin.SameAncestor.Transfer
public import SigmaModel.Proofs.Spin.Contraction.PointLaw

/-! L3675–L3686: identify the actual auxiliary prediction moments with
the signed, mass-restored readout on its Gaussian chart. -/

public section

namespace SigmaModel.SpinSameAncestor

open Bg MeasureTheory SpinContraction
open scoped RealInnerProductSpace

/-- The chart readout of a finite row commutes with its pushforward. -/
theorem point_readout_push {L r n l : ℕ} [NeZero L] {S S' : Finset Lattice}
    (P : PredictionPoint L r n S S') (p : S → ℝ) (z : Src L r n) :
    spinLinear (n := n) l p (ambientConfig (P.q z)) =
      spinLinear l (pushRow P.inLabel p)
        (ambientConfig (spinChartReadAmbient P.pole (spinNoise P.D.b) P.D.σ z)) := by
  unfold spinLinear
  rw [pushRow_read]
  rfl

/-- The scalar or vector auxiliary expectation on a pulled output is its
integral in the same reduced potential law. -/
theorem point_predict_value {L r n : ℕ} [NeZero L] {S S' : Finset Lattice}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : PredictionPoint L r n S S')
    (hσ : 0 < P.D.σ) (hg₀ : spinNoise P.D.b ≠ 0)
    (hclip : |spinNoise P.D.b| * (2*P.D.σ^20) ≤ 1/2)
    (hV : ∀ y, 0 ≤ inner ℝ (P.pole : Amb n) (P.output y : Amb n))
    (hw : ∀ y, ‖P.D.coords P.output y‖ ≤ P.D.σ^20)
    (F : (S → Amb n) → E) :
    P.D.predict P.grid (fun q => F (fun y => q (P.inLabel y))) P.output =
      ∫ z, F (ambientConfig (P.q z)) ∂P.law := by
  have hv := outputAt_of_coords P.D P.output hσ hg₀ (hclip.trans_lt (by norm_num)) hV hw
  rw [predict_with_reduced_potential P.D P.grid _ P.output P.pole P.coords hv]
  rfl

/-- A linear isometric change of the range preserves contracted covariance. -/
theorem covariance_isometry {X E F : Type} [MeasurableSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (μ : Measure X) (L : E →ₗᵢ[ℝ] F) (f g : X → E)
    (hf : Integrable f μ) (hg : Integrable g μ) :
    spinContractedCovariance μ (fun z => L (f z)) (fun z => L (g z)) =
      spinContractedCovariance μ f g := by
  unfold spinContractedCovariance
  have h (f : X → E) (hf : Integrable f μ) :
      (∫ z, L (f z) ∂μ) = L (∫ z, f z ∂μ) :=
    L.toContinuousLinearMap.integral_comp_comm hf
  rw [h f hf,h g hg]
  simp_rw [← map_sub, L.inner_map_map]

/-- The signed, pole-subtracted chart readout has exactly the conditional
variance of the original signed companion. -/
theorem point_signed_variance_eq {L r n l : ℕ} [NeZero L] {S S' : Finset Lattice}
    (P : PredictionPoint L r n S S') (hn : 2 ≤ n) (hσ : 0 < P.D.σ)
    (hclip : |spinNoise P.D.b| * (2*P.D.σ^20) ≤ 1/2) [IsProbabilityMeasure P.law]
    {U : Type} (s : Finset U) (a : U → ℝ) (p : U → S → ℝ) :
    let F := fun z => ∑ x ∈ s, a x • spinLinear l (p x) (ambientConfig (P.q z))
    let G := fun z => ∑ x ∈ s, a x •
      (spinLinear l (pushRow P.inLabel (p x))
        (ambientConfig (spinChartReadAmbient P.pole (spinNoise P.D.b) P.D.σ z)) -
          harmonic l (P.pole : Amb n))
    spinContractedCovariance P.law F F = spinContractedCovariance P.law G G := by
  intro F G
  have hF : Integrable F P.law := by
    apply integrable_finsetSum
    intro x hx
    obtain ⟨hc,C,hC⟩ := chart_source_bounded P.pole hσ hclip
      (spinLinear l (pushRow P.inLabel (p x))) (spinLinear_smooth hn _)
    have hi : Integrable (fun z => spinLinear l (pushRow P.inLabel (p x))
        (ambientConfig (spinChartReadAmbient P.pole (spinNoise P.D.b) P.D.σ z))) P.law :=
      (integrable_const C).mono' hc.continuous.aestronglyMeasurable
        (ae_of_all _ fun z => (le_add_of_nonneg_right (norm_nonneg _)).trans (hC z))
    have he (z : Src L r n) := point_readout_push (l := l) P (p x) z
    simp_rw [he]
    exact hi.smul (a x)
  let v := (∑ x ∈ s, a x) • harmonic l (P.pole : Amb n)
  have he : G = fun z => F z-v := by
    funext z
    simp only [F,G,v,smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul]
    congr 1
    apply Finset.sum_congr rfl
    intro x _
    rw [point_readout_push P (p x) z]
  rw [he]
  exact (covariance_sub_const P.law hF hF v v).symm

end SigmaModel.SpinSameAncestor
