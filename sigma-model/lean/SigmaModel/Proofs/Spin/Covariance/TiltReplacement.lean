module

public import SigmaModel.Proofs.Spin.Covariance.CenteredMoments
public import SigmaModel.Proofs.Spin.SameAncestor.ConditionalL2
public import SigmaModel.Proofs.Spin.SameAncestor.TiltMoments
public import SigmaModel.Proofs.Spin.Tilt.Covariance

/-! L3683–L3687. Stability of the tilted expansion under replacement of
the bounded chart cutoffs by the full Gaussian polynomial coefficients. -/

public section

namespace SigmaModel.SpinCovarianceProof

open MeasureTheory SpinSameAncestor
open scoped ENNReal RealInnerProductSpace

/-- Covariance bounded by the product of the uncentered second moments. -/
theorem covariance_lp_bound {X E : Type} [MeasurableSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (μ : Measure X) [IsProbabilityMeasure μ] {f h : X → E}
    (hf : MemLp f 2 μ) (hh : MemLp h 2 μ) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hfa : eLpNorm f 2 μ ≤ ENNReal.ofReal a)
    (hhb : eLpNorm h 2 μ ≤ ENNReal.ofReal b) :
    |spinContractedCovariance μ f h| ≤ 4*a*b := by
  obtain ⟨hf₀,hfb⟩ := center_bound μ (by norm_num) hf
  obtain ⟨hh₀,hhb'⟩ := center_bound μ (by norm_num) hh
  have H := (integral_inner_bound hf₀ hh₀).2
  have hf' : (eLpNorm (fun z => f z - ∫ y, f y ∂μ) 2 μ).toReal ≤ 2*a := by
    have h := hfb.trans (mul_le_mul_right hfa 2)
    have he : (2:ℝ≥0∞) * ENNReal.ofReal a = ENNReal.ofReal (2*a) := by
      rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2), ENNReal.ofReal_ofNat]
    rw [he] at h
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  have hh' : (eLpNorm (fun z => h z - ∫ y, h y ∂μ) 2 μ).toReal ≤ 2*b := by
    have h := hhb'.trans (mul_le_mul_right hhb 2)
    have he : (2:ℝ≥0∞) * ENNReal.ofReal b = ENNReal.ofReal (2*b) := by
      rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2), ENNReal.ofReal_ofNat]
    rw [he] at h
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  exact H.trans ((mul_le_mul hf' hh' ENNReal.toReal_nonneg (by positivity)).trans_eq (by ring))

/-- A covariance replacement with one small error in each argument. -/
theorem covariance_lp_replacement {X E : Type} [MeasurableSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (μ : Measure X) [IsProbabilityMeasure μ] {f h F H : X → E}
    (hf : MemLp f 2 μ) (hh : MemLp h 2 μ) (hF : MemLp F 2 μ) (hH : MemLp H 2 μ)
    (K ε : ℝ) (hK : 0 ≤ K) (hε : 0 ≤ ε)
    (hhb : eLpNorm h 2 μ ≤ ENNReal.ofReal K)
    (hFb : eLpNorm F 2 μ ≤ ENNReal.ofReal K)
    (hfa : eLpNorm (f-F) 2 μ ≤ ENNReal.ofReal ε)
    (hha : eLpNorm (h-H) 2 μ ≤ ENNReal.ofReal ε) :
    |spinContractedCovariance μ f h - spinContractedCovariance μ F H| ≤ 8*K*ε := by
  rw [contracted_covariance_sub μ f h F H hf hh hF hH]
  have h₁ := covariance_lp_bound μ (hf.sub hF) hh hε hK hfa hhb
  have h₂ := covariance_lp_bound μ hF (hh.sub hH) hK hε hFb hha
  exact (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

/-- Uniform L⁴ and L² errors in the three arguments control the change of
a connected triple moment. -/
theorem triple_lp_replacement {X E : Type} [MeasurableSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (μ : Measure X) [IsProbabilityMeasure μ] {f h F H : X → E} {u U : X → ℝ}
    (hf : MemLp f 4 μ) (hh : MemLp h 4 μ) (hF : MemLp F 4 μ) (hH : MemLp H 4 μ)
    (hu : MemLp u 2 μ) (hU : MemLp U 2 μ)
    (K ε : ℝ) (hK : 0 ≤ K) (hε : 0 ≤ ε)
    (hhb : eLpNorm h 4 μ ≤ ENNReal.ofReal K)
    (hFb : eLpNorm F 4 μ ≤ ENNReal.ofReal K)
    (hHb : eLpNorm H 4 μ ≤ ENNReal.ofReal K)
    (hub : eLpNorm u 2 μ ≤ ENNReal.ofReal K)
    (hfa : eLpNorm (f-F) 4 μ ≤ ENNReal.ofReal ε)
    (hha : eLpNorm (h-H) 4 μ ≤ ENNReal.ofReal ε)
    (hua : eLpNorm (u-U) 2 μ ≤ ENNReal.ofReal ε) :
    |spinContractedTriple μ f h u - spinContractedTriple μ F H U| ≤ 24*K^2*ε := by
  rw [triple_difference μ hf hh hF hH hu hU]
  have ht {r s t : ℝ≥0∞} {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
      (hr : r ≤ ENNReal.ofReal a) (hs : s ≤ ENNReal.ofReal b)
      (hu : t ≤ ENNReal.ofReal c) :
      8*r.toReal*s.toReal*t.toReal ≤ 8*a*b*c := by
    have h₁ := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hr).trans_eq (ENNReal.toReal_ofReal ha)
    have h₂ := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hs).trans_eq (ENNReal.toReal_ofReal hb)
    have h₃ := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hu).trans_eq (ENNReal.toReal_ofReal hc)
    gcongr
  have h₁ := (triple_bound μ (hf.sub hF) hh hu).trans (ht hε hK hK hfa hhb hub)
  have h₂ := (triple_bound μ hF (hh.sub hH) hu).trans (ht hK hε hK hFb hha hub)
  have h₃ := (triple_bound μ hF hH (hu.sub hU)).trans (ht hK hK hε hFb hHb hua)
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h₁ h₂)) h₃
    |>.trans_eq (by ring))

end SigmaModel.SpinCovarianceProof
