module

public import SigmaModel.Proofs.Step.WindowRetained.WeightedCoefficients

/-! The retained Wick expression as a finite sum of weighted integrated
covariances, LowWindowRetainedBound, L2040–L2048. -/

public section

namespace SigmaModel.WindowRetained

open Classical Finset MeasureTheory CommonRead

variable {n : ℕ} (X₀ : StepData) (Y : Lattice) (B W : Finset Lattice)

local notation "X" => X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩
local notation "μ" => StepOn.noise X n B ∅
local notation "I" => X₀.shortIn n
local notation "J" => StepOn.windowLegs X W

@[expose] noncomputable def formalPair (o : Lattice) (p : ℕ × ℕ) (V : Config Lattice n) :=
  integralCovariance μ (weightedCoefficient X₀ Y B W Y p.1 V)
    (weightedCoefficient X₀ Y B W o p.2 V)

@[expose] noncomputable def formalCovSum (o : Lattice) (V : Config Lattice n) :=
  ∑ p ∈ ((range 6) ×ˢ range 6).filter (fun p => p.1+p.2 < 6),
    formalPair X₀ Y B W o p V

theorem formal_origin_cumulants (hP : FormalWindowPolynomial.Stmt)
    (hsub : (X).free W ∅ ⊆ (X).free B ∅)
    (hcomplete : ∀ x ∈ (X).free W ∅, planeBall x (3*(X).range+3) ⊆ (X).free B ∅)
    (hPSD : ((X).matC B ∅).PosSemidef) (hW : RegionalWickData n X₀)
    (V : Config Lattice n) :
    -shortWindowValue X Y W V =
      (∫ z, windowFormalValue Y B z Y J 6 V ∂μ) +
      (2:ℝ)⁻¹ * ∑ o ∈ W, formalCovSum X₀ Y B W o V := by
  obtain ⟨hi,hip,hw⟩ := gaussian_window_coefficients X₀ hP W B Y V hsub hcomplete
    hPSD (hW B).1 (hW B).2
  let f (o : Lattice) (j : ℕ) z :=
    (((I).term j o).inWindow J).eval (X₀.legs Y V ((X).noiseField B z))
  let a (j : ℕ) := ((I).windowMoment J W Y j).eval (X₀.legs Y V 0)
  have H := sum_wick_coefficients μ W Y X₀.eps 6 f a
    (fun j hj => hi Y j (by omega)) (fun j hj => hw j (by omega))
  change -(∑ j ∈ range 6, X₀.eps^j*a j) = _
  rw [H,one_div]
  rfl

theorem formal_order_four_cov (H : WindowIntegrability (n := n) X₀ Y B W)
    (o : Lattice) (V : Config Lattice n) :
    integralCovariance μ (fun z => windowFormalValue Y B z Y J 4 V)
      (fun z => windowFormalValue Y B z o J 4 V) =
        ∑ p ∈ (range 4) ×ˢ (range 4), formalPair X₀ Y B W o p V := by
  simp_rw [window_value_sum]
  rw [covariance_sum_both μ _ _ _ _
    (fun i hi => H.coefficient V Y i (by have := mem_range.mp hi; omega))
    (fun k hk => H.coefficient V o k (by have := mem_range.mp hk; omega))
    (fun i hi k hk => H.product V Y o i k (by have := mem_range.mp hi; omega)
      (by have := mem_range.mp hk; omega)),sum_product]
  rfl

end SigmaModel.WindowRetained
