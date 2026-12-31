module

public import SigmaModel.Proofs.Step.WindowRetained.TestedIntegrands
public import SigmaModel.Proofs.Step.WindowRetained.CovarianceJets

/-! The deterministic fourth-order leading-exponent accuracy and the
second-order size give the sixth-order integrated covariance error (L2036–L2048). -/

public section

namespace SigmaModel.WindowRetained

open Classical MeasureTheory

variable {n : ℕ} (X : StepOn ℝ n Lattice Lattice) (B P : Finset Lattice)
  (Y : Lattice) (K R : ℝ)

local notation "Ω" => (X.free B ∅ × Fin n → ℝ)
local notation "μ" => X.noise n B ∅
local notation "E" => Periods.plane.bondsIn P
local notation "c" => ((9:ℝ)^11*(Nat.factorial 8:ℝ))

/-- The same integrable exceptional envelope is used for single errors, leading
factors, and the product error. -/
structure ExceptionalJetBudget (b : Ω → ℝ) : Prop where
  nonneg : ∀ z, 0 ≤ b z
  integrable : Integrable b μ
  small : (∫ z in (X.calm B K)ᶜ, b z ∂μ) ≤ X.eps^6

structure LeadingJetComparison (f F : Config Lattice n → Ω → ℝ) (b : Ω → ℝ) : Prop where
  physical : TestedIntegrand X B P f
  formal : TestedIntegrand X B P F
  calm_error : ∀ z ∈ X.calm B K,
    Periods.plane.SmoothLe 8 X.u' Y E (fun V => f V z-F V z) (R*X.eps^4)
  calm_physical : ∀ z ∈ X.calm B K,
    Periods.plane.SmoothLe 8 X.u' Y E (f · z) (R*X.eps^2)
  calm_formal : ∀ z ∈ X.calm B K,
    Periods.plane.SmoothLe 8 X.u' Y E (F · z) (R*X.eps^2)
  tail_error : ∀ z ∈ (X.calm B K)ᶜ,
    Periods.plane.SmoothLe 8 X.u' Y E (fun V => f V z-F V z) (b z)
  tail_physical : ∀ z ∈ (X.calm B K)ᶜ, Periods.plane.SmoothLe 8 X.u' Y E (f · z) (b z)
  tail_formal : ∀ z ∈ (X.calm B K)ᶜ, Periods.plane.SmoothLe 8 X.u' Y E (F · z) (b z)

theorem integrated_covariance_error (f g F H : Config Lattice n → Ω → ℝ)
    (b : Ω → ℝ) (hR : 0 ≤ R) (he : 0 ≤ X.eps ∧ X.eps ≤ 1)
    (hbig : 1 ≤ X.big) (hu : 0 < X.u') (hS : Periods.plane.sites E ⊆ P)
    (hb : ExceptionalJetBudget X B K b)
    (hf : LeadingJetComparison X B P Y K R f F b)
    (hg : LeadingJetComparison X B P Y K R g H b)
    (hfg : TestedIntegrand X B P (fun V z => f V z*g V z))
    (hFH : TestedIntegrand X B P (fun V z => F V z*H V z))
    (htail : ∀ z ∈ (X.calm B K)ᶜ,
      Periods.plane.SmoothLe 8 X.u' Y E (fun V => f V z*g V z-F V z*H V z) (b z)) :
    Periods.plane.SmoothLe 8 X.u' Y E (fun V =>
      integralCovariance μ (f V) (g V)-integralCovariance μ (F V) (H V))
        ((9*(2*c*R^2+1)+2*c*(9*(R+1))^2)*X.eps^6) := by
  have h₁ := integrate_tested_difference X B P Y K f F hf.physical hf.formal R 4 b
    hR (by decide) he hbig hu hS hb.nonneg hb.integrable hf.calm_error hf.tail_error hb.small
  have h₂ := integrate_tested_difference X B P Y K g H hg.physical hg.formal R 4 b
    hR (by decide) he hbig hu hS hb.nonneg hb.integrable hg.calm_error hg.tail_error hb.small
  have hF := integrate_tested_order X B P Y K hf.formal R 2 b hR (by decide) he hbig hu
    hS hb.nonneg hb.integrable hf.calm_formal hf.tail_formal hb.small
  have hg' := integrate_tested_order X B P Y K hg.physical R 2 b hR (by decide) he hbig hu
    hS hb.nonneg hb.integrable hg.calm_physical hg.tail_physical hb.small
  have hj (z : Ω) (hz : z ∈ X.calm B K) :
      Periods.plane.SmoothLe 8 X.u' Y E (fun V => f V z*g V z-F V z*H V z)
        (2*c*R^2*X.eps^6) := by
    have H' := smoothLe_product_error hu (hg.calm_physical z hz) (hf.calm_formal z hz)
      (hf.calm_error z hz) (hg.calm_error z hz)
    convert H' using 1
    ring
  have hj' := integrate_tested_difference X B P Y K _ _ hfg hFH (2*c*R^2) 6 b
    (by positivity) le_rfl he hbig hu hS hb.nonneg hb.integrable hj htail hb.small
  have HH := covariance_jet_error μ f g F H _ _ _ _ _ hu h₁ h₂ hF hg' hj'
  convert HH using 1
  ring

end SigmaModel.WindowRetained
