module

public import SigmaModel.Proofs.Step.WindowRetained.GaussianEnvelope
public import SigmaModel.Proofs.Step.WindowRetained.IntegralDifference

/-! Integrability and finite output dependence of the regional functions,
LowWindowRetainedBound, L2028–L2048. -/

public section

namespace SigmaModel.WindowRetained

open Classical MeasureTheory

variable {n : ℕ} (X : StepOn ℝ n Lattice Lattice) (B P : Finset Lattice)

local notation "Ω" => (X.free B ∅ × Fin n → ℝ)
local notation "μ" => X.noise n B ∅
local notation "E" => Periods.plane.bondsIn P

/-- The Gaussian integrand is only tested on the local chord domain. -/
structure TestedIntegrand (f : Config Lattice n → Ω → ℝ) : Prop where
  locality : ∀ z, DependsOn (f · z) (P : Set Lattice)
  integrable : ∀ V, (∀ e ∈ E, ‖Periods.plane.diff V e‖ < 4*X.u') → Integrable (f V) μ

theorem TestedIntegrand.sub {f g : Config Lattice n → Ω → ℝ}
    (hf : TestedIntegrand X B P f) (hg : TestedIntegrand X B P g) :
    TestedIntegrand X B P (fun V z => f V z-g V z) :=
  ⟨fun z _V _W h => congrArg₂ (· - ·) (hf.locality z h) (hg.locality z h),
    fun V hV => (hf.integrable V hV).sub (hg.integrable V hV)⟩

theorem TestedIntegrand.mul {f g : Config Lattice n → Ω → ℝ}
    (hf : TestedIntegrand X B P f) (hg : TestedIntegrand X B P g)
    (hfg : ∀ V, (∀ e ∈ E, ‖Periods.plane.diff V e‖ < 4*X.u') →
      Integrable (fun z => f V z*g V z) μ) :
    TestedIntegrand X B P (fun V z => f V z*g V z) :=
  ⟨fun z _V _W h => congrArg₂ (· * ·) (hf.locality z h) (hg.locality z h),hfg⟩

/-- Integration retains a calm-event coupling order through order six. -/
theorem integrate_tested_order (Y : Lattice) (K : ℝ) {f : Config Lattice n → Ω → ℝ}
    (hf : TestedIntegrand X B P f) (R : ℝ) (k : ℕ) (b : Ω → ℝ)
    (hR : 0 ≤ R) (hk : k ≤ 6) (he : 0 ≤ X.eps ∧ X.eps ≤ 1)
    (hbig : 1 ≤ X.big) (hu : 0 < X.u') (hS : Periods.plane.sites E ⊆ P)
    (hb : ∀ z, 0 ≤ b z) (hbi : Integrable b μ)
    (hcalm : ∀ z ∈ X.calm B K, Periods.plane.SmoothLe 8 X.u' Y E (f · z) (R*X.eps^k))
    (htail : ∀ z ∈ (X.calm B K)ᶜ, Periods.plane.SmoothLe 8 X.u' Y E (f · z) (b z))
    (ht : (∫ z in (X.calm B K)ᶜ, b z ∂μ) ≤ X.eps^6) :
    Periods.plane.SmoothLe 8 X.u' Y E (fun V => ∫ z, f V z ∂μ) (9*(R+1)*X.eps^k) := by
  have H := integrated_calm_order X B P Y K f R k 0 b hR hk he hbig hu hb hbi hS
    hf.locality (fun V hV => (hf.integrable V hV).aestronglyMeasurable)
    (fun z hz => by simpa only [pow_zero,mul_one] using hcalm z hz) htail ht
  simpa only [pow_zero,mul_one] using H

theorem integrate_tested_difference (Y : Lattice) (K : ℝ)
    (f g : Config Lattice n → Ω → ℝ)
    (hf : TestedIntegrand X B P f) (hg : TestedIntegrand X B P g)
    (R : ℝ) (k : ℕ) (b : Ω → ℝ)
    (hR : 0 ≤ R) (hk : k ≤ 6) (he : 0 ≤ X.eps ∧ X.eps ≤ 1)
    (hbig : 1 ≤ X.big) (hu : 0 < X.u') (hS : Periods.plane.sites E ⊆ P)
    (hb : ∀ z, 0 ≤ b z) (hbi : Integrable b μ)
    (hcalm : ∀ z ∈ X.calm B K,
      Periods.plane.SmoothLe 8 X.u' Y E (fun V => f V z-g V z) (R*X.eps^k))
    (htail : ∀ z ∈ (X.calm B K)ᶜ,
      Periods.plane.SmoothLe 8 X.u' Y E (fun V => f V z-g V z) (b z))
    (ht : (∫ z in (X.calm B K)ᶜ, b z ∂μ) ≤ X.eps^6) :
    Periods.plane.SmoothLe 8 X.u' Y E (fun V => (∫ z, f V z ∂μ)-∫ z, g V z ∂μ)
      (9*(R+1)*X.eps^k) :=
  integral_difference_jet μ f g hu _
    (integrate_tested_order X B P Y K (TestedIntegrand.sub X B P hf hg) R k b hR hk he hbig hu hS
      hb hbi hcalm htail ht) hf.integrable hg.integrable

end SigmaModel.WindowRetained

