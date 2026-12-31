module

public import SigmaModel.Proofs.Step.WindowRetained.TestedIntegrands
public import SigmaModel.Proofs.Step.WindowRetained.CovarianceBound
public import SigmaModel.Proofs.Step.LowExpansion.FormalSizes

/-! Absolute covariance bounds proportional to the separate label charges,
LowWindowRetainedBound, L2050–L2060. -/

public section

namespace SigmaModel.WindowRetained

open Classical MeasureTheory Set LowExpansionAux

variable {n : ℕ} (X : StepOn ℝ n Lattice Lattice) (B P : Finset Lattice) (Y : Lattice)

local notation "Ω" => (X.free B ∅ × Fin n → ℝ)
local notation "μ" => X.noise n B ∅
local notation "E" => Periods.plane.bondsIn P
local notation "c" => ((9:ℝ)^11*(Nat.factorial 8:ℝ))

theorem integrated_weighted_majorant (f : Config Lattice n → Ω → ℝ)
    (hf : TestedIntegrand X B P f) (b : Ω → ℝ) (w M : ℝ)
    (hu : 0 < X.u') (hS : Periods.plane.sites E ⊆ P)
    (hw : 0 ≤ w) (hb : ∀ z, 0 ≤ b z) (hbi : Integrable b μ)
    (hM : (∫ z, b z ∂μ) ≤ M)
    (h : ∀ z, Periods.plane.SmoothLe 8 X.u' Y E (f · z) (b z*w)) :
    Periods.plane.SmoothLe 8 X.u' Y E (fun V => ∫ z, f V z ∂μ) (9*M*w) := by
  have H := integral_smoothLe_majorant P hS μ univ MeasurableSet.univ f (fun z => b z*w) hu
    (fun z _ => mul_nonneg (hb z) hw) (hbi.mul_const w).integrableOn
    (fun z _ => hf.locality z)
    (fun V hV => (hf.integrable V hV).aestronglyMeasurable.restrict) (fun z _ => h z)
  simp only [Measure.restrict_univ] at H
  apply smoothLe_mono_real H
  rw [integral_mul_const]
  calc
    _ = 9*(∫ z, b z ∂μ)*w := by norm_num; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hM (by norm_num : (0:ℝ) ≤ 9)) hw

theorem weighted_covariance_bound (f g : Config Lattice n → Ω → ℝ)
    (hf : TestedIntegrand X B P f) (hg : TestedIntegrand X B P g)
    (hfg : TestedIntegrand X B P (fun V z => f V z*g V z))
    (b : Ω → ℝ) (w v M N : ℝ) (hw : 0 ≤ w) (hv : 0 ≤ v)
    (hu : 0 < X.u') (hS : Periods.plane.sites E ⊆ P)
    (hb : ∀ z, 0 ≤ b z) (hbi : Integrable b μ)
    (hb₂ : Integrable (fun z => b z^2) μ)
    (hM : (∫ z, b z ∂μ) ≤ M) (hN : (∫ z, b z^2 ∂μ) ≤ N)
    (h₁ : ∀ z, Periods.plane.SmoothLe 8 X.u' Y E (f · z) (b z*w))
    (h₂ : ∀ z, Periods.plane.SmoothLe 8 X.u' Y E (g · z) (b z*v)) :
    Periods.plane.SmoothLe 8 X.u' Y E (fun V => integralCovariance μ (f V) (g V))
      ((9*N*c+c*(9*M)^2)*w*v) := by
  have h₁' := integrated_weighted_majorant X B P Y f hf b w M hu hS hw hb hbi hM h₁
  have h₂' := integrated_weighted_majorant X B P Y g hg b v M hu hS hv hb hbi hM h₂
  have hj (z : Ω) :
      Periods.plane.SmoothLe 8 X.u' Y E (fun V => f V z*g V z) (b z^2*(c*w*v)) := by
    have H := smoothLe_mul hu (h₁ z) (h₂ z)
    convert H using 1
    ring
  have hj' := integrated_weighted_majorant X B P Y (fun V z => f V z*g V z) hfg
    (fun z => b z^2) (c*w*v) N hu hS (by positivity) (fun _ => sq_nonneg _) hb₂ hN hj
  have H := covariance_jet_bound μ f g _ _ _ hu h₁' h₂' hj'
  convert H using 1
  ring

end SigmaModel.WindowRetained
