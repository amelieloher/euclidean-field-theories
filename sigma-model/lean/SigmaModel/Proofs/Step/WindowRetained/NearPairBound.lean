module

public import SigmaModel.Proofs.Step.WindowRetained.FormalTruncationBound
public import SigmaModel.Proofs.Step.WindowRetained.PhysicalProducts

/-! The inner-origin connected covariance is accurate through total order five,
LowWindowRetainedBound, L2036–L2048. -/

public section

namespace SigmaModel.WindowRetained

open Classical MeasureTheory CommonRead

variable {n : ℕ} (X₀ : StepData) (Y : Lattice) (B W : Finset Lattice)
  (L : Finset (StepLabel Lattice Lattice))

local notation "X" => X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩
local notation "P" => Periods.plane.ball X₀.M' Y
local notation "E" => Periods.plane.bondsIn P
local notation "μ" => StepOn.noise X n B ∅
local notation "J" => StepOn.windowLegs X W
local notation "Ω" => (StepOn.free X B ∅ × Fin n → ℝ)
local notation "f" => (fun o => originFirst X B P Y L o 0)
local notation "F" => (fun o V z => windowFormalValue Y B z o J 4 V)
local notation "c" => ((9:ℝ)^11*(Nat.factorial 8:ℝ))

theorem near_pair_bound (H : WindowIntegrability (n := n) X₀ Y B W)
    (hphys : PhysicalIntegrability X B P Y L) (hY : Y ∈ P)
    (o : Lattice) (K R : ℝ) (b : Ω → ℝ)
    (hR : 0 ≤ R) (he : 0 ≤ X₀.eps ∧ X₀.eps ≤ 1) (hbig : 1 ≤ X₀.big)
    (hu : 0 < X₀.u') (hS : Periods.plane.sites E ⊆ P)
    (hb : ExceptionalJetBudget X B K b)
    (hf₁ : LeadingJetComparison X B P Y K R (f Y) (F Y) b)
    (hf₂ : LeadingJetComparison X B P Y K R (f o) (F o) b)
    (htail : ∀ z ∈ ((X).calm B K)ᶜ,
      Periods.plane.SmoothLe 8 X₀.u' Y E (fun V => f Y V z*f o V z-F Y V z*F o V z) (b z))
    (h₀ : ∀ p j, j ≤ 5 → ∀ z ∈ (X).calm B K,
      Periods.plane.SmoothLe 8 X₀.u' Y E (weightedCoefficient X₀ Y B W p j · z)
        (R*X₀.eps^(retainedCouplingOrder j)))
    (h₁ : ∀ p j, j ≤ 5 → ∀ z ∈ ((X).calm B K)ᶜ,
      Periods.plane.SmoothLe 8 X₀.u' Y E (weightedCoefficient X₀ Y B W p j · z) (b z))
    (hp : ∀ p q j k, j ≤ 5 → k ≤ 5 → ∀ z ∈ ((X).calm B K)ᶜ,
      Periods.plane.SmoothLe 8 X₀.u' Y E
        (fun V => weightedCoefficient X₀ Y B W p j V z*weightedCoefficient X₀ Y B W q k V z)
        (b z)) :
    Periods.plane.SmoothLe 8 X₀.u' Y E (fun V =>
      integralCovariance μ (f Y V) (f o V)-formalCovSum X₀ Y B W o V)
      ((9*(2*c*R^2+1)+2*c*(9*(R+1))^2)*X₀.eps^6+
        52*((9*(c*R^2+1)+c*(9*(R+1))^2)*X₀.eps^6)) := by
  have hprod := origin_product_tested X B P Y L hphys hY Y o 0 0
  have hformal : TestedIntegrand X B P (fun V z => F Y V z*F o V z) :=
    TestedIntegrand.mul X B P hf₁.formal hf₂.formal (fun V _ => window_value_product X₀ Y B W H
        V Y o 4 4
      (by decide) (by decide))
  have H₁ := integrated_covariance_error X B P Y K R (f Y) (f o) (F Y) (F o) b
    hR he hbig hu hS hb hf₁ hf₂ hprod hformal htail
  have H₂ := formal_truncation_bound X₀ Y B W H o K R b hR he hbig hu hS hb h₀ h₁ hp
  have H₃ := H₁.add H₂
  convert H₃ using 1 <;> try rfl
  funext V
  simp only [Pi.add_apply]
  ring

end SigmaModel.WindowRetained
