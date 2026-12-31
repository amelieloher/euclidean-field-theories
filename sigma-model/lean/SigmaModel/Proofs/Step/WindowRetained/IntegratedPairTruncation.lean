module

public import SigmaModel.Proofs.Step.WindowRetained.IntegratedCovariance
public import SigmaModel.Proofs.Step.WindowRetained.PairTruncationJets
public import SigmaModel.Proofs.Step.WindowRetained.CovarianceBound
public import SigmaModel.Proofs.Step.LowExpansion.FormalSizes

/-! The discarded high pair and the exponentially small low coefficients
contribute only sixth-order integrated jets, LowWindowRetainedBound, L2036–L2048. -/

public section

namespace SigmaModel.WindowRetained

open Classical MeasureTheory LowExpansionAux

variable {n : ℕ} (X : StepOn ℝ n Lattice Lattice) (B P : Finset Lattice)
  (Y : Lattice) (K R : ℝ)

local notation "Ω" => (X.free B ∅ × Fin n → ℝ)
local notation "μ" => X.noise n B ∅
local notation "E" => Periods.plane.bondsIn P
local notation "c" => ((9:ℝ)^11*(Nat.factorial 8:ℝ))

@[expose] def retainedCouplingOrder (j : ℕ) := if j < 2 then 6 else j

theorem retained_pair_order (p : ℕ × ℕ)
    (hp : (p.1 < 4 ∧ p.2 < 4 ∧ 6 ≤ p.1+p.2) ∨
      (p.1+p.2 < 6 ∧ (p.1 < 2 ∨ p.2 < 2))) :
    p.1 ≤ 5 ∧ p.2 ≤ 5 ∧ 6 ≤ retainedCouplingOrder p.1+retainedCouplingOrder p.2 := by
  unfold retainedCouplingOrder
  split_ifs <;> omega

theorem integrated_pair_bound (f g : Config Lattice n → Ω → ℝ)
    (b : Ω → ℝ) (k l : ℕ)
    (hR : 0 ≤ R) (he : 0 ≤ X.eps ∧ X.eps ≤ 1) (hbig : 1 ≤ X.big)
    (hu : 0 < X.u') (hS : Periods.plane.sites E ⊆ P)
    (hk : k ≤ 6) (hl : l ≤ 6) (hkl : 6 ≤ k+l)
    (hb : ExceptionalJetBudget X B K b)
    (hf : TestedIntegrand X B P f) (hg : TestedIntegrand X B P g)
    (hfg : TestedIntegrand X B P (fun V z => f V z*g V z))
    (hf₀ : ∀ z ∈ X.calm B K, Periods.plane.SmoothLe 8 X.u' Y E (f · z) (R*X.eps^k))
    (hg₀ : ∀ z ∈ X.calm B K, Periods.plane.SmoothLe 8 X.u' Y E (g · z) (R*X.eps^l))
    (hf₁ : ∀ z ∈ (X.calm B K)ᶜ, Periods.plane.SmoothLe 8 X.u' Y E (f · z) (b z))
    (hg₁ : ∀ z ∈ (X.calm B K)ᶜ, Periods.plane.SmoothLe 8 X.u' Y E (g · z) (b z))
    (hfg₁ : ∀ z ∈ (X.calm B K)ᶜ,
      Periods.plane.SmoothLe 8 X.u' Y E (fun V => f V z*g V z) (b z)) :
    Periods.plane.SmoothLe 8 X.u' Y E (fun V => integralCovariance μ (f V) (g V))
      ((9*(c*R^2+1)+c*(9*(R+1))^2)*X.eps^6) := by
  have h₁ := integrate_tested_order X B P Y K hf R k b hR hk he hbig hu hS
    hb.nonneg hb.integrable hf₀ hf₁ hb.small
  have h₂ := integrate_tested_order X B P Y K hg R l b hR hl he hbig hu hS
    hb.nonneg hb.integrable hg₀ hg₁ hb.small
  have hp (z : Ω) (hz : z ∈ X.calm B K) :
      Periods.plane.SmoothLe 8 X.u' Y E (fun V => f V z*g V z) (c*R^2*X.eps^6) := by
    apply smoothLe_mono_real (smoothLe_mul hu (hf₀ z hz) (hg₀ z hz))
    calc
      _ = c*R^2*X.eps^(k+l) := by rw [pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one he.1 he.2 hkl) (by positivity)
  have hj := integrate_tested_order X B P Y K hfg (c*R^2) 6 b (by positivity) le_rfl
    he hbig hu hS hb.nonneg hb.integrable hp hfg₁ hb.small
  apply smoothLe_mono_real (covariance_jet_bound μ f g _ _ _ hu h₁ h₂ hj)
  calc
    _ = 9*(c*R^2+1)*X.eps^6+c*(9*(R+1))^2*X.eps^(k+l) := by rw [pow_add]; ring
    _ ≤ 9*(c*R^2+1)*X.eps^6+c*(9*(R+1))^2*X.eps^6 :=
      add_le_add_right (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one he.1 he.2 hkl)
        (show 0 ≤ c*(9*(R+1))^2 by positivity)) _
    _ = _ := by ring

end SigmaModel.WindowRetained
