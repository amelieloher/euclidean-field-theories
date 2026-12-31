module

public import SigmaModel.Proofs.Step.WindowRetained.FormalOriginCumulants
public import SigmaModel.Proofs.Step.WindowRetained.IntegratedPairTruncation

/-! Truncate the finite connected product to total order five,
LowWindowRetainedBound, L2036–L2048. -/

public section

namespace SigmaModel.WindowRetained

open Classical Finset MeasureTheory CommonRead

variable {n : ℕ} (X₀ : StepData) (Y : Lattice) (B W : Finset Lattice)

local notation "X" => X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩
local notation "P" => Periods.plane.ball X₀.M' Y
local notation "E" => Periods.plane.bondsIn P
local notation "μ" => StepOn.noise X n B ∅
local notation "J" => StepOn.windowLegs X W
local notation "Ω" => (StepOn.free X B ∅ × Fin n → ℝ)
local notation "F" => weightedCoefficient X₀ Y B W
local notation "c" => ((9:ℝ)^11*(Nat.factorial 8:ℝ))

theorem formal_truncation_bound (H : WindowIntegrability (n := n) X₀ Y B W)
    (o : Lattice) (K R : ℝ) (b : Ω → ℝ)
    (hR : 0 ≤ R) (he : 0 ≤ X₀.eps ∧ X₀.eps ≤ 1) (hbig : 1 ≤ X₀.big)
    (hu : 0 < X₀.u') (hS : Periods.plane.sites E ⊆ P)
    (hb : ExceptionalJetBudget X B K b)
    (h₀ : ∀ p j, j ≤ 5 → ∀ z ∈ (X).calm B K,
      Periods.plane.SmoothLe 8 X₀.u' Y E (F p j · z) (R*X₀.eps^(retainedCouplingOrder j)))
    (h₁ : ∀ p j, j ≤ 5 → ∀ z ∈ ((X).calm B K)ᶜ,
      Periods.plane.SmoothLe 8 X₀.u' Y E (F p j · z) (b z))
    (hp : ∀ p q j k, j ≤ 5 → k ≤ 5 → ∀ z ∈ ((X).calm B K)ᶜ,
      Periods.plane.SmoothLe 8 X₀.u' Y E (fun V => F p j V z*F q k V z) (b z)) :
    Periods.plane.SmoothLe 8 X₀.u' Y E (fun V =>
      integralCovariance μ (fun z => windowFormalValue Y B z Y J 4 V)
        (fun z => windowFormalValue Y B z o J 4 V)-formalCovSum X₀ Y B W o V)
        (52*((9*(c*R^2+1)+c*(9*(R+1))^2)*X₀.eps^6)) := by
  let A := (9*(c*R^2+1)+c*(9*(R+1))^2)*X₀.eps^6
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hpair (p : ℕ × ℕ) (h : (p.1 < 4 ∧ p.2 < 4 ∧ 6 ≤ p.1+p.2) ∨
      (p.1+p.2 < 6 ∧ (p.1 < 2 ∨ p.2 < 2))) :
      Periods.plane.SmoothLe 8 X₀.u' Y E (formalPair (n := n) X₀ Y B W o p) A := by
    obtain ⟨h₁',h₂',hord⟩ := retained_pair_order p h
    have hf := weighted_coefficient_tested X₀ Y B W H Y p.1 h₁'
    have hg := weighted_coefficient_tested X₀ Y B W H o p.2 h₂'
    exact integrated_pair_bound X B P Y K R (F Y p.1) (F o p.2) b
      (retainedCouplingOrder p.1) (retainedCouplingOrder p.2) hR he hbig hu hS
      (by unfold retainedCouplingOrder; split_ifs <;> omega)
      (by unfold retainedCouplingOrder; split_ifs <;> omega) hord hb hf hg
      (TestedIntegrand.mul X B P hf hg (fun V _ => H.product V Y o _ _ h₁' h₂'))
      (h₀ Y _ h₁') (h₀ o _ h₂') (h₁ Y _ h₁') (h₁ o _ h₂') (hp Y o _ _ h₁' h₂')
  have H' := pair_truncation_jet_error (formalPair X₀ Y B W o) A hA
    (fun p hp hq hr => hpair p (Or.inl ⟨hp,hq,hr⟩))
    (fun p hp hq => hpair p (Or.inr ⟨hp,hq⟩))
  have heq : (fun V => integralCovariance μ (fun z => windowFormalValue Y B z Y J 4 V)
      (fun z => windowFormalValue Y B z o J 4 V)-formalCovSum X₀ Y B W o V) =
      fun V => (∑ p ∈ (range 4) ×ˢ range 4, formalPair X₀ Y B W o p V) -
        ∑ p ∈ ((range 6) ×ˢ range 6).filter (fun p => p.1+p.2 < 6),
          formalPair X₀ Y B W o p V := by
    funext V
    rw [formal_order_four_cov X₀ Y B W H o V]
    rfl
  rw [heq]
  exact H'

end SigmaModel.WindowRetained
