module

public import SigmaModel.Proofs.Step.WindowRetained.OriginFactors
public import SigmaModel.Proofs.Step.WindowRetained.CovarianceJets
public import SigmaModel.Proofs.Step.LowExpansion.FormalSizes

/-! The derivative budgets of all retained supports sum with the numerical charges,
LowWindowRetainedBound, L2028–L2034. -/

public section

namespace SigmaModel.WindowRetained

open Classical Finset LowExpansionAux

theorem sum_sq_le_sq_sum {I : Type} (S : Finset I) (f : I → ℝ)
    (hf : ∀ i ∈ S, 0 ≤ f i) :
    ∑ i ∈ S, f i^2 ≤ (∑ i ∈ S, f i)^2 := by
  rw [pow_two,mul_sum]
  exact sum_le_sum fun i hi => by
    rw [pow_two,mul_comm]
    exact mul_le_mul_of_nonneg_right (single_le_sum hf hi) (hf i hi)

variable {n : ℕ} (X : StepOn ℝ n Lattice Lattice) (B P : Finset Lattice)
  (Y : Lattice) (L : Finset (StepLabel Lattice Lattice))
  (Z : X.free B ∅ × Fin n → ℝ)

local notation "E" => Periods.plane.bondsIn P
local notation "W" => (fun a V => X.factor (X.calmState B (constantExtension P Y V) Z) a)
local notation "c" => ((9:ℝ)^11*(Nat.factorial 8:ℝ))

theorem origin_first_tail_sum (o : Lattice) (j : Fin 2) (D Q : ℝ)
    (hD : 0 ≤ D) (hQ : ∑ a ∈ originLabels L o j, labelCharge X a ≤ Q)
    (h : ∀ a ∈ originLabels L o j,
      Periods.plane.SmoothLe 8 X.u' Y E (W a) (D*labelCharge X a)) :
    Periods.plane.SmoothLe 8 X.u' Y E (originFirst X B P Y L o j · Z) (D*Q) := by
  have H := LowExpansionAux.smoothLe_sum_real (originLabels L o j) W
    (fun a => D*labelCharge X a) h
  apply smoothLe_mono_real H
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left hQ hD

theorem origin_repeat_tail_sum (o : Lattice) (D Q : ℝ)
    (hD : 0 ≤ D) (_hQ : 0 ≤ Q) (hu : 0 < X.u')
    (hcharge : ∑ a ∈ originLabels L o 0, labelCharge X a ≤ Q)
    (h : ∀ a ∈ originLabels L o 0,
      Periods.plane.SmoothLe 8 X.u' Y E (W a) (D*labelCharge X a) ∧
      Periods.plane.SmoothLe 8 X.u' Y E (W (repeatedLabel a)) (D*labelCharge X a^2)) :
    Periods.plane.SmoothLe 8 X.u' Y E (originRepeat X B P Y L o · Z)
      ((2*D+c*D^2)*Q^2) := by
  have hterm (a : StepLabel Lattice Lattice) (ha : a ∈ originLabels L o 0) :
      Periods.plane.SmoothLe 8 X.u' Y E (fun V => 2*W (repeatedLabel a) V-(W a V)^2)
      ((2*D+c*D^2)*labelCharge X a^2) := by
    have h₁ := smoothLe_const_mul (2:ℝ) (h a ha).2
    have h₂ := smoothLe_mul hu (h a ha).1 (h a ha).1
    simp only [Real.norm_ofNat] at h₁
    have H := smoothLe_sub h₁ h₂
    convert H using 1 <;> ring
  have H := LowExpansionAux.smoothLe_sum_real (originLabels L o 0) _
    (fun a => (2*D+c*D^2)*labelCharge X a^2) hterm
  apply smoothLe_mono_real H
  rw [← mul_sum]
  have hh := sum_sq_le_sq_sum (originLabels L o 0) (labelCharge X)
    (fun a _ => labelCharge_nonneg X a)
  exact mul_le_mul_of_nonneg_left
    (hh.trans (pow_le_pow_left₀ (sum_nonneg fun a _ => labelCharge_nonneg X a) hcharge 2))
    (by positivity)

end SigmaModel.WindowRetained
