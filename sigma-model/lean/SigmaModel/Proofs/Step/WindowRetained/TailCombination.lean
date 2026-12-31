module

public import SigmaModel.Proofs.Step.WindowRetained.RegionalJetEnvelope
public import SigmaModel.Proofs.Step.WindowRetained.CovarianceJets
public import SigmaModel.Proofs.Step.LowExpansion.FormalSizes

/-! Combine the common absolute envelope for the single, pair and repetition
errors, LowWindowRetainedBound, L2028–L2048. -/

public section

namespace SigmaModel.WindowRetained

open Classical CommonRead LowExpansionAux

variable {n : ℕ} (X₀ : StepData) (Y : Lattice)
  (L : Finset (StepLabel Lattice Lattice))

local notation "X" => X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩
local notation "P" => Periods.plane.ball X₀.M' Y
local notation "W" => lowMomentWindow X₀ Y
local notation "B" => paddedRegion (X) Y
local notation "E" => Periods.plane.bondsIn P
local notation "J" => StepOn.windowLegs X W
local notation "Ω" => (StepOn.free X B ∅ × Fin n → ℝ)
local notation "c" => ((9:ℝ)^11*(Nat.factorial 8:ℝ))

/-- A single polynomial budget dominates all exceptional integrand differences. -/
structure TailJetBounds (Z : Ω) (A : ℝ) : Prop where
  single : ∀ o, Periods.plane.SmoothLe 8 X₀.u' Y E (fun V =>
    originFirst X B P Y L o 0 V Z+originFirst X B P Y L o 1 V Z-
      windowFormalValue Y B Z o J 6 V) A
  leading : ∀ o, Periods.plane.SmoothLe 8 X₀.u' Y E (fun V =>
    originFirst X B P Y L o 0 V Z-windowFormalValue Y B Z o J 4 V) A
  physical : ∀ o, Periods.plane.SmoothLe 8 X₀.u' Y E (originFirst X B P Y L o 0 · Z) A
  formal : ∀ o, Periods.plane.SmoothLe 8 X₀.u' Y E (windowFormalValue Y B Z o J 4) A
  repeated : ∀ o, Periods.plane.SmoothLe 8 X₀.u' Y E (originRepeat X B P Y L o · Z) A
  pair : ∀ o p, Periods.plane.SmoothLe 8 X₀.u' Y E (fun V =>
    originFirst X B P Y L o 0 V Z*originFirst X B P Y L p 0 V Z-
      windowFormalValue Y B Z o J 4 V*windowFormalValue Y B Z p J 4 V) A
  coefficient : ∀ o j, j ≤ 5 → Periods.plane.SmoothLe 8 X₀.u' Y E
    (weightedCoefficient X₀ Y B W o j · Z) A
  coefficient_pair : ∀ o p j k, j ≤ 5 → k ≤ 5 →
    Periods.plane.SmoothLe 8 X₀.u' Y E (fun V =>
      weightedCoefficient X₀ Y B W o j V Z*weightedCoefficient X₀ Y B W p k V Z) A

theorem tail_jet_bounds (Z : Ω) (T : ℝ) (hT : 65540 ≤ T)
    (hu : 0 < X₀.u') (H : RegionalJetEnvelope X₀ Y L Z T) :
    TailJetBounds X₀ Y L Z (T^1200010) := by
  have hT' : 1 ≤ T := by linarith
  let A := T^600000
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have h₁ : 3*A ≤ T^1200010 := by
    calc
      _ ≤ T*A := mul_le_mul_of_nonneg_right (by linarith) hA
      _ = T^600001 := by dsimp [A]; ring
      _ ≤ _ := pow_le_pow_right₀ hT' (by decide)
  have h₂ : 2*c*A^2 ≤ T^1200010 := by
    have hc : 2*c ≤ T^4 := by
      have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 65540) hT 4
      norm_num [Nat.factorial] at h ⊢
      linarith
    calc
      _ ≤ T^4*A^2 := mul_le_mul_of_nonneg_right hc (sq_nonneg _)
      _ = T^1200004 := by dsimp [A]; ring
      _ ≤ _ := pow_le_pow_right₀ hT' (by decide)
  have hA' : A ≤ T^1200010 := by linarith [h₁]
  have hp : c*A*A ≤ T^1200010 := by
    have hc : 0 ≤ c*A^2 := by positivity
    nlinarith only [h₂,hc]
  refine ⟨?_,?_,fun o => smoothLe_mono_real (H.first o 0) hA',
    fun o => smoothLe_mono_real (H.formal o 4 (by decide)) hA',
    fun o => smoothLe_mono_real (H.repeated o) hA',?_,
    fun o j hj => smoothLe_mono_real (H.coefficient o j hj) hA',?_⟩
  · intro o
    have h := smoothLe_sub ((H.first o 0).add (H.first o 1)) (H.formal o 6 le_rfl)
    exact smoothLe_mono_real h (by linarith [h₁])
  · intro o
    exact smoothLe_mono_real (smoothLe_sub (H.first o 0) (H.formal o 4 (by decide))) (by
      linarith [h₁])
  · intro o p
    have h := smoothLe_sub (smoothLe_mul hu (H.first o 0) (H.first p 0))
      (smoothLe_mul hu (H.formal o 4 (by decide)) (H.formal p 4 (by decide)))
    apply smoothLe_mono_real h
    simp only [Nat.cast_ofNat,show (8:ℝ)+1=9 by norm_num,show (8+3:ℕ)=11 by decide]
    change c*A*A+c*A*A ≤ _
    nlinarith only [h₂]
  · intro o p j k hj hk
    apply smoothLe_mono_real (smoothLe_mul hu (H.coefficient o j hj) (H.coefficient p k hk))
    simpa only [Nat.cast_ofNat,show (8:ℝ)+1=9 by norm_num,show (8+3:ℕ)=11 by decide] using hp

end SigmaModel.WindowRetained

