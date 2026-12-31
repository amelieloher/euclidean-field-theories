module

public import SigmaModel.Proofs.Step.WindowRetained.CalmRegionalBounds
public import SigmaModel.Proofs.Step.WindowRetained.TailCombination
public import SigmaModel.Proofs.Step.WindowRetained.NearPairBound

/-! Integrating the common-pole approximations on the calm and exceptional
events, LowWindowRetainedBound, L2026–L2048. -/

public section

namespace SigmaModel.WindowRetained

open Classical MeasureTheory CommonRead

variable {n : ℕ} (X₀ : StepData) (Y : Lattice)
  (L : Finset (StepLabel Lattice Lattice))

local notation "X" => X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩
local notation "P" => Periods.plane.ball X₀.M' Y
local notation "W" => lowMomentWindow X₀ Y
local notation "B" => paddedRegion X Y
local notation "E" => Periods.plane.bondsIn P
local notation "J" => StepOn.windowLegs X W
local notation "μ" => StepOn.noise X n B ∅
local notation "Ω" => (StepOn.free X B ∅ × Fin n → ℝ)
local notation "c" => ((9:ℝ)^11*(Nat.factorial 8:ℝ))

@[expose] def nearPairConstant (R : ℝ) :=
  9*(2*c*R^2+1)+2*c*(9*(R+1))^2+52*(9*(c*R^2+1)+c*(9*(R+1))^2)

structure RegionalNearBound (R : ℝ) : Prop where
  single : Periods.plane.SmoothLe 8 X₀.u' Y E (fun V =>
      (∫ z, originFirst X B P Y L Y 0 V z+originFirst X B P Y L Y 1 V z ∂μ) -
      ∫ z, windowFormalValue Y B z Y J 6 V ∂μ) (9*(R+1)*X₀.eps^6)
  repeated : Periods.plane.SmoothLe 8 X₀.u' Y E
    (fun V => ∫ z, originRepeat X B P Y L Y V z ∂μ) (9*X₀.eps^6)
  pair : ∀ o, Periods.plane.dist Y o ≤ (X₀.M':ℝ)/2 →
    Periods.plane.SmoothLe 8 X₀.u' Y E (fun V =>
      integralCovariance μ (originFirst X B P Y L Y 0 V) (originFirst X B P Y L o 0 V) -
      formalCovSum X₀ Y B W o V) (nearPairConstant R*X₀.eps^6)

theorem regional_near_bound (K R : ℝ) (b : Ω → ℝ)
    (hR : 0 ≤ R) (he : 0 ≤ X₀.eps ∧ X₀.eps ≤ 1) (hu : 0 < X₀.u')
    (hbig : 1 ≤ X₀.big) (H : WindowSetup (n := n) X₀ Y L)
    (hc : CalmRegionalBounds (n := n) X₀ Y L K R)
    (hb : ExceptionalJetBudget X B K b)
    (ht : ∀ z ∈ ((X).calm B K)ᶜ, TailJetBounds X₀ Y L z (b z)) :
    RegionalNearBound (n := n) X₀ Y L R := by
  have hY := centre_mem_gather X₀ Y
  have hy : Periods.plane.dist Y Y ≤ (X₀.M':ℝ)/2 := by
    rw [FormalContraction.plane_dist_eq,sub_self]
    simp [euclNorm]
    positivity
  have hS := gather_sites_subset X₀ Y
  have hlead (o : Lattice) (ho : Periods.plane.dist Y o ≤ (X₀.M':ℝ)/2) :
      LeadingJetComparison X B P Y K R (originFirst X B P Y L o 0)
        (fun V z => windowFormalValue Y B z o J 4 V) b :=
    ⟨origin_tested X B P Y L H.integrability hY o 0,
      window_value_tested X₀ Y B W H.wick o 4 (by decide),
      hc.leading o ho,hc.physical o ho,hc.formal o ho,
      fun z hz => (ht z hz).leading o,fun z hz => (ht z hz).physical o,
      fun z hz => (ht z hz).formal o⟩
  constructor
  · exact integrate_tested_difference X B P Y K _ _
      (origin_sum_tested X B P Y L H.integrability hY Y)
      (window_value_tested X₀ Y B W H.wick Y 6 le_rfl)
      R 6 b hR le_rfl he hbig hu hS hb.nonneg hb.integrable (hc.single Y hy)
      (fun z hz => (ht z hz).single Y) hb.small
  · have H' := integrate_tested_order X B P Y K
      (repeat_tested X B P Y L H.integrability hY H.labels Y) 0 6 b le_rfl le_rfl
      he hbig hu hS hb.nonneg hb.integrable
      (fun z hz => by
        simpa only [zero_mul,show (X).u' = X₀.u' from rfl] using hc.repeated z hz)
      (fun z hz => (ht z hz).repeated Y) hb.small
    simpa only [zero_add,mul_one,show (X).u' = X₀.u' from rfl,
      show (X).eps = X₀.eps from rfl] using H'
  · intro o ho
    have H' := near_pair_bound X₀ Y B W L H.wick H.integrability hY o K R b hR
      he hbig hu hS hb (hlead Y hy) (hlead o ho) (fun z hz => (ht z hz).pair Y o)
      hc.coefficient (fun p j hj z hz => (ht z hz).coefficient p j hj)
      (fun p q j k hj hk z hz => (ht z hz).coefficient_pair p q j k hj hk)
    convert H' using 1
    unfold nearPairConstant
    ring

end SigmaModel.WindowRetained

