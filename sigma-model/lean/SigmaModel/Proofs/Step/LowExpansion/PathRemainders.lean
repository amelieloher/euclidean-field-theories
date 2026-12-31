module

public import SigmaModel.Proofs.Step.LowExpansion.JointTaylor
public import SigmaModel.Proofs.Step.LowExpansion.HighParts

/-! Consequences of the Taylor identities and the joint derivative remainder (L2038, L2061). -/

public section

namespace SigmaModel.LowExpansionAux

open Classical

variable {E X X' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [AddCommGroup X] [AddCommGroup X'] {n : ℕ}
  (I : FormalInput X X') (φ : E → Leg X X' → Amb n) (Y : X')
  (hS : FiniteFieldStencils I) (hM : FormalInput.FieldMass I) (hO : OriginStencils I)
  (he : ∀ z, inner ℝ (φ z Leg.pole) (φ z Leg.pole) = 1)
  (ht : ∀ z y, inner ℝ (φ z Leg.pole) (φ z (Leg.out y)) = 0)

include hS hM hO he ht in
theorem numerator_remainder {g R : ℝ} {x : E} (hg : 0 < g) (hR : 0 ≤ R)
    (h : ∀ t ∈ Set.Icc 0 g, LiftFlatScore.JetAt 16
      (fun tz : ℝ × E => FormalInput.pathNumerator I (φ tz.2) Y tz.1) (t,x) R) :
    LiftFlatScore.JetAt 8 (fun z => (g^2)⁻¹ * FormalInput.pathNumerator I (φ z) Y g -
      ∑ j ∈ Finset.range 8, g ^ ((j:ℤ)-2) *
        (PowerSeries.coeff j (I.exponentAt Y)).eval (φ z)) x
      ((Nat.factorial 8 : ℝ) * (9*R*g^6)) := by
  have hh := joint_divided_remainder (F := fun t z => FormalInput.pathNumerator I (φ z) Y t)
    (p := 8) (r := 8) (d := 2) (by decide) (by decide) hg hR h
  convert hh using 1
  · funext z
    have hc := (FormalInput.numerator_taylor I (φ z) hS hM hO (he z) (ht z) Y).coeff
    rw [mul_sub,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    rw [(hc j (by have := Finset.mem_range.mp hj; omega)).2,zpow_sub₀ hg.ne',zpow_natCast]
    field_simp [hg.ne', Nat.factorial_ne_zero]
  · norm_num

include hS hM hO he ht in
theorem high_remainder {g R : ℝ} {x : E} (hg : 0 < g) (hR : 0 ≤ R)
    (h : ∀ t ∈ Set.Icc 0 g, LiftFlatScore.JetAt 14
      (fun tz : ℝ × E => FormalInput.highNumerator I (φ tz.2) Y tz.1) (t,x) R) :
    LiftFlatScore.JetAt 8 (fun z => (g^2)⁻¹ * FormalInput.highNumerator I (φ z) Y g) x
      ((Nat.factorial 8 : ℝ) * (9*R*g^4)) := by
  have hh := joint_divided_remainder (F := fun t z => FormalInput.highNumerator I (φ z) Y t)
    (p := 6) (r := 8) (d := 2) (by decide) (by decide) hg hR h
  convert hh using 1
  · funext z
    have hz := (FormalInput.highNumerator_vanish I (φ z) hS hM hO (he z) (ht z) Y).zero
    have hz' : (∑ j ∈ Finset.range 6, (g^j / (j.factorial:ℝ)) *
        iteratedDeriv j (FormalInput.highNumerator I (φ z) Y) 0) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      have hj' := Finset.mem_range.mp hj
      rw [hz j (by omega) hj',mul_zero]
    rw [hz',sub_zero]
  · norm_num

end SigmaModel.LowExpansionAux
