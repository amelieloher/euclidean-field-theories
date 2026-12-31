module

public import SigmaModel.Proofs.Step.WindowRetained.PolyOrderPath

/-! The ordinary old polynomial exponent admits a grouped absolute derivative
majorant on the active chart, LowWindowRetainedBound, L2028–L2034. -/

public section

namespace SigmaModel.WindowRetained

open Classical Finset LiftFlatScore ExpPolynomialTerms

variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] {n : ℕ}
  (X : StepOn ℝ n Lattice Lattice) (B : Finset Lattice)
  (V q : D → Config Lattice n) (a : D)

local notation "st" => (fun t => StepState.mk B ∅ (V t) (q t))

private theorem negative_weighted_sum {I : Type} (S : Finset I)
    (f : I → D → ℝ) (w N : I → ℝ) (C : ℝ)
    (h : ∀ i ∈ S, LiftFlatScore.JetAt 8 (f i) a (N i))
    (hC : ∀ i ∈ S, |w i| * N i ≤ C * N i) :
    LiftFlatScore.JetAt 8 (fun t => -∑ i ∈ S, w i * f i t) a
      (C * ∑ i ∈ S, N i) := by
  have H := (LiftFlatScore.JetAt.sum S (fun i hi => (h i hi).smul (w i))).smul (-1 : ℝ)
  simp only [norm_neg,norm_one,one_mul,smul_eq_mul,neg_one_mul] at H
  apply H.mono
  rw [mul_sum]
  simpa only [Real.norm_eq_abs] using sum_le_sum hC

omit [NormedAddCommGroup D] [NormedSpace ℝ D] in
theorem polyExp_eq_orders (P : Finset Lattice) (o : Lattice) (j : ℕ) :
    (fun t => X.polyExp (st t) j o P) =
      (fun t => -∑ p ∈ polyOrders.filter (·.1 = j),
        X.b^((p.2:ℤ)-p.1)*polyOrderField X B V q P o p t) := by
  funext t
  unfold StepOn.polyExp polyOrderField
  congr 1
  apply sum_congr rfl
  intro p hp
  congr 1
  apply sum_congr rfl
  intro x hx
  apply tsum_congr
  intro r
  split_ifs <;> rfl

/-- The finite scalar weights of the five orders cost at most two strength powers. -/
theorem poly_orders_budget (P : Finset Lattice) (o : Lattice) (j : ℕ)
    (A : ℝ) (hA : 0 ≤ A) (hb : 1 ≤ X.b)
    (hN : ∀ p ∈ polyOrders.filter (·.1 = j),
      LiftFlatScore.JetAt 8 (polyOrderField X B V q P o p) a
        (A*grouped X p (o,P))) :
    LiftFlatScore.JetAt 8 (fun t => X.polyExp (st t) j o P) a
      (X.b^2*A*∑ p ∈ polyOrders.filter (·.1 = j), grouped X p (o,P)) := by
  let S := polyOrders.filter (·.1 = j)
  have hB (p : ℕ × ℕ) (hp : p ∈ S) : |X.b ^ ((p.2:ℤ)-p.1)| ≤ X.b^2 := by
    rw [abs_of_nonneg (zpow_nonneg (zero_le_one.trans hb) _),← zpow_natCast]
    apply zpow_le_zpow_right₀ hb
    have hh := (mem_filter.mp hp).1
    simp only [polyOrders,mem_insert,mem_singleton] at hh
    rcases hh with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have H' := negative_weighted_sum a S (polyOrderField X B V q P o)
    (fun p => X.b^((p.2:ℤ)-p.1)) (fun p => A*grouped X p (o,P)) (X.b^2) hN
    (fun p hp => mul_le_mul_of_nonneg_right (hB p hp)
      (mul_nonneg hA (grouped_nonneg X p (o,P))))
  rw [polyExp_eq_orders X B V q P o j]
  change LiftFlatScore.JetAt 8
    (fun t => -∑ p ∈ S, X.b^((p.2:ℤ)-p.1)*polyOrderField X B V q P o p t)
      a (X.b^2*A*∑ p ∈ S, grouped X p (o,P))
  have he : X.b^2 * ∑ p ∈ S, A * grouped X p (o,P) =
      X.b^2*A*∑ p ∈ S, grouped X p (o,P) := by rw [← mul_sum,mul_assoc]
  rw [← he]
  exact H'

end SigmaModel.WindowRetained
