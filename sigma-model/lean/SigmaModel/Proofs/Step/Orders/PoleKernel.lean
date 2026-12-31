module

public import SigmaModel.Proofs.Step.Orders.OrderAlgebra
public import SigmaModel.Proofs.Step.Exact.KernelVector

/-! The leading pole contraction commutes with absolutely summable kernels (L1954–L1957). -/

public section

namespace SigmaModel.FormalOrders

open Classical FormalContraction ObsFold ExactKernel PolynomialSums

variable {X X' : Type}

/-- A coefficientwise pole contraction can be taken before the kernel sum. -/
theorem poleContract_kernel {A B : Type} {K : A → B → ℝ} {U : B → FormalVec X X'}
    (hK : AbsBound K) (hU : UniformVec U) (x : A) (j : ℕ) :
    poleContract (fun a => PowerSeries.coeff j (kerVec K U x a)) =
      gramSum (fun b => K x b • poleContract (fun a => PowerSeries.coeff j (U b a))) := by
  ext m
  rw [poleContract_coeff, coeff_gramSum]
  simp only [MvPowerSeries.coeff_smul, poleContract_coeff, MvPowerSeries.coeff_mul,
    kerVec_coeff, Finset.mul_sum]
  have hs (a : Leg X X') (p : Monomial X X' × Monomial X X') :
      Summable (fun b => K x b * MvPowerSeries.coeff p.1 (PowerSeries.coeff j (U b a)) *
        MvPowerSeries.coeff p.2 (letter a .pole)) :=
    (summable_mul_coeff hK hU x a j p.1).mul_right _
  simp only [← tsum_mul_right]
  rw [Summable.tsum_finsetSum]
  · apply Finset.sum_congr rfl
    intro a ha
    rw [Summable.tsum_finsetSum]
    · simp only [mul_assoc]
    · exact fun p _ => by simpa only [mul_assoc] using hs a p
  · intro a _
    exact summable_sum fun p _ => by simpa only [mul_assoc] using hs a p

theorem poleContract_kernel_zero {A B : Type} {K : A → B → ℝ} {U : B → FormalVec X X'}
    (hK : AbsBound K) (hU : UniformVec U) (x : A) (j : ℕ)
    (h : ∀ b, poleContract (fun a => PowerSeries.coeff j (U b a)) = 0) :
    poleContract (fun a => PowerSeries.coeff j (kerVec K U x a)) = 0 := by
  simp [poleContract_kernel hK hU x j, h, gramSum_zero]

/-- The first coefficient of the product with an aligned field is the pole contraction. -/
theorem dot_first_aligned (U V : FormalVec X X')
    (hU : ∀ a, Starts 1 (U a))
    (hV : ∀ a, PowerSeries.coeff 0 (V a) = if a = .pole then 1 else 0) :
    PowerSeries.coeff 1 (formalDot U V) =
      poleContract (fun a => PowerSeries.coeff 1 (U a)) := by
  have h0 (a : Leg X X') : Starts 0 (V a) := starts_any _
  have he := dot_leading U V hU h0
  rw [Nat.add_zero] at he
  rw [he]
  ext m
  let f : Leg X X' × Leg X X' → ℝ := fun p =>
    MvPowerSeries.coeff m (PowerSeries.coeff 1 (U p.1) *
      PowerSeries.coeff 0 (V p.2) * letter p.1 p.2)
  let e : Leg X X' → Leg X X' × Leg X X' := fun a => (a,.pole)
  have hinj : Function.Injective e := fun a b h => congrArg Prod.fst h
  have hsup : Function.support f ⊆ Set.range e := by
    rintro ⟨a,b⟩ hab
    by_cases hb : b = .pole
    · exact ⟨a, by simp [e, hb]⟩
    · exact False.elim (hab (by simp [f, hV, hb]))
  change (∑' p, f p) = _
  rw [← hinj.tsum_eq hsup]
  exact tsum_congr fun a => by simp [f, e, hV]

/-- Two aligned fields with tangent linear coefficients have no linear scalar-product variation. -/
theorem dot_aligned_first (U V : FormalVec X X')
    (hU : ∀ a, PowerSeries.coeff 0 (U a) = if a = .pole then 1 else 0)
    (hV : ∀ a, PowerSeries.coeff 0 (V a) = if a = .pole then 1 else 0)
    (hu : poleContract (fun a => PowerSeries.coeff 1 (U a)) = 0)
    (hv : poleContract (fun a => PowerSeries.coeff 1 (V a)) = 0) :
    PowerSeries.coeff 1 (formalDot U V) = 0 := by
  let P : FormalVec X X' := legVec .pole
  have hp0 (a : Leg X X') : PowerSeries.coeff 0 (P a) = if a = .pole then 1 else 0 := by
    rw [legVec_zero]
    simp [eq_comm]
  have hp1 (a : Leg X X') : PowerSeries.coeff 1 (P a) = 0 := legVec_one _ _
  have hd (W : FormalVec X X')
      (hw : ∀ a, PowerSeries.coeff 0 (W a) = if a = .pole then 1 else 0) (a : Leg X X') :
      Starts 1 ((W - P) a) := by
    rw [starts_one_iff]
    change PowerSeries.coeff 0 (W a - P a) = 0
    rw [map_sub, hw, hp0, sub_self]
  have hpu := dot_first_aligned (U - P) V (hd U hU) hV
  have hpv := dot_first_aligned (V - P) P (hd V hV) hp0
  rw [formalDot_sub_left, map_sub] at hpu hpv
  simp only [Pi.sub_apply, map_sub, hp1, sub_zero, hu, hv] at hpu hpv
  rw [formalDot_comm V P] at hpv
  have hpp : PowerSeries.coeff 1 (formalDot P P) = 0 := by
    simp [formalDot, coeff_formalSum, coeff_mul_one, hp1, gramSum_zero]
  rw [hpp, sub_zero] at hpv
  rw [hpv, sub_zero] at hpu
  exact hpu

end SigmaModel.FormalOrders
