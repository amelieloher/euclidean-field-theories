module

public import SigmaModel.Proofs.Step.Orders.Dot

/-! The algebra of vanishing low coefficients at L1949–L1958. -/

@[expose] public section

namespace SigmaModel.FormalOrders

open Classical FormalContraction

variable {X X' : Type}

/-- A scalar formal series starts at the specified order. -/
def Starts (k : ℕ) (F : Formal X X') : Prop :=
  ∀ j < k, PowerSeries.coeff j F = 0

theorem starts_mono {k l : ℕ} {F : Formal X X'} (h : Starts k F) (hle : l ≤ k) :
    Starts l F := fun j hj => h j (hj.trans_le hle)

theorem starts_zero (k : ℕ) : Starts k (0 : Formal X X') := by
  intro j _
  simp

theorem starts_add {k : ℕ} {F H : Formal X X'} (hF : Starts k F) (hH : Starts k H) :
    Starts k (F + H) := by
  intro j hj
  simp [hF j hj, hH j hj]

theorem starts_sub {k : ℕ} {F H : Formal X X'} (hF : Starts k F) (hH : Starts k H) :
    Starts k (F - H) := by
  intro j hj
  simp [hF j hj, hH j hj]

theorem starts_smul {k : ℕ} {F : Formal X X'} (hF : Starts k F) (z : ℝ) :
    Starts k (z • F) := by
  intro j hj
  simp [hF j hj]

theorem starts_mul {k l : ℕ} {F H : Formal X X'} (hF : Starts k F) (hH : Starts l H) :
    Starts (k + l) (F * H) := by
  intro j hj
  rw [PowerSeries.coeff_mul]
  apply Finset.sum_eq_zero
  intro p hp
  have he := Finset.mem_antidiagonal.mp hp
  by_cases hh : p.1 < k
  · rw [hF _ hh, zero_mul]
  · rw [hH _ (by omega), mul_zero]

theorem starts_any (F : Formal X X') : Starts 0 F := by
  intro j hj
  omega

theorem starts_pow {k : ℕ} {F : Formal X X'} (hF : Starts k F) (i : ℕ) :
    Starts (i * k) (F ^ i) := by
  induction i with
  | zero => simpa using starts_any (1 : Formal X X')
  | succ i ih =>
    rw [pow_succ, Nat.succ_mul]
    exact starts_mul ih hF

theorem starts_G : Starts 1 (formalG : Formal X X') := by
  intro j hj
  have : j = 0 := by omega
  subst j
  simp [formalG]

theorem starts_sum {ι : Type*} {k : ℕ} {F : ι → Formal X X'} (S : Finset ι)
    (hF : ∀ i ∈ S, Starts k (F i)) : Starts k (∑ i ∈ S, F i) := by
  intro j hj
  rw [map_sum]
  exact Finset.sum_eq_zero fun i hi => hF i hi j hj

theorem starts_tsum {ι : Type*} {k : ℕ} {F : ι → Formal X X'}
    (hF : ∀ i, Starts k (F i)) : Starts k (formalSum F) := by
  intro j hj
  simp [coeff_formalSum, fun i => hF i j hj, gramSum_zero]

theorem starts_dot {k l : ℕ} {U V : FormalVec X X'}
    (hU : ∀ a, Starts k (U a)) (hV : ∀ a, Starts l (V a)) :
    Starts (k + l) (formalDot U V) := by
  unfold formalDot
  exact starts_tsum fun p => by
    simpa only [Nat.add_zero] using starts_mul (starts_mul (hU p.1) (hV p.2))
      (starts_any (PowerSeries.C (letter p.1 p.2)))

theorem starts_ker {k : ℕ} {A B : Type} (K : A → B → ℝ) {U : B → FormalVec X X'}
    (hU : ∀ b a, Starts k (U b a)) (x : A) (a : Leg X X') :
    Starts k (kerVec K U x a) :=
  starts_tsum fun b => starts_smul (hU b a) _

theorem starts_sqrt_sub_one {k : ℕ} {F : Formal X X'} (hF : Starts k F) :
    Starts k (formalSqrt F - 1) := by
  have he : formalSqrt F - 1 =
      -(1 / 2 : ℝ) • F - (1 / 8 : ℝ) • F ^ 2 - (1 / 16 : ℝ) • F ^ 3 := by
    unfold formalSqrt
    simp only [neg_smul]
    abel
  rw [he]
  exact starts_sub (starts_sub (starts_smul hF _)
    (starts_smul (starts_mono (starts_pow hF 2) (by omega)) _))
    (starts_smul (starts_mono (starts_pow hF 3) (by omega)) _)

theorem starts_invSqrt_sub_one {k : ℕ} {F : Formal X X'} (hF : Starts k F) :
    Starts k (formalInvSqrt F - 1) := by
  have he : formalInvSqrt F - 1 =
      (1 / 2 : ℝ) • F + (3 / 8 : ℝ) • F ^ 2 + (5 / 16 : ℝ) • F ^ 3 := by
    unfold formalInvSqrt
    abel
  rw [he]
  exact starts_add (starts_add (starts_smul hF _)
    (starts_smul (starts_mono (starts_pow hF 2) (by omega)) _))
    (starts_smul (starts_mono (starts_pow hF 3) (by omega)) _)

theorem starts_halfLog {k : ℕ} {F : Formal X X'} (hF : Starts k F) :
    Starts k (formalHalfLog F) :=
  starts_add (starts_add (starts_smul hF _)
    (starts_smul (starts_mono (starts_pow hF 2) (by omega)) _))
    (starts_smul (starts_mono (starts_pow hF 3) (by omega)) _)

theorem starts_one_iff (F : Formal X X') :
    Starts 1 F ↔ PowerSeries.coeff 0 F = 0 := by
  constructor
  · exact fun h => h 0 (by decide)
  · intro h j hj
    have : j = 0 := by omega
    rwa [this]

theorem starts_two_iff (F : Formal X X') :
    Starts 2 F ↔ PowerSeries.coeff 0 F = 0 ∧ PowerSeries.coeff 1 F = 0 := by
  constructor
  · exact fun h => ⟨h 0 (by decide), h 1 (by decide)⟩
  · intro h j hj
    interval_cases j <;> tauto

/-- The lowest nonzero dot coefficient, expressed using the lowest vector coefficients. -/
theorem dot_leading {k l : ℕ} (U V : FormalVec X X')
    (hU : ∀ a, Starts k (U a)) (hV : ∀ a, Starts l (V a)) :
    PowerSeries.coeff (k + l) (formalDot U V) =
      gramSum (fun p : Leg X X' × Leg X X' =>
        PowerSeries.coeff k (U p.1) * PowerSeries.coeff l (V p.2) * letter p.1 p.2) := by
  simp only [formalDot, coeff_formalSum, PowerSeries.coeff_mul_C]
  congr 1
  funext p
  congr 1
  rw [PowerSeries.coeff_mul, Finset.sum_eq_single (k,l)]
  · rintro ⟨i,j⟩ hij hne
    have he : i + j = k + l := Finset.mem_antidiagonal.mp hij
    by_cases hi : i < k
    · simp [hU p.1 i hi]
    · have hj : j < l := by
        by_contra! hh
        have hi' : i = k := by omega
        have hj' : j = l := by omega
        exact hne (Prod.ext hi' hj')
      simp [hV p.2 j hj]
  · simp

/-- A first-order tangent field is orthogonal at leading order to a
second-order field with just a pole component. -/
theorem starts_dot_four (U V : FormalVec X X')
    (hU : ∀ a, Starts 1 (U a)) (hV : ∀ a, Starts 2 (V a))
    (hn : ∀ a, a ≠ .pole → PowerSeries.coeff 2 (V a) = 0)
    (ht : gramSum (fun a => PowerSeries.coeff 1 (U a) * letter a .pole) = 0) :
    Starts 4 (formalDot U V) := by
  intro j hj
  by_cases hl : j < 3
  · exact starts_dot hU hV j hl
  · have he : j = 1 + 2 := by omega
    rw [he, dot_leading U V hU hV]
    ext m
    let f : Leg X X' × Leg X X' → ℝ := fun p =>
      MvPowerSeries.coeff m (PowerSeries.coeff 1 (U p.1) *
        PowerSeries.coeff 2 (V p.2) * letter p.1 p.2)
    let e : Leg X X' → Leg X X' × Leg X X' := fun a => (a,.pole)
    have hinj : Function.Injective e := fun a b h => congrArg Prod.fst h
    have hsup : Function.support f ⊆ Set.range e := by
      rintro ⟨a,b⟩ hab
      by_cases hb : b = .pole
      · exact ⟨a, by simp [e, hb]⟩
      · exact False.elim (hab (by simp [f, hn b hb]))
    change (∑' p, f p) = _
    rw [← hinj.tsum_eq hsup]
    -- multiplication by a fixed Gram series commutes with this coefficientwise sum
    have h (a : Leg X X') :
        f (e a) = MvPowerSeries.coeff m
          ((PowerSeries.coeff 1 (U a) * letter a .pole) *
            PowerSeries.coeff 2 (V .pole)) := by
      dsimp [f,e]
      rw [mul_right_comm]
    simp only [h]
    -- Only the pole and the noise labels of the target monomial may contribute.
    let S := relevantLegs m
    have hz (a : Leg X X') (ha : a ∉ S) (q : Monomial X X') (hq : q ≤ m) :
        MvPowerSeries.coeff q (PowerSeries.coeff 1 (U a) * letter a .pole) = 0 :=
      pole_coeff_vanish (fun a => PowerSeries.coeff 1 (U a)) hq ha
    rw [tsum_eq_sum (s := S)]
    · rw [← map_sum, ← Finset.sum_mul]
      have he (q : Monomial X X') (hq : q ≤ m) :
          MvPowerSeries.coeff q (∑ a ∈ S, PowerSeries.coeff 1 (U a) * letter a .pole) = 0 := by
        rw [map_sum]
        calc
          _ = ∑' a : Leg X X', MvPowerSeries.coeff q
              (PowerSeries.coeff 1 (U a) * letter a .pole) :=
            (tsum_eq_sum (fun a ha => hz a ha q hq)).symm
          _ = 0 := by
            change MvPowerSeries.coeff q (gramSum _) = 0
            rw [ht, map_zero]
      rw [MvPowerSeries.coeff_mul]
      apply Finset.sum_eq_zero
      intro p hp
      have hle : p.1 ≤ m := by
        rw [← Finset.mem_antidiagonal.mp hp]
        exact le_add_of_nonneg_right (by exact zero_le)
      rw [he p.1 hle, zero_mul]
    · intro a ha
      rw [MvPowerSeries.coeff_mul]
      apply Finset.sum_eq_zero
      intro p hp
      have hle : p.1 ≤ m := by
        rw [← Finset.mem_antidiagonal.mp hp]
        exact le_add_of_nonneg_right (by exact zero_le)
      rw [hz a ha p.1 hle, zero_mul]

end SigmaModel.FormalOrders

