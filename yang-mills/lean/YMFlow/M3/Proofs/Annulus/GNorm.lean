module

public import YMFlow.M3.Proofs.Annulus.GShape

/-!
# l.annulus, helper: the scaled norm of `ℝ[t]/(t³)` and the loop in coefficients (B:982)

`nR R a = |a₀| + R⁻²|a₁| + R⁻⁴|a₂|` is submultiplicative and `|a₂| ≤ R⁴ nR R a`: a coefficient of `tʲ` of size
`R^{e+2j}` counts as `R^e`. The loop `¼Σ_{γε}F_{γε}Tr(ad_γ A₂ ad_ε A₁)` in `ℝ[t]/(t³)` (`loopT`) is trilinear,
with `nR(loopT F A₂ A₁) ≤ K M(F)M(A₂)M(A₁)`, `M` the sum of `nR` over the entries.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Annulus

open YMFlow YMFlow.Lib.SUChart
open YMFlow.Lib.Ward (T3 tT)

variable {N : ℕ}

/-- The scaled norm. -/
def nR (R : ℝ) (a : T3) : ℝ := |a 0| + |a 1| / R ^ 2 + |a 2| / R ^ 4

lemma nR_nonneg (R : ℝ) (a : T3) : 0 ≤ nR R a := by unfold nR; positivity

lemma nR_add (R : ℝ) (a b : T3) : nR R (a + b) ≤ nR R a + nR R b := by
  unfold nR
  simp only [YMFlow.Lib.Ward.T3.add_apply]
  have h0 := abs_add_le (a 0) (b 0)
  have h1 : |a 1 + b 1| / R ^ 2 ≤ |a 1| / R ^ 2 + |b 1| / R ^ 2 := by
    rw [← add_div]; exact div_le_div_of_nonneg_right (abs_add_le _ _) (by positivity)
  have h2 : |a 2 + b 2| / R ^ 4 ≤ |a 2| / R ^ 4 + |b 2| / R ^ 4 := by
    rw [← add_div]; exact div_le_div_of_nonneg_right (abs_add_le _ _) (by positivity)
  linarith

lemma nR_smul (R c : ℝ) (a : T3) : nR R (c • a) = |c| * nR R a := by
  unfold nR; simp only [YMFlow.Lib.Ward.T3.smul_apply, abs_mul]; ring

lemma nR_zero (R : ℝ) : nR R 0 = 0 := by unfold nR; simp

lemma nR_sum {ι : Type} (s : Finset ι) (R : ℝ) (f : ι → T3) : nR R (∑ i ∈ s, f i) ≤ ∑ i ∈ s, nR R (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [nR_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (nR_add R _ _).trans (add_le_add le_rfl ih)

lemma nR_mul {R : ℝ} (hR : 0 < R) (a b : T3) : nR R (a * b) ≤ nR R a * nR R b := by
  unfold nR
  simp only [YMFlow.Lib.Ward.T3.mul_apply0, YMFlow.Lib.Ward.T3.mul_apply1, YMFlow.Lib.Ward.T3.mul_apply2]
  have hR2 : 0 < R ^ 2 := by positivity
  have h4 : R ^ 4 = R ^ 2 * R ^ 2 := by ring
  rw [h4]
  have e1 : |a 0 * b 1 + a 1 * b 0| ≤ |a 0| * |b 1| + |a 1| * |b 0| := by
    rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
  have e2 : |a 0 * b 2 + a 1 * b 1 + a 2 * b 0| ≤ |a 0| * |b 2| + |a 1| * |b 1| + |a 2| * |b 0| := by
    rw [← abs_mul, ← abs_mul, ← abs_mul]
    exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  have p0 := abs_nonneg (a 0); have p1 := abs_nonneg (a 1); have p2 := abs_nonneg (a 2)
  have q0 := abs_nonneg (b 0); have q1 := abs_nonneg (b 1); have q2 := abs_nonneg (b 2)
  set r := R ^ 2
  have k1 : |a 0 * b 1 + a 1 * b 0| / r ≤ (|a 0| * |b 1| + |a 1| * |b 0|) / r :=
    div_le_div_of_nonneg_right e1 hR2.le
  have k2 : |a 0 * b 2 + a 1 * b 1 + a 2 * b 0| / (r * r) ≤ (|a 0| * |b 2| + |a 1| * |b 1| + |a 2| * |b 0|) / (r * r) :=
    div_le_div_of_nonneg_right e2 (by positivity)
  rw [abs_mul]
  refine (add_le_add (add_le_add le_rfl k1) k2).trans ?_
  have : (|a 0| + |a 1| / r + |a 2| / (r * r)) * (|b 0| + |b 1| / r + |b 2| / (r * r)) -
      (|a 0| * |b 0| + (|a 0| * |b 1| + |a 1| * |b 0|) / r + (|a 0| * |b 2| + |a 1| * |b 1| + |a 2| * |b 0|) / (r * r)) =
      (|a 1| * |b 2| + |a 2| * |b 1|) / (r * r * r) + |a 2| * |b 2| / (r * r * r * r) := by
    field_simp; ring
  have : 0 ≤ (|a 1| * |b 2| + |a 2| * |b 1|) / (r * r * r) + |a 2| * |b 2| / (r * r * r * r) := by positivity
  linarith

lemma abs_two_le {R : ℝ} (hR : 0 < R) (a : T3) : |a 2| ≤ R ^ 4 * nR R a := by
  have h : |a 2| / R ^ 4 ≤ nR R a := by
    unfold nR
    have := abs_nonneg (a 0)
    have : 0 ≤ |a 1| / R ^ 2 := by positivity
    linarith
  calc |a 2| = R ^ 4 * (|a 2| / R ^ 4) := by field_simp
    _ ≤ R ^ 4 * nR R a := mul_le_mul_of_nonneg_left h (by positivity)

lemma nR_one (R : ℝ) : nR R 1 = 1 := by unfold nR; simp

/-! ## Matrices of power series -/

/-- `T3`-valued matrices. -/
abbrev TM (N : ℕ) : Type := LieIdx N → LieIdx N → T3

/-- The size of a matrix: the sum of the norms of the entries. -/
def MR (R : ℝ) (A : TM N) : ℝ := ∑ a, ∑ b, nR R (A a b)

lemma MR_nonneg (R : ℝ) (A : TM N) : 0 ≤ MR R A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => nR_nonneg R _

lemma nR_le_MR (R : ℝ) (A : TM N) (a b : LieIdx N) : nR R (A a b) ≤ MR R A := by
  unfold MR
  refine le_trans ?_ (Finset.single_le_sum (f := fun a => ∑ b, nR R (A a b)) (fun a _ =>
    Finset.sum_nonneg fun _ _ => nR_nonneg R _) (Finset.mem_univ a))
  exact Finset.single_le_sum (f := fun b => nR R (A a b)) (fun _ _ => nR_nonneg R _) (Finset.mem_univ b)

/-- The product of matrices. -/
def mmul (A B : TM N) : TM N := fun a b => ∑ c, A a c * B c b

lemma MR_mmul {R : ℝ} (hR : 0 < R) (A B : TM N) : MR R (mmul A B) ≤ MR R A * MR R B := by
  unfold MR mmul
  calc ∑ a, ∑ b, nR R (∑ c, A a c * B c b) ≤ ∑ a, ∑ b, ∑ c, nR R (A a c) * nR R (B c b) :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
          (nR_sum _ R _).trans (Finset.sum_le_sum fun c _ => nR_mul hR _ _)
    _ = ∑ a, ∑ c, nR R (A a c) * ∑ b, nR R (B c b) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun c _ => (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ a, ∑ c, nR R (A a c) * ∑ c', ∑ b, nR R (B c' b) :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (f := fun c => ∑ b, nR R (B c b)) (fun _ _ => Finset.sum_nonneg fun _ _ =>
            nR_nonneg R _) (Finset.mem_univ c)) (nR_nonneg R _)
    _ = _ := by simp only [← Finset.sum_mul]

lemma MR_add (R : ℝ) (A B : TM N) : MR R (A + B) ≤ MR R A + MR R B := by
  unfold MR
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun b _ => nR_add R _ _

/-! ## The loop -/

/-- The bound of the structure constants. -/
def KC (N : ℕ) : ℝ := ∑ γ, ∑ a, ∑ b, |Cm N γ a b|

lemma abs_Cm_le (γ a b : LieIdx N) : |Cm N γ a b| ≤ KC N := by
  unfold KC
  refine le_trans ?_ (Finset.single_le_sum (f := fun γ => ∑ a, ∑ b, |Cm N γ a b|) (fun _ _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ γ))
  refine le_trans ?_ (Finset.single_le_sum (f := fun a => ∑ b, |Cm N γ a b|) (fun _ _ =>
    Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ a))
  exact Finset.single_le_sum (f := fun b => |Cm N γ a b|) (fun _ _ => abs_nonneg _) (Finset.mem_univ b)

lemma KC_nonneg (N : ℕ) : 0 ≤ KC N :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- `Tr(ad_γ A₂ ad_ε A₁)` in `ℝ[t]/(t³)`. -/
def trT (γ ε : LieIdx N) (A₂ A₁ : TM N) : T3 :=
  ∑ β₁, ∑ α₂, ∑ β₂, ∑ α₁, (Cm N γ β₁ α₂ * Cm N ε β₂ α₁) • (A₂ α₂ β₂ * A₁ α₁ β₁)

/-- **The loop** `¼Σ_{γε}F_{γε}Tr(ad_γ A₂ ad_ε A₁)` in `ℝ[t]/(t³)`. -/
def loopT (F A₂ A₁ : TM N) : T3 := (1 / 4 : ℝ) • ∑ γ, ∑ ε, F γ ε * trT γ ε A₂ A₁

lemma nR_trT {R : ℝ} (hR : 0 < R) (γ ε : LieIdx N) (A₂ A₁ : TM N) :
    nR R (trT γ ε A₂ A₁) ≤ (Fintype.card (LieIdx N) : ℝ) ^ 4 * KC N ^ 2 * (MR R A₂ * MR R A₁) := by
  unfold trT
  have hb : ∀ β₁ α₂ β₂ α₁ : LieIdx N, nR R ((Cm N γ β₁ α₂ * Cm N ε β₂ α₁) • (A₂ α₂ β₂ * A₁ α₁ β₁)) ≤
      KC N ^ 2 * (MR R A₂ * MR R A₁) := fun β₁ α₂ β₂ α₁ => by
    rw [nR_smul, abs_mul, pow_two]
    refine mul_le_mul (mul_le_mul (abs_Cm_le _ _ _) (abs_Cm_le _ _ _) (abs_nonneg _) (KC_nonneg N))
      ((nR_mul hR _ _).trans (mul_le_mul (nR_le_MR R A₂ _ _) (nR_le_MR R A₁ _ _) (nR_nonneg R _) (MR_nonneg R _)))
      (nR_nonneg R _) (mul_nonneg (KC_nonneg N) (KC_nonneg N))
  calc nR R (∑ β₁, ∑ α₂, ∑ β₂, ∑ α₁, (Cm N γ β₁ α₂ * Cm N ε β₂ α₁) • (A₂ α₂ β₂ * A₁ α₁ β₁))
      ≤ ∑ β₁ : LieIdx N, ∑ α₂ : LieIdx N, ∑ β₂ : LieIdx N, ∑ α₁ : LieIdx N, KC N ^ 2 * (MR R A₂ * MR R A₁) := by
        refine (nR_sum _ R _).trans (Finset.sum_le_sum fun β₁ _ => ?_)
        refine (nR_sum _ R _).trans (Finset.sum_le_sum fun α₂ _ => ?_)
        refine (nR_sum _ R _).trans (Finset.sum_le_sum fun β₂ _ => ?_)
        exact (nR_sum _ R _).trans (Finset.sum_le_sum fun α₁ _ => hb β₁ α₂ β₂ α₁)
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

lemma nR_loopT {R : ℝ} (hR : 0 < R) (F A₂ A₁ : TM N) :
    nR R (loopT F A₂ A₁) ≤ (Fintype.card (LieIdx N) : ℝ) ^ 4 * KC N ^ 2 * (MR R F * MR R A₂ * MR R A₁) := by
  unfold loopT
  rw [nR_smul]
  set K := (Fintype.card (LieIdx N) : ℝ) ^ 4 * KC N ^ 2
  have hK : 0 ≤ K := by positivity
  have h1 : nR R (∑ γ, ∑ ε, F γ ε * trT γ ε A₂ A₁) ≤ ∑ γ, ∑ ε, nR R (F γ ε) * (K * (MR R A₂ * MR R A₁)) :=
    (nR_sum _ R _).trans (Finset.sum_le_sum fun γ _ => (nR_sum _ R _).trans (Finset.sum_le_sum fun ε _ =>
      (nR_mul hR _ _).trans (mul_le_mul_of_nonneg_left (nR_trT hR γ ε A₂ A₁) (nR_nonneg R _))))
  have h2 : ∑ γ, ∑ ε, nR R (F γ ε) * (K * (MR R A₂ * MR R A₁)) = MR R F * (K * (MR R A₂ * MR R A₁)) := by
    unfold MR; simp only [← Finset.sum_mul]
  rw [h2] at h1
  have : |(1 / 4 : ℝ)| ≤ 1 := by norm_num [abs_of_pos]
  calc |(1 / 4 : ℝ)| * nR R (∑ γ, ∑ ε, F γ ε * trT γ ε A₂ A₁) ≤ 1 * (MR R F * (K * (MR R A₂ * MR R A₁))) :=
        mul_le_mul this h1 (nR_nonneg R _) zero_le_one
    _ = K * (MR R F * MR R A₂ * MR R A₁) := by ring

/-- Trilinearity: the difference of two loops. -/
lemma loopT_sub (F A₂ A₁ F' A₂' A₁' : TM N) :
    loopT F A₂ A₁ - loopT F' A₂' A₁' =
      loopT (F - F') A₂ A₁ + loopT F' (A₂ - A₂') A₁ + loopT F' A₂' (A₁ - A₁') := by
  unfold loopT trT
  simp only [← smul_add, ← smul_sub, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Pi.sub_apply]
  congr 1
  refine Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun ε _ => ?_
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun β₁ _ => Finset.sum_congr rfl fun α₂ _ => Finset.sum_congr rfl fun β₂ _ =>
    Finset.sum_congr rfl fun α₁ _ => ?_
  simp only [mul_smul_comm]
  rw [← smul_add, ← smul_add, ← smul_sub]
  congr 1
  ring

end YMFlow.M3.Proofs.Annulus
