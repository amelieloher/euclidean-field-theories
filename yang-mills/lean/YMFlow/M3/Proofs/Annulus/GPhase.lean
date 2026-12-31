module

public import YMFlow.M3.Proofs.Annulus.GTrans
public import YMFlow.M3.Proofs.Annulus.Piece

/-!
# l.annulus, helper: phases of the ghost loop and the comparison of two loops (B:982)

The phases `Ex(r t)` with `|r| = O(R)` are `1 + O(R⁻¹)` in the scaled norm (`MR_Ex_sub`); the triangle phase is at
most the product of two sides (`abs_tri_le`); two loops whose entries are close are close (`loop_close`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Annulus

open YMFlow YMFlow.Lib.SUChart
open YMFlow.Lib.Ward (T3 tT)

variable {N : ℕ}

/-- The identity in `TM`. -/
def IM : TM N := fun a b => if a = b then 1 else 0

lemma mmul_IM (A : TM N) : mmul IM A = A := by
  funext a b
  simp only [mmul, IM, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

lemma mmul_sub_left (A B C : TM N) : mmul A C - mmul B C = mmul (A - B) C := by
  funext a b
  simp only [mmul, Pi.sub_apply, ← Finset.sum_sub_distrib, sub_mul]

lemma Ex_eq_exp (X : Lie N) (r t : ℝ) : Ex X (r * t) = NormedSpace.exp (r • zfrak X t) := by
  simp only [Ex, zfrak, smul_smul]

lemma tM_Ex (X : Lie N) (r : ℝ) (q γ : LieIdx N) :
    tM (fun t => Ex X (r * t)) q γ = T3.mk fun n => (adMat X ^ (n : ℕ)) q γ / ((n : ℕ).factorial : ℝ) * r ^ (n : ℕ) := by
  simp only [tM, Ex_eq_exp]
  exact tT_exp X r q γ

/-- The size of `ad X` and `(ad X)²`. -/
def KX (X : Lie N) : ℝ := ∑ q, ∑ γ, (|adMat X q γ| + |(adMat X ^ 2) q γ|)

lemma KX_nonneg (X : Lie N) : 0 ≤ KX X := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity

lemma MR_Ex_sub (X : Lie N) (r : ℝ) {R : ℝ} (hR : 0 < R) :
    MR R (tM (fun t => Ex X (r * t)) - IM) ≤ KX X * (|r| / R ^ 2 + r ^ 2 / R ^ 4) := by
  unfold MR KX
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun q _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun γ _ => ?_
  have h0 : ((tM (fun t => Ex X (r * t)) - IM : TM N)) q γ 0 = 0 := by
    simp only [Pi.sub_apply, T3.sub_apply, tM_Ex, T3.mk_apply, IM]
    by_cases h : q = γ <;> simp [h]
  have h1 : ((tM (fun t => Ex X (r * t)) - IM : TM N)) q γ 1 = adMat X q γ * r := by
    simp only [Pi.sub_apply, T3.sub_apply, tM_Ex, T3.mk_apply, IM]
    by_cases h : q = γ <;> simp [h]
  have h2 : ((tM (fun t => Ex X (r * t)) - IM : TM N)) q γ 2 = (adMat X ^ 2) q γ / 2 * r ^ 2 := by
    simp only [Pi.sub_apply, T3.sub_apply, tM_Ex, T3.mk_apply, IM]
    by_cases h : q = γ <;> simp [h]
  unfold nR
  rw [h0, h1, h2, abs_zero, zero_add, abs_mul, abs_mul, abs_div, abs_two, abs_pow, sq_abs]
  have hR2 : 0 < R ^ 2 := by positivity
  have hR4 : 0 < R ^ 4 := by positivity
  have e1 : |adMat X q γ| * |r| / R ^ 2 = |adMat X q γ| * (|r| / R ^ 2) := by ring
  have e2 : |(adMat X ^ 2) q γ| / 2 * r ^ 2 / R ^ 4 = |(adMat X ^ 2) q γ| * (r ^ 2 / R ^ 4) / 2 := by ring
  rw [e1, e2]
  have p1 : 0 ≤ |(adMat X ^ 2) q γ| * (r ^ 2 / R ^ 4) := by positivity
  have p2 : 0 ≤ |adMat X q γ| * (r ^ 2 / R ^ 4) := by positivity
  have p3 : 0 ≤ |(adMat X ^ 2) q γ| * (|r| / R ^ 2) := by positivity
  have ex : (|adMat X q γ| + |(adMat X ^ 2) q γ|) * (|r| / R ^ 2 + r ^ 2 / R ^ 4) =
      |adMat X q γ| * (|r| / R ^ 2) + |(adMat X ^ 2) q γ| * (r ^ 2 / R ^ 4) +
        (|adMat X q γ| * (r ^ 2 / R ^ 4) + |(adMat X ^ 2) q γ| * (|r| / R ^ 2)) := by ring
  rw [ex]
  linarith

lemma tri_eq (a b c : Dir → ℝ) :
    tri a b c = (1 / 2 : ℝ) * ((b 0 - a 0) * (c 1 - a 1) - (c 0 - a 0) * (b 1 - a 1)) := by
  unfold tri; ring

lemma abs_tri_le (a b c : Dir → ℝ) : |tri a b c| ≤ ‖b - a‖ * ‖c - a‖ := by
  rw [tri_eq]
  have hb : ∀ i, |b i - a i| ≤ ‖b - a‖ := fun i => by
    rw [← Real.norm_eq_abs, ← Pi.sub_apply]; exact norm_le_pi_norm (b - a) i
  have hc : ∀ i, |c i - a i| ≤ ‖c - a‖ := fun i => by
    rw [← Real.norm_eq_abs, ← Pi.sub_apply]; exact norm_le_pi_norm (c - a) i
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have h1 := abs_sub ((b 0 - a 0) * (c 1 - a 1)) ((c 0 - a 0) * (b 1 - a 1))
  rw [abs_mul, abs_mul] at h1
  have h2 : |b 0 - a 0| * |c 1 - a 1| ≤ ‖b - a‖ * ‖c - a‖ :=
    mul_le_mul (hb 0) (hc 1) (abs_nonneg _) (norm_nonneg _)
  have h3 : |c 0 - a 0| * |b 1 - a 1| ≤ ‖b - a‖ * ‖c - a‖ := by
    rw [mul_comm]; exact mul_le_mul (hb 1) (hc 0) (abs_nonneg _) (norm_nonneg _)
  linarith

/-- **Two loops whose entries are close.** -/
lemma loop_close {R : ℝ} (hR : 0 < R) (F A₂ A₁ F' A₂' A₁' : TM N) {c₃ c₂ c₁ d₃ d₂ d₁ : ℝ}
    (h₃ : MR R F' ≤ c₃) (h₂ : MR R A₂' ≤ c₂) (h₁ : MR R A₁' ≤ c₁)
    (k₃ : MR R (F - F') ≤ d₃) (k₂ : MR R (A₂ - A₂') ≤ d₂) (k₁ : MR R (A₁ - A₁') ≤ d₁) :
    nR R (loopT F A₂ A₁ - loopT F' A₂' A₁') ≤
      (Fintype.card (LieIdx N) : ℝ) ^ 4 * KC N ^ 2 *
        (d₃ * (c₂ + d₂) * (c₁ + d₁) + c₃ * d₂ * (c₁ + d₁) + c₃ * c₂ * d₁) := by
  set K := (Fintype.card (LieIdx N) : ℝ) ^ 4 * KC N ^ 2
  have hK : 0 ≤ K := by positivity
  have m₂ : MR R A₂ ≤ c₂ + d₂ := by
    have := MR_add R A₂' (A₂ - A₂'); rw [add_sub_cancel] at this; linarith
  have m₁ : MR R A₁ ≤ c₁ + d₁ := by
    have := MR_add R A₁' (A₁ - A₁'); rw [add_sub_cancel] at this; linarith
  have p₃ := MR_nonneg R F'
  have p₂ := MR_nonneg R A₂
  have p₂' := MR_nonneg R A₂'
  have p₁ := MR_nonneg R A₁
  have q₃ := MR_nonneg R (F - F')
  have q₂ := MR_nonneg R (A₂ - A₂')
  have q₁ := MR_nonneg R (A₁ - A₁')
  rw [loopT_sub]
  refine (nR_add R _ _).trans ((add_le_add (nR_add R _ _) le_rfl).trans ?_)
  have t₁ := nR_loopT hR (F - F') A₂ A₁
  have t₂ := nR_loopT hR F' (A₂ - A₂') A₁
  have t₃ := nR_loopT hR F' A₂' (A₁ - A₁')
  have u₁ : MR R (F - F') * MR R A₂ * MR R A₁ ≤ d₃ * (c₂ + d₂) * (c₁ + d₁) :=
    mul_le_mul (mul_le_mul k₃ m₂ p₂ (q₃.trans k₃)) m₁ p₁ (mul_nonneg (q₃.trans k₃) (p₂.trans m₂))
  have u₂ : MR R F' * MR R (A₂ - A₂') * MR R A₁ ≤ c₃ * d₂ * (c₁ + d₁) :=
    mul_le_mul (mul_le_mul h₃ k₂ q₂ (p₃.trans h₃)) m₁ p₁ (mul_nonneg (p₃.trans h₃) (q₂.trans k₂))
  have u₃ : MR R F' * MR R A₂' * MR R (A₁ - A₁') ≤ c₃ * c₂ * d₁ :=
    mul_le_mul (mul_le_mul h₃ h₂ p₂' (p₃.trans h₃)) k₁ q₁ (mul_nonneg (p₃.trans h₃) (p₂'.trans h₂))
  have := mul_le_mul_of_nonneg_left u₁ hK
  have := mul_le_mul_of_nonneg_left u₂ hK
  have := mul_le_mul_of_nonneg_left u₃ hK
  nlinarith

end YMFlow.M3.Proofs.Annulus
