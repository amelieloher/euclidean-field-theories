module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The error at one depth of the iteration
For `CalPosteriorAgreement`, P2:L4703–4706: the strength grows linearly and the window
geometrically with the depth `m`, while the added radius grows linearly, so for a large radius
unit `t` the errors decay geometrically in `m`. Arithmetic only.
-/

public section

open Real

namespace SigmaModel.CalPosteriorAgreement

private theorem pow_le_exp_quarter {c : ℝ} (hc : 0 < c) (n : ℕ) (t : ℕ) :
    ((t : ℝ)+1)^n ≤ (4/c)^n * n.factorial * exp (c/4) * exp (c*t/4) := by
  have h := pow_div_factorial_le_exp (c*(t+1)/4) (by positivity) n
  rw [div_le_iff₀ (by positivity)] at h
  have e : ((t : ℝ)+1)^n = (4/c)^n * (c*(t+1)/4)^n := by
    rw [← mul_pow]
    congr 1
    field_simp
  have e' : exp (c*(t+1)/4) = exp (c/4) * exp (c*t/4) := by
    rw [← exp_add]; ring_nf
  rw [e]
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
  rw [e']
  ring

private theorem depth_le_exp {L : ℕ} (hL : 1 ≤ L) (P m : ℕ) :
    ((m : ℝ)+1)^(3*P) * (((L : ℝ)^m)^2)^P ≤
      exp ((3*P + 2*P*log L) * (m+1)) := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hlog : 0 ≤ log L := log_nonneg (by exact_mod_cast hL)
  have h1 : (m : ℝ)+1 ≤ exp (m+1) := by
    have := add_one_le_exp ((m : ℝ)+1)
    linarith
  have h2 : ((m : ℝ)+1)^(3*P) ≤ exp (3*P*(m+1)) := by
    refine (pow_le_pow_left₀ (by positivity) h1 _).trans_eq ?_
    rw [← exp_nat_mul]
    push_cast
    ring_nf
  have h3 : (((L : ℝ)^m)^2)^P ≤ exp (2*P*log L*(m+1)) := by
    rw [← pow_mul, ← pow_mul]
    conv_lhs => rw [← exp_log hL', ← exp_nat_mul]
    refine exp_le_exp.mpr ?_
    push_cast
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ P by positivity) hlog]
  refine (mul_le_mul h2 h3 (by positivity) (exp_pos _).le).trans_eq ?_
  rw [← exp_add]
  ring_nf

private theorem window_factor {L m w t B : ℕ} (hL : 1 ≤ L) {a : ℝ} (ha : 0 ≤ a)
    (hB : (B : ℝ) ≤ a * ((L : ℝ)^m)^2 * (2*w+1)^2) (hw : w ≤ 2*t*(m+1)+4) :
    1+(B : ℝ) ≤ (1+a) * ((L : ℝ)^m)^2 * (81 * ((t : ℝ)+1)^2 * ((m : ℝ)+1)^2) := by
  have hw' : (w : ℝ) ≤ 2*t*(m+1)+4 := by exact_mod_cast hw
  have h1 : (2*(w : ℝ)+1) ≤ 9*((t : ℝ)+1)*((m : ℝ)+1) := by
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) t) (Nat.cast_nonneg (α := ℝ) m),
      Nat.cast_nonneg (α := ℝ) t, Nat.cast_nonneg (α := ℝ) m]
  have h2 : (2*(w : ℝ)+1)^2 ≤ 81 * ((t : ℝ)+1)^2 * ((m : ℝ)+1)^2 := by
    refine (pow_le_pow_left₀ (by positivity) h1 2).trans_eq ?_
    ring
  have hX : (1 : ℝ) ≤ ((L : ℝ)^m)^2 :=
    one_le_pow₀ (one_le_pow₀ (by exact_mod_cast hL))
  have hY : (1 : ℝ) ≤ 81 * ((t : ℝ)+1)^2 * ((m : ℝ)+1)^2 := by
    refine le_trans ?_ h2
    exact one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) w])
  have h3 := hB.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  nlinarith [one_le_mul_of_one_le_of_one_le hX hY]

/-- For a large radius unit the error at depth `m` is at most a geometric term. -/
theorem exists_decay (C c K₁ : ℝ) (P L : ℕ) (hC : 0 < C) (hc : 0 < c) (hK : 0 < K₁)
    (hL : 1 ≤ L) :
    ∃ K : ℝ, 0 < K ∧ ∃ t₀ : ℕ, 1 ≤ t₀ ∧ ∀ t ≥ t₀, exp (-c*t/4) ≤ 1/2 ∧
      ∀ (m w ρ B : ℕ) (β b a : ℝ), 0 ≤ β → 1 ≤ b → 0 ≤ a → β ≤ K₁*b*(1+m) →
        (B : ℝ) ≤ a * ((L : ℝ)^m)^2 * (2*w+1)^2 → w ≤ 2*t*(m+1)+4 → t*(m+1) ≤ ρ →
        C * β^P * (1+(B : ℝ))^P * exp (-c*ρ) ≤ K * b^P * (1+a)^P * exp (-c*t/4)^(m+1) := by
  set E₀ : ℝ := 3*P + 2*P*log L with hE₀
  set M₀ : ℝ := (4/c)^(2*P) * (2*P).factorial * exp (c/4) with hM₀
  refine ⟨C * K₁^P * 81^P * M₀, by positivity,
    max 1 ⌈max (2*E₀/c) (4*log 2/c)⌉₊, le_max_left _ _, fun t ht => ?_⟩
  have htr : max (2*E₀/c) (4*log 2/c) ≤ (t : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans ht)
  have h1 : 2*E₀ ≤ t*c := (div_le_iff₀ hc).mp ((le_max_left _ _).trans htr)
  have h2 : 4*log 2 ≤ t*c := (div_le_iff₀ hc).mp ((le_max_right _ _).trans htr)
  refine ⟨?_, fun m w ρ B β b a hβ hb ha hβb hB hw hρ => ?_⟩
  · have : exp (-c*t/4) ≤ exp (-log 2) := exp_le_exp.mpr (by linarith)
    rwa [exp_neg, exp_log two_pos, inv_eq_one_div] at this
  have hb0 : (0 : ℝ) ≤ b := zero_le_one.trans hb
  have hβ' : β^P ≤ (K₁*b*((m : ℝ)+1))^P := by
    rw [add_comm (m : ℝ)]
    exact pow_le_pow_left₀ hβ hβb _
  have hB' := pow_le_pow_left₀ (by positivity) (window_factor hL ha hB hw) P
  have hexp : exp (-c*ρ) ≤ exp (-c*t*(m+1)) := by
    refine exp_le_exp.mpr ?_
    have : (t : ℝ)*(m+1) ≤ ρ := by exact_mod_cast hρ
    nlinarith [mul_le_mul_of_nonneg_left this hc.le]
  have htail : ((t : ℝ)+1)^(2*P) * exp (E₀*(m+1)) * exp (-c*t*(m+1)) ≤
      M₀ * exp (-c*t/4)^(m+1) := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_exp_quarter hc (2*P) t) (exp_pos _).le) (exp_pos _).le).trans ?_
    rw [← hM₀, ← exp_nat_mul, mul_assoc, mul_assoc, ← exp_add, ← exp_add]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity)
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have htc : (0 : ℝ) ≤ t*c := by positivity
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ m+1 by positivity),
      mul_nonneg htc hm]
  calc C * β^P * (1+(B : ℝ))^P * exp (-c*ρ)
      ≤ C * (K₁*b*((m : ℝ)+1))^P *
          ((1+a) * ((L : ℝ)^m)^2 * (81 * ((t : ℝ)+1)^2 * ((m : ℝ)+1)^2))^P *
          exp (-c*t*(m+1)) := by gcongr
    _ = C * K₁^P * 81^P * b^P * (1+a)^P *
          ((((m : ℝ)+1)^(3*P) * (((L : ℝ)^m)^2)^P) * ((t : ℝ)+1)^(2*P) *
            exp (-c*t*(m+1))) := by
        rw [show 3*P = P + 2*P by omega]
        generalize ((L : ℝ)^m)^2 = z
        generalize (m : ℝ)+1 = u
        generalize (t : ℝ)+1 = v
        simp only [mul_pow, pow_add, pow_mul]
        ring
    _ ≤ C * K₁^P * 81^P * b^P * (1+a)^P *
          (exp (E₀*(m+1)) * ((t : ℝ)+1)^(2*P) * exp (-c*t*(m+1))) := by
        gcongr
        exact depth_le_exp hL P m
    _ ≤ C * K₁^P * 81^P * b^P * (1+a)^P * (M₀ * exp (-c*t/4)^(m+1)) := by
        rw [mul_comm (exp (E₀*(m+1)))]
        exact mul_le_mul_of_nonneg_left htail (by positivity)
    _ = C * K₁^P * 81^P * M₀ * b^P * (1+a)^P * exp (-c*t/4)^(m+1) := by ring

end SigmaModel.CalPosteriorAgreement
