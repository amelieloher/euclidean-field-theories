module

public import Phi44.Defs.S7.Admissible
import Mathlib.Tactic.Positivity

/-! Enlargement of the admissibility size at the first step of shooting,
paper line 2295. -/

namespace Phi44.Proofs

open Finset

private theorem shooting_env_nonneg {N k : ℕ} [NeZero N] (r : ℝ)
    {w : TorusField N} (hw : ∀ x, 0 ≤ w x) (xs : Fin k → TorusSite N) :
    0 ≤ env r w xs :=
  sum_nonneg fun x _ => mul_nonneg (hw x) (Real.exp_pos _).le

private theorem shooting_envGrowth_nonneg {N k : ℕ} [NeZero N] (r : ℝ)
    {w : TorusField N} (hw : ∀ x, 0 ≤ w x) (xs : Fin k → TorusSite N) (z : TorusField N) :
    0 ≤ envGrowth r w xs z :=
  sum_nonneg fun x _ => mul_nonneg (mul_nonneg (hw x) (Real.exp_pos _).le)
    (sum_nonneg fun _ _ => (Real.exp_pos _).le)

/-- Admissibility is monotone in its size, up to the upper bound one in
the definition. The weights and the reference witnesses may be kept. -/
public theorem shooting_admissible_size_mono {b m N : ℕ} [NeZero b] [NeZero N]
    {cst : AdmConstants} {H : TorusField N → ℝ} {a e : ℝ}
    (h : IsAdmissible cst b m N a H) (hae : a ≤ e) (he : e ≤ 1)
    (hΛ : 0 ≤ cst.Λ') (hς : 0 ≤ cst.ς) :
    IsAdmissible cst b m N e H := by
  obtain ⟨ha, hreg, ⟨ν, t, hν, ht, h2, h4, h5⟩, hfields⟩ := h
  have hh (n : ℕ) : a ^ n ≤ e ^ n := pow_le_pow_left₀ ha.1.le hae n
  have hh' : a ^ 2 * √a ≤ e ^ 2 * √e :=
    mul_le_mul (hh 2) (Real.sqrt_le_sqrt hae) (Real.sqrt_nonneg _) (sq_nonneg _)
  have he₂ := (ha.1.trans_le hae).le
  refine ⟨⟨ha.1.trans_le hae, he⟩, hreg, ⟨ν, t, hν, ht, ?_, ?_, ?_⟩, ?_⟩
  · intro x y
    exact (h2 x y).trans (mul_le_mul_of_nonneg_right hae
      (shooting_env_nonneg _ (fun _ => zero_le_one) _))
  · intro xs
    exact (h4 xs).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hh 2) (sq_nonneg _))
      (shooting_env_nonneg _ (fun _ => zero_le_one) _))
  · intro z xs
    exact (h5 z xs).trans (mul_le_mul_of_nonneg_right (hh 3)
      (shooting_envGrowth_nonneg _ (fun _ => zero_le_one) _ _))
  · intro φ
    obtain ⟨w, hw, hcurv, h3, h4', hform, h5'⟩ := hfields φ
    have hw₀ (x : TorusSite N) : 0 ≤ w x := (hw x).1
    have hsqrt (x : TorusSite N) : 0 ≤ √(w x) := Real.sqrt_nonneg _
    refine ⟨w, hw, hcurv, ?_, ?_, ?_, ?_⟩
    · intro xs
      exact (h3 xs).trans (mul_le_mul_of_nonneg_right hae (shooting_env_nonneg _ hsqrt _))
    · intro xs
      exact (h4' xs).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hh 2) hΛ) (shooting_env_nonneg _ hw₀ _))
    · intro f
      refine (hform f).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hh 2) hς) ?_)
      exact sum_nonneg fun x _ => sum_nonneg fun y _ =>
        mul_nonneg (mul_nonneg (hw₀ x) (Real.exp_pos _).le) (by positivity)
    · intro z xs
      obtain ⟨ho, heven⟩ := h5' z xs
      exact ⟨ho.trans (mul_le_mul_of_nonneg_right hh' (shooting_envGrowth_nonneg _ hsqrt _ _)),
        heven.trans (mul_le_mul_of_nonneg_right hh' (shooting_envGrowth_nonneg _ hw₀ _ _))⟩

end Phi44.Proofs
