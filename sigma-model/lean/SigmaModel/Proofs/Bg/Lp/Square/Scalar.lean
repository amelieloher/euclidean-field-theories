module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Scalar calculus for the squared `L^p` estimate

The uniform second derivative bound used at L4224–L4226 and L5012 gives a quadratic remainder.
-/

public section

open Filter Set
open scoped Topology

namespace SigmaModel.Bg.LpSquare

private theorem quadratic_remainder {f g k : ℝ → ℝ} {C : ℝ}
    (hf : ∀ t, HasDerivAt f (g t) t) (hg : ∀ t, HasDerivAt g (k t) t)
    (hk : ∀ t, k t ≤ 2 * C) : f 1 ≤ f 0 + g 0 + C := by
  have hsub (t : ℝ) :
      HasDerivAt (fun s => g s - 2 * C * s) (k t - 2 * C) t := by
    convert (hg t).sub ((hasDerivAt_id t).const_mul (2 * C)) using 1
    · rfl
    · simp
  have hanti : Antitone (fun s => g s - 2 * C * s) :=
    antitone_of_deriv_nonpos (fun t => (hsub t).differentiableAt)
      (fun t => by rw [(hsub t).deriv]; exact sub_nonpos.mpr (hk t))
  have hquad (t : ℝ) :
      HasDerivAt (fun s => f s - C * s ^ 2) (g t - 2 * C * t) t := by
    convert (hf t).sub (((hasDerivAt_id t).pow 2).const_mul C) using 1
    · rfl
    · simp
      ring
  have hcont : Continuous (fun s => f s - C * s ^ 2) :=
    continuous_iff_continuousAt.2 fun t => (hquad t).continuousAt
  obtain ⟨t, ht, heq⟩ := exists_hasDerivAt_eq_slope _ _ zero_lt_one hcont.continuousOn
    (fun s _ => hquad s)
  have hg' := hanti ht.1.le
  change g t - 2 * C * t ≤ g 0 - 2 * C * 0 at hg'
  simp at heq
  linarith

private theorem regularized_second_derivative_le {p z b d C : ℝ} (hp : 2 ≤ p)
    (hz : 0 < z) (hd : d ≤ z ^ (1 - 2 / p) * C) :
    2 * (p * b * (2 / p - 1) * z ^ (2 / p - 1 - 1) * b + z ^ (2 / p - 1) * d) ≤
      2 * C := by
  have hp0 : 0 < p := by linarith
  have hr : 2 / p - 1 ≤ 0 := sub_nonpos.mpr ((div_le_iff₀ hp0).2 (by simpa using hp))
  have hfirst : p * b * (2 / p - 1) * z ^ (2 / p - 1 - 1) * b ≤ 0 := by
    rw [show p * b * (2 / p - 1) * z ^ (2 / p - 1 - 1) * b =
      (2 / p - 1) * (p * z ^ (2 / p - 1 - 1) * b ^ 2) by ring]
    exact mul_nonpos_of_nonpos_of_nonneg hr (by positivity)
  have hsecond : z ^ (2 / p - 1) * d ≤ C := by
    calc
      z ^ (2 / p - 1) * d ≤ z ^ (2 / p - 1) * (z ^ (1 - 2 / p) * C) :=
        mul_le_mul_of_nonneg_left hd (by positivity)
      _ = C := by
        rw [← mul_assoc, ← Real.rpow_add hz, sub_add_sub_cancel, sub_self, Real.rpow_zero, one_mul]
  linarith

private theorem regularized_tangent {A B D : ℝ → ℝ} {p C ε : ℝ}
    (hp : 2 ≤ p) (hC : 0 ≤ C) (hε : 0 < ε) (hA0 : ∀ t, 0 ≤ A t)
    (hA : ∀ t, HasDerivAt A (p * B t) t) (hB : ∀ t, HasDerivAt B (D t) t)
    (hD : ∀ t, D t ≤ A t ^ (1 - 2 / p) * C) :
    (A 1 + ε) ^ (2 / p) ≤ (A 0 + ε) ^ (2 / p) +
      2 * (A 0 + ε) ^ (2 / p - 1) * B 0 + C := by
  have hp0 : 0 < p := by linarith
  have hz (t : ℝ) : 0 < A t + ε := add_pos_of_nonneg_of_pos (hA0 t) hε
  have hpow (t r : ℝ) :
      HasDerivAt (fun s => (A s + ε) ^ r) (p * B t * r * (A t + ε) ^ (r - 1)) t :=
    ((hA t).add_const ε).rpow_const (Or.inl (hz t).ne')
  refine quadratic_remainder (f := fun t => (A t + ε) ^ (2 / p)) (C := C)
    (g := fun t => 2 * (A t + ε) ^ (2 / p - 1) * B t)
    (k := fun t => 2 * (p * B t * (2 / p - 1) * (A t + ε) ^ (2 / p - 1 - 1) * B t +
      (A t + ε) ^ (2 / p - 1) * D t)) ?_ ?_ ?_
  · intro t
    convert hpow t (2 / p) using 1
    field_simp
  · intro t
    convert ((hpow t (2 / p - 1)).mul (hB t)).const_mul 2 using 1
    · ext s
      simp only [Pi.mul_apply]
      ring
  · intro t
    refine regularized_second_derivative_le hp (hz t) ((hD t).trans ?_)
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (hA0 t) (le_add_of_nonneg_right hε.le)
        (sub_nonneg.mpr ((div_le_iff₀ hp0).2 (by simpa using hp)))) hC

theorem moment_power_tangent {A B D : ℝ → ℝ} {p C : ℝ}
    (hp : 2 ≤ p) (hC : 0 ≤ C) (hA0 : ∀ t, 0 ≤ A t) (hpos : 0 < A 0)
    (hA : ∀ t, HasDerivAt A (p * B t) t) (hB : ∀ t, HasDerivAt B (D t) t)
    (hD : ∀ t, D t ≤ A t ^ (1 - 2 / p) * C) :
    A 1 ^ (2 / p) ≤ A 0 ^ (2 / p) + 2 * A 0 ^ (2 / p - 1) * B 0 + C := by
  have hnonneg : 0 ≤ 2 / p := by positivity
  have hcont (a r : ℝ) (h : a ≠ 0 ∨ 0 ≤ r) :
      ContinuousAt (fun ε : ℝ => (a + ε) ^ r) 0 :=
    (continuousAt_const.add continuousAt_id).rpow_const (by simpa using h)
  have hl := hcont (A 1) (2 / p) (Or.inr hnonneg)
  have hr₀ := hcont (A 0) (2 / p) (Or.inr hnonneg)
  have hr₁ := hcont (A 0) (2 / p - 1) (Or.inl hpos.ne')
  have hr : ContinuousAt (fun ε : ℝ => (A 0 + ε) ^ (2 / p) +
      2 * (A 0 + ε) ^ (2 / p - 1) * B 0 + C) 0 :=
    (hr₀.add ((continuousAt_const.mul hr₁).mul continuousAt_const)).add continuousAt_const
  have h := le_of_tendsto_of_tendsto
    (hl.continuousWithinAt (s := Ioi 0)) (hr.continuousWithinAt (s := Ioi 0))
    (Eventually.mono self_mem_nhdsWithin
      fun ε hε => regularized_tangent hp hC hε hA0 hA hB hD)
  simpa only [add_zero] using h

end SigmaModel.Bg.LpSquare
