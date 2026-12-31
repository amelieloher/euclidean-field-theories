module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! One-sided Taylor bound for CompactInitialFlowTests, P2:L1594–1598. -/

public section

namespace SigmaModel.CompactInitialFlowTests

open Set

/-- An upper bound on the second derivative gives a quadratic upper bound
with the first derivative at the left endpoint. -/
theorem quadratic_upper_of_deriv2_le {f : ℝ → ℝ} {a b c : ℝ}
    (hf : ∀ x ∈ Icc a b, DifferentiableAt ℝ f x)
    (hf' : ∀ x ∈ Icc a b, DifferentiableAt ℝ (deriv f) x)
    (hc : ∀ x ∈ interior (Icc a b), deriv (deriv f) x ≤ c)
    {t : ℝ} (ht : t ∈ Icc a b) :
    f t - f a ≤ deriv f a * (t - a) + c / 2 * (t - a)^2 := by
  have hab := ht.1.trans ht.2
  have ha : a ∈ Icc a b := left_mem_Icc.mpr hab
  let g := fun x => deriv f x - c * (x - a)
  have hg (x : ℝ) (hx : x ∈ Icc a b) :
      HasDerivAt g (deriv (deriv f) x - c) x := by
    simpa only [g, mul_one, id_eq] using
      (hf' x hx).hasDerivAt.fun_sub (((hasDerivAt_id x).sub_const a).const_mul c)
  have hanti : AntitoneOn g (Icc a b) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun x hx => (hg x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hg x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    rw [(hg x (interior_subset hx)).deriv]
    exact sub_nonpos.mpr (hc x hx)
  let F := fun x => f x - deriv f a * (x - a) - c / 2 * (x - a)^2
  have hF (x : ℝ) (hx : x ∈ Icc a b) :
      HasDerivAt F (g x - deriv f a) x := by
    have hlin := (((hasDerivAt_id x).sub_const a).const_mul (deriv f a))
    have hquad := ((((hasDerivAt_id x).sub_const a).pow 2).const_mul (c / 2))
    have h := ((hf x hx).hasDerivAt.fun_sub hlin).fun_sub hquad
    have he : deriv f x - deriv f a * 1 - (c / 2 * (2 * (x - a)^1 * 1)) =
        g x - deriv f a := by simp only [g, pow_one]; ring
    simpa only [F, Pi.pow_apply, id_eq, Nat.cast_ofNat, show 2 - 1 = 1 by decide, he] using h
  have hFanti : AntitoneOn F (Icc a b) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun x hx => (hF x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hF x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    rw [(hF x (interior_subset hx)).deriv]
    have hx' : x ∈ Icc a b := interior_subset hx
    exact sub_nonpos.mpr (by simpa [g] using hanti ha hx' hx'.1)
  have h := hFanti ha ht ht.1
  dsimp only [F] at h
  simp only [sub_self, mul_zero, zero_pow (by decide : 2 ≠ 0), sub_zero] at h
  linarith

end SigmaModel.CompactInitialFlowTests
