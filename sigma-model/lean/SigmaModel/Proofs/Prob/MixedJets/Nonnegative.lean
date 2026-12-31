module

public import SigmaModel.Statements.Prob.Calculus
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Nonnegative jets

ProbNonnegativeJet, P2:L2110–2114.
-/

public section

namespace SigmaModel

theorem ProbNonnegativeJet.proof : ProbNonnegativeJet.Stmt := by
  intro a K hK ha h0 h2 t
  have hd : Differentiable ℝ a := ha.differentiable (by simp)
  have hd1 : ContDiff ℝ 1 (deriv a) := by
    have := (contDiff_succ_iff_deriv (n := 1) (f := a)).mp
      (by simpa [one_add_one_eq_two] using ha)
    exact this.2.2
  have hdd : Differentiable ℝ (deriv a) := hd1.differentiable (by simp)
  -- the quadratic upper bound at every point
  have key : ∀ s, a (t + s) ≤ a t + deriv a t * s + K * s ^ 2 / 2 := by
    let g : ℝ → ℝ := fun s => a t + deriv a t * s + K * s ^ 2 / 2 - a (t + s)
    have hg1 : ∀ s, HasDerivAt g (deriv a t + K * s - deriv a (t + s)) s := by
      intro s
      have h1 : HasDerivAt (fun s => a (t + s)) (deriv a (t + s)) s := by
        simpa using (hd (t + s)).hasDerivAt.comp_const_add t s
      have h3 : HasDerivAt (fun s : ℝ => a t + deriv a t * s + K * s ^ 2 / 2)
          (deriv a t + K * s) s := by
        have := (((hasDerivAt_id s).const_mul (deriv a t)).const_add (a t)).add
          ((((hasDerivAt_id s).pow 2).const_mul K).div_const 2)
        refine this.congr_deriv ?_
        simp; ring
      exact h3.sub h1
    let e : ℝ → ℝ := fun s => deriv a t + K * s - deriv a (t + s)
    have he : ∀ s, HasDerivAt e (K - deriv (deriv a) (t + s)) s := by
      intro s
      have h1 : HasDerivAt (fun s => deriv a (t + s)) (deriv (deriv a) (t + s)) s := by
        simpa using (hdd (t + s)).hasDerivAt.comp_const_add t s
      have h3 : HasDerivAt (fun s : ℝ => deriv a t + K * s) K s := by
        simpa using ((hasDerivAt_id s).const_mul K).const_add (deriv a t)
      exact h3.sub h1
    have hmono : Monotone e := monotone_of_deriv_nonneg (fun s => (he s).differentiableAt)
      fun s => by rw [(he s).deriv]; linarith [(abs_le.mp (h2 (t + s))).2]
    have he0 : e 0 = 0 := by simp [e]
    have hg0 : g 0 = 0 := by simp [g]
    have hgd : Differentiable ℝ g := fun s => (hg1 s).differentiableAt
    intro s
    have : 0 ≤ g s := by
      rcases le_total 0 s with hs | hs
      · have := monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ)) hgd.continuous.continuousOn
          hgd.differentiableOn (fun x hx => by
            rw [(hg1 x).deriv]; rw [interior_Ici] at hx
            have := hmono hx.le; rw [he0] at this; exact this)
        simpa [hg0] using this (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hs) hs
      · have := antitoneOn_of_deriv_nonpos (convex_Iic (0 : ℝ)) hgd.continuous.continuousOn
          hgd.differentiableOn (fun x hx => by
            rw [(hg1 x).deriv]; rw [interior_Iic] at hx
            have := hmono hx.le; rw [he0] at this; exact this)
        simpa [hg0] using this (Set.mem_Iic.mpr hs) (Set.mem_Iic.mpr le_rfl) hs
    simp only [g] at this; linarith
  rw [sq_abs]
  by_contra hcon
  push Not at hcon
  have h3 : ∀ s, 0 ≤ a t + deriv a t * s + K * s ^ 2 / 2 := fun s => (h0 _).trans (key s)
  rcases hK.eq_or_lt with hK0 | hK0
  · have hne : deriv a t ≠ 0 := by rintro h; simp [h, ← hK0] at hcon
    have := h3 (-(a t + 1) / deriv a t)
    rw [← hK0, mul_div_cancel₀ _ hne] at this; linarith
  · have := h3 (-deriv a t / K)
    have e1 : a t + deriv a t * (-deriv a t / K) + K * (-deriv a t / K) ^ 2 / 2 =
        (2 * K * a t - deriv a t ^ 2) / (2 * K) := by field_simp; ring
    rw [e1] at this
    have h6 : (0:ℝ) < 2 * K := by positivity
    have h5 := mul_nonneg this h6.le
    rw [div_mul_cancel₀ _ h6.ne'] at h5
    linarith

end SigmaModel
