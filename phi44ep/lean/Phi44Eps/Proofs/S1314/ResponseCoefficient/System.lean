module

public import Phi44Eps.Proofs.S8.Response.Barrier
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.MeanValue

/-!
# The equations of the proof of Proposition 14.1, for real functions

Paper `paper/phi44eps.tex`, lines 5075–5137. The momentum `p` is fixed, `P = |p|`. `WaveSystem` collects the equations (e.therm.fourier), (e.therm.da) and the inputs (e.therm.masses), (e.therm.moments):
`X = χ`, `Y = χ' = θχ`, `V = u`, `G = Ĝ(p)`, `H = Ĝ'(p)`, `a = a(p)`, `b = a'(p)`, `q = α d`, `q k = Q̂(p)`, and `s`, `s'`, `t'` are the terms with one more pair of points.

The error `(r/S)^{3/2}` of (e.therm.step1) is replaced by the larger `r/S`, which is enough for (e.therm.step2).
-/

public section

open Set

namespace Phi44Eps.Proofs.ResponseWave

open InsertionResponse

/-- A bound of `|f|` by a barrier `h`, if `S ∂_S f = c f + E` and `|E| + c h < S ∂_S h`. -/
theorem abs_le_barrier {f h h' c E : ℝ → ℝ} {r R : ℝ} (hr : 0 < r) (hf : ∀ S ∈ Icc r R, HasDerivAt f (S⁻¹ * (c S * f S + E S)) S)
    (hh : ∀ S ∈ Icc r R, HasDerivAt h (S⁻¹ * h' S) S) (h0 : |f r| ≤ h r) (hb : ∀ S ∈ Icc r R, |E S| + c S * h S < h' S) : ∀ S ∈ Icc r R, |f S| ≤ h S := by
  have key (f E : ℝ → ℝ) (hf : ∀ S ∈ Icc r R, HasDerivAt f (S⁻¹ * (c S * f S + E S)) S) (h0 : f r ≤ h r) (hb : ∀ S ∈ Icc r R, E S + c S * h S < h' S) :
      ∀ S ∈ Icc r R, f S ≤ h S := fun S hS => by
    refine image_le_of_deriv_right_lt_deriv_boundary' (f' := fun S => S⁻¹ * (c S * f S + E S)) (B := h) (B' := fun S => S⁻¹ * h' S)
      (fun t ht => (hf t ht).continuousAt.continuousWithinAt) (fun t ht => (hf t (Ico_subset_Icc_self ht)).hasDerivWithinAt) h0
      (fun t ht => (hh t ht).continuousAt.continuousWithinAt) (fun t ht => (hh t (Ico_subset_Icc_self ht)).hasDerivWithinAt) (fun t ht he => ?_) hS
    have h1 := hb t (Ico_subset_Icc_self ht)
    rw [he]
    exact mul_lt_mul_of_pos_left (by linarith) (inv_pos.2 (hr.trans_le ht.1))
  intro S hS
  refine abs_le'.2 ⟨key f E hf ((le_abs_self _).trans h0) (fun S hS => ?_) S hS,
    key (fun S => -f S) (fun S => -E S) (fun S hS => (hf S hS).neg.congr_deriv (by ring)) ((neg_le_abs _).trans h0) (fun S hS => ?_) S hS⟩
  · linarith [hb S hS, le_abs_self (E S)]
  · linarith [hb S hS, neg_le_abs (E S)]

/-- The equations and the inputs on `[r,R]`, for one momentum `p` with `|p| = P`. -/
structure WaveSystem (X Y V G H a b q k ρ σ ι g γ s s' t' : ℝ → ℝ) (r R P B : ℝ) : Prop where
  hr : 0 < r
  hP : 0 ≤ P
  hB : 1 ≤ B
  pos : ∀ S ∈ Icc r R, 0 < X S ∧ 0 < Y S ∧ 0 < V S ∧ 0 < g S ∧ 0 < q S
  mass : ∀ S ∈ Icc r R, 4 / 3 ≤ q S * X S ∧ q S * X S ≤ 17 / 10
  loops : ∀ S ∈ Icc r R, 0 ≤ ρ S ∧ 0 ≤ σ S ∧ σ S ≤ 1 / 100 ∧ 0 ≤ ι S ∧ ι S ≤ 1 / 4
  small : ∀ S ∈ Icc r R, ρ S ≤ B * g S ∧ σ S ≤ B * g S ∧ ι S ≤ B * g S
  rate : ∀ S ∈ Icc r R, |γ S| ≤ 1 / 8
  symbol : ∀ S ∈ Icc r R, |k S| ≤ 1 ∧ |k S| * (S * P) ^ 2 ≤ B
  dX : ∀ S ∈ Icc r R, LogD X (q S * X S - ρ S) S
  dY : ∀ S ∈ Icc r R, LogD Y (2 * (q S * X S) - ι S) S
  dV : ∀ S ∈ Icc r R, LogD V (4 * (q S * X S) - σ S) S
  dg : ∀ S ∈ Icc r R, LogD g (γ S) S
  dG : ∀ S ∈ Icc r R, HasDerivAt G (S⁻¹ * (q S * k S * G S ^ 2 - 1 / 2 * s S)) S
  dH : ∀ S ∈ Icc r R, HasDerivAt H (S⁻¹ * (2 * (q S * k S * G S * H S) - 1 / 2 * s' S)) S
  db : ∀ S ∈ Icc r R, HasDerivAt b (S⁻¹ * (2 * (q S * X S + q S * k S * G S) * b S + 2 * (q S * Y S + q S * k S * H S) * a S - 1 / 2 * t' S)) S
  bG : ∀ S ∈ Icc r R, |G S| ≤ X S ∧ |G S - X S| ≤ B * (S * P) ^ 2 * X S
  bH : ∀ S ∈ Icc r R, |H S| ≤ Y S ∧ |H S - Y S| ≤ B * (S * P) ^ 2 * Y S
  bs : ∀ S ∈ Icc r R, |s S| ≤ 2 * ρ S * X S ∧ |s S - 2 * ρ S * X S| ≤ B * (S * P) ^ 2 * (g S * X S)
  bs' : ∀ S ∈ Icc r R, |s' S - 2 * ι S * Y S| ≤ B * (S * P) ^ 2 * (g S * Y S)
  bt' : ∀ S ∈ Icc r R, |t' S| ≤ B * g S * (Y S * V S / X S)
  bb : ∀ S ∈ Icc r R, |b S| ≤ 8 * (Y S * V S / X S)
  ba : ∀ S ∈ Icc r R, |a S - V S * (G S / X S) ^ 2| ≤ B * (S * P) * (g S * V S)

end Phi44Eps.Proofs.ResponseWave
