module

public import SigmaModel.Proofs.Tilt.Positive.Geometry
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Choice of the Taylor and geometric error budgets (P2:L5370–5379)
-/

public section

open Filter
open scoped Topology

namespace SigmaModel.TiltPositive

theorem choose_taylor_parameter (m : ℕ) {C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ C*t^(m+1) ≤ t^m/(m.factorial : ℝ)*δ/8 := by
  let d := 8*(m.factorial : ℝ)*(C+1)
  have hd : 0 < d := by dsimp [d]; positivity
  let t := min 1 (δ/d)
  have ht : 0 < t := lt_min zero_lt_one (div_pos hδ hd)
  refine ⟨t, ht, min_le_left _ _, ?_⟩
  have hc : t*d ≤ δ := (le_div_iff₀ hd).mp (min_le_right _ _)
  have hfac : (0 : ℝ) < m.factorial := by positivity
  have he : 8*(m.factorial : ℝ)*(C*t) ≤ δ := by
    dsimp [d] at hc
    nlinarith [mul_nonneg (show 0 ≤ (8 : ℝ)*m.factorial by positivity) ht.le]
  have he' : C*t ≤ δ/(8*(m.factorial : ℝ)) :=
    (le_div_iff₀ (by positivity)).mpr (by linarith only [he])
  rw [pow_succ]
  calc
    C * (t^m*t) = t^m*(C*t) := by ring
    _ ≤ t^m*(δ/(8*(m.factorial : ℝ))) := mul_le_mul_of_nonneg_left he' (by positivity)
    _ = _ := by ring

theorem eventual_rectangle_errors (U u L l P p : ℝ) (hu : 0 < u) (hl : 0 < l) (hp : 0 < p)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ b₀ : ℕ, 100 ≤ b₀ ∧ ∀ b ≥ b₀,
      U*Real.exp (-u*Real.sqrt b) + L*Real.exp (-l*Real.sqrt b) +
        P*(b : ℝ)^2*Real.exp (-p*Real.sqrt b) ≤ ε := by
  have h (x : ℝ) (hx : 0 < x) :
      Tendsto (fun y : ℝ => Real.exp (-x*y)) atTop (𝓝 0) := by
    simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 x hx
  have hs : Tendsto (fun b : ℕ => Real.sqrt (b : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have h₁ := ((h u hu).comp hs).const_mul U
  have h₂ := ((h l hl).comp hs).const_mul L
  have h₃ := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 4 p hp).comp hs).const_mul P
  have h₃' : Tendsto (fun b : ℕ => P*(b : ℝ)^2*Real.exp (-p*Real.sqrt b)) atTop (𝓝 0) := by
    have he (b : ℕ) : Real.sqrt b ^ (4 : ℝ) = (b : ℝ)^2 := by
      rw [show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast]
      calc
        Real.sqrt b ^ 4 = (Real.sqrt b ^ 2) ^ 2 := by ring
        _ = _ := by rw [Real.sq_sqrt (by positivity)]
    simpa only [Function.comp_def, he, mul_assoc, mul_zero] using h₃
  have hlim := h₁.add h₂ |>.add h₃'
  have hlim' : Tendsto (fun b : ℕ =>
      U*Real.exp (-u*Real.sqrt b) + L*Real.exp (-l*Real.sqrt b) +
        P*(b : ℝ)^2*Real.exp (-p*Real.sqrt b)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero, add_zero] using hlim
  obtain ⟨b₀, h₀⟩ := eventually_atTop.mp (hlim'.eventually_le_const hε)
  exact ⟨max b₀ 100, le_max_right _ _, fun b hb => h₀ b ((le_max_left _ _).trans hb)⟩

theorem entropy_allowance {h b : ℕ} (hb : 0 < b) (hbh : b ≤ h)
    {κ ε e : ℝ} (hκ : 0 ≤ κ) (he : e ≤ ε * (h : ℝ)^2) (hε : ε ≤ κ/(4*(b : ℝ)^2)) :
    e ≤ (Fintype.card (Tilt.Tile h b) : ℝ)*κ := by
  have hcast : (h : ℝ)^2 ≤ 4*(b : ℝ)^2*Fintype.card (Tilt.Tile h b) := by
    exact_mod_cast square_side_div_bound hb hbh
  have hb' : (0 : ℝ) < 4*(b : ℝ)^2 := by positivity
  calc
    _ ≤ κ/(4*(b : ℝ)^2)*(h : ℝ)^2 := he.trans (mul_le_mul_of_nonneg_right hε (by positivity))
    _ ≤ κ/(4*(b : ℝ)^2)*(4*(b : ℝ)^2*Fintype.card (Tilt.Tile h b)) :=
      mul_le_mul_of_nonneg_left hcast (div_nonneg hκ hb'.le)
    _ = _ := by field_simp

end SigmaModel.TiltPositive
