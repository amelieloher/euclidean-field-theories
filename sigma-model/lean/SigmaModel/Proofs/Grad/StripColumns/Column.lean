module

public import SigmaModel.Proofs.Grad.StripColumns.Geometry
public import SigmaModel.Proofs.Grad.StripColumns.Paths

/-!
# The column of a cut grid against the aligned reference column (P2:L3258–3264)
The column `P_{xZ}` of the cut grid differs from the reference column placed at the block `Y` by
`C L^(-1/2) ψ'(Y) (1+r)² e^{a r/L} e^{-a |[x]-Z|/2}`, where `r = |Y - Z|`.
-/

public section

namespace SigmaModel.GradStripColumns

open Compact SigmaModel.Pred SigmaModel.Stiff SigmaModel.Grad

/-- The data of the two columns: prediction bounds on both grids and their comparison. -/
structure Columns (g gb : Grid) (φ : ℝ → ℝ) (C Cb : Lattice → Lattice → ℝ)
    (α a B Bp : ℝ) : Prop where
  legal : g.Legal
  legalb : gb.Legal
  side : gb.L = g.L
  equal : gb.remainder = 0
  alpha_pos : 0 < α
  a_pos : 0 < a
  B_pos : 0 < B
  Bp_pos : 0 < Bp
  pred : PlanePredictionBound g φ C a B
  predb : PlanePredictionBound gb φ Cb a B
  cmp : PredictionComparison g gb φ C Cb α a Bp

/-- The constant of the column estimate. -/
@[expose] noncomputable def columnConst (α a B Bp : ℝ) : ℝ :=
  Bp * (1 + 1 / α) + 2 * B * Real.exp (4 * a)

namespace Columns

variable {g gb : Grid} {φ : ℝ → ℝ} {C Cb : Lattice → Lattice → ℝ} {α a B Bp : ℝ}

theorem const_nonneg (h : Columns g gb φ C Cb α a B Bp) : 0 ≤ columnConst α a B Bp := by
  have := h.alpha_pos
  have := h.Bp_pos
  have := h.B_pos
  unfold columnConst
  positivity

theorem column_le (h : Columns g gb φ C Cb α a B Bp) (x Z : Lattice) :
    |g.liftP φ C x Z| ≤ B * Real.exp (-a * stepNorm (g.liftIndex x - Z)) := by
  refine le_trans (le_add_of_nonneg_right ?_) (h.pred x Z 0)
  positivity

theorem columnb_le (h : Columns g gb φ C Cb α a B Bp) (x Z : Lattice) :
    |gb.liftP φ Cb x Z| ≤ B * Real.exp (-a * stepNorm (gb.liftIndex x - Z)) := by
  refine le_trans (le_add_of_nonneg_right ?_) (h.predb x Z 0)
  positivity

/-- The unit differences of the reference column gain `1/L`. -/
private theorem step_le (h : Columns g gb φ C Cb α a B Bp) (x Z : Lattice) (μ : Fin 2) :
    |gb.liftP φ Cb (x + unitStep μ) Z - gb.liftP φ Cb x Z| ≤
      B / g.L * Real.exp (-a * stepNorm (gb.liftIndex x - Z)) := by
  have hL : (0 : ℝ) < g.L := by
    exact_mod_cast (show 0 < g.L by have := h.legal.2.1; omega)
  have h1 := (le_add_of_nonneg_left (abs_nonneg _)).trans (h.predb x Z μ)
  rw [h.side] at h1
  rw [div_mul_eq_mul_div, le_div_iff₀ hL, mul_comm]
  exact h1

/-- The aligned error of the comparison. -/
private theorem aligned_le (h : Columns g gb φ C Cb α a B Bp) (x Z : Lattice) :
    |g.liftP φ C x Z - gb.liftP φ Cb (x - shift g Z) Z| ≤
      Bp * (1 + 1 / α) * (Real.sqrt g.L)⁻¹ * gradCutWeight g.coarse Z *
        Real.exp (-a * stepNorm (g.liftIndex x - Z)) := by
  have hL1 : 1 ≤ g.L := by have := h.legal.2.1; omega
  have hL : (0 : ℝ) < g.L := by exact_mod_cast hL1
  have hBp := h.Bp_pos
  have he : x - shift g Z = x - blockStart g Z + g.L • Z := by
    unfold shift
    abel
  have h1 := h.cmp x Z
  change |g.liftP φ C x Z - gb.liftP φ Cb (x - blockStart g Z + g.L • Z) Z| ≤ _ at h1
  rw [← he, sub_eq_add_neg (-α * _ / _), Real.exp_add, ← neg_mul] at h1
  refine h1.trans ?_
  have h2 := exp_le_cutWeight h.alpha_pos hL1 g.coarse Z
  have hs : Real.sqrt g.L * Real.sqrt g.L = g.L := Real.mul_self_sqrt hL.le
  have hs0 : 0 < Real.sqrt g.L := Real.sqrt_pos.mpr hL
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le)
    (by positivity)).trans_eq ?_
  have h3 : Bp / (g.L : ℝ) * Real.sqrt g.L = Bp * (Real.sqrt g.L)⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq₀ hs0.ne', mul_assoc, hs, div_mul_cancel₀ _ hL.ne']
  linear_combination (1 + 1 / α) * gradCutWeight g.coarse Z *
    Real.exp (-a * stepNorm (g.liftIndex x - Z)) * h3

/-- The reference column under a change of the placement from `Z` to `Y`. -/
private theorem moved_le (h : Columns g gb φ C Cb α a B Bp) (x Y Z : Lattice)
    (hne : shift g Y ≠ shift g Z) :
    |gb.liftP φ Cb (x - shift g Z) Z - gb.liftP φ Cb (x - shift g Y) Z| ≤
      2 * B * Real.exp (4 * a) * (Real.sqrt g.L)⁻¹ * gradCutWeight g.coarse Y *
        (1 + stepNorm (Y - Z)) ^ 2 * Real.exp (a * stepNorm (Y - Z) / g.L) *
        Real.exp (-(a / 2) * stepNorm (g.liftIndex x - Z)) := by
  set r := stepNorm (Y - Z) with hr
  have hL1 : 1 ≤ g.L := by have := h.legal.2.1; omega
  have hL : (0 : ℝ) < g.L := by exact_mod_cast hL1
  have hB := h.B_pos
  have ha := h.a_pos
  set x₀ := x - shift g Z with hx₀
  set x₁ := x - shift g Y with hx₁
  have hd : x₁ - x₀ = shift g Z - shift g Y := by
    rw [hx₀, hx₁]
    abel
  have hN : stepNorm (x₁ - x₀) ≤ r := by
    rw [hd]
    exact stepNorm_shift_sub_le h.legal Y Z
  set m := stepNorm (gb.liftIndex x₀ - Z) with hm
  set M := B / g.L * (Real.exp (a * (r / g.L + 2)) * Real.exp (-a * m)) with hM
  have hstep (w : Lattice) (hw : stepNorm (w - x₀) ≤ r) (μ : Fin 2) :
      |gb.liftP φ Cb (w + unitStep μ) Z - gb.liftP φ Cb w Z| ≤ M := by
    refine (h.step_le w Z μ).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [← Real.exp_add, Real.exp_le_exp]
    have h1 := index_dist_le h.legalb x₀ w
    have h2 : stepNorm (x₀ - w) = stepNorm (w - x₀) := by
      rw [← neg_sub, ObsLoads.stepNorm_neg]
    rw [h2, h.side] at h1
    have h3 : (stepNorm (w - x₀) : ℝ) / g.L ≤ r / g.L :=
      div_le_div_of_nonneg_right (by exact_mod_cast hw) hL.le
    have h4 : m ≤ stepNorm (gb.liftIndex x₀ - gb.liftIndex w) +
        stepNorm (gb.liftIndex w - Z) := by
      simp only [hm, stepNorm, Pi.sub_apply]
      omega
    have h5 : (m : ℝ) ≤ stepNorm (gb.liftIndex x₀ - gb.liftIndex w) +
        stepNorm (gb.liftIndex w - Z) := by exact_mod_cast h4
    have h6 : (m : ℝ) - (r / g.L + 2) ≤ stepNorm (gb.liftIndex w - Z) := by linarith
    have h7 := mul_le_mul_of_nonneg_left h6 ha.le
    linarith
  have hpath := abs_sub_le_of_steps (fun w => gb.liftP φ Cb w Z) x₀ r M hstep x₁ hN
  have hM0 : 0 ≤ M := by positivity
  have h1 : |gb.liftP φ Cb x₁ Z - gb.liftP φ Cb x₀ Z| ≤ M * r :=
    hpath.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hN) hM0)
  have h2 : Real.exp (-a * m) ≤
      Real.exp (2 * a) * Real.exp (-(a / 2) * stepNorm (g.liftIndex x - Z)) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    have h3 := index_shift_le h.legal h.legalb h.side h.equal x Z
    have h4 : (stepNorm (g.liftIndex x - Z) : ℝ) ≤ 2 * m + 4 := by exact_mod_cast h3
    nlinarith [mul_le_mul_of_nonneg_left h4 ha.le]
  have h3 : 1 ≤ Real.sqrt (2 * g.L * (1 + r)) * gradCutWeight g.coarse Y :=
    one_le_cutWeight hL1 Y (cutDistance_of_shift_ne h.legal hne)
  have h4 : Real.sqrt (2 * g.L * (1 + r)) ≤ 2 * Real.sqrt g.L * Real.sqrt (1 + r) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num)]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
      (Real.sqrt_nonneg _)
    rw [Real.sqrt_le_iff]
    norm_num
  have h5 : (r : ℝ) * Real.sqrt (1 + r) ≤ (1 + r) ^ 2 := by
    have h6 : Real.sqrt (1 + r) ≤ 1 + r := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, le_self_pow₀ ?_ two_ne_zero⟩
      exact le_add_of_nonneg_right (Nat.cast_nonneg _)
    rw [pow_two]
    exact mul_le_mul (by linarith) h6 (Real.sqrt_nonneg _) (by positivity)
  have hψ := cutWeight_pos g.coarse Y
  have hs0 : 0 < Real.sqrt g.L := Real.sqrt_pos.mpr hL
  have hs : (g.L : ℝ)⁻¹ * Real.sqrt g.L = (Real.sqrt g.L)⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [mul_assoc, Real.mul_self_sqrt hL.le, inv_mul_cancel₀ hL.ne']
  have h6 : (r : ℝ) * (g.L : ℝ)⁻¹ ≤
      2 * (Real.sqrt g.L)⁻¹ * gradCutWeight g.coarse Y * (1 + r) ^ 2 := by
    calc (r : ℝ) * (g.L : ℝ)⁻¹
        ≤ r * (g.L : ℝ)⁻¹ * (2 * Real.sqrt g.L * Real.sqrt (1 + r) *
            gradCutWeight g.coarse Y) :=
          le_mul_of_one_le_right (by positivity)
            (h3.trans (mul_le_mul_of_nonneg_right h4 hψ.le))
      _ = 2 * ((g.L : ℝ)⁻¹ * Real.sqrt g.L) * gradCutWeight g.coarse Y *
            (r * Real.sqrt (1 + r)) := by ring
      _ ≤ _ := by
          rw [hs]
          exact mul_le_mul_of_nonneg_left h5 (by positivity)
  have he : Real.exp (a * (r / g.L + 2)) * Real.exp (2 * a) =
      Real.exp (4 * a) * Real.exp (a * r / g.L) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [abs_sub_comm]
  refine h1.trans ?_
  calc M * r
      = B * ((r : ℝ) * (g.L : ℝ)⁻¹) * Real.exp (a * (r / g.L + 2)) * Real.exp (-a * m) := by
        rw [hM]
        ring
    _ ≤ B * (2 * (Real.sqrt g.L)⁻¹ * gradCutWeight g.coarse Y * (1 + r) ^ 2) *
          Real.exp (a * (r / g.L + 2)) *
          (Real.exp (2 * a) * Real.exp (-(a / 2) * stepNorm (g.liftIndex x - Z))) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h6 hB.le)
          (Real.exp_pos _).le) h2 (Real.exp_pos _).le ?_
        positivity
    _ = _ := by
        linear_combination (2 * B * (Real.sqrt g.L)⁻¹ * gradCutWeight g.coarse Y *
          (1 + (r : ℝ)) ^ 2 * Real.exp (-(a / 2) * stepNorm (g.liftIndex x - Z))) * he

/-- The column `Z` against the reference column placed at the block `Y`. P2:L3262–3264. -/
theorem shifted_le (h : Columns g gb φ C Cb α a B Bp) (x Y Z : Lattice) :
    |g.liftP φ C x Z - gb.liftP φ Cb (x - shift g Y) Z| ≤
      columnConst α a B Bp * (Real.sqrt g.L)⁻¹ * gradCutWeight g.coarse Y *
        (1 + stepNorm (Y - Z)) ^ 2 * Real.exp (a * stepNorm (Y - Z) / g.L) *
        Real.exp (-(a / 2) * stepNorm (g.liftIndex x - Z)) := by
  set r := stepNorm (Y - Z) with hr
  have hα := h.alpha_pos
  have ha := h.a_pos
  have hBp := h.Bp_pos
  have hB := h.B_pos
  have hψ := cutWeight_pos g.coarse Y
  set T := (Real.sqrt g.L)⁻¹ * gradCutWeight g.coarse Y * (1 + (r : ℝ)) ^ 2 *
    Real.exp (a * r / g.L) * Real.exp (-(a / 2) * stepNorm (g.liftIndex x - Z)) with hT
  have hT0 : 0 ≤ T := by positivity
  have haligned : |g.liftP φ C x Z - gb.liftP φ Cb (x - shift g Z) Z| ≤
      Bp * (1 + 1 / α) * T := by
    refine (h.aligned_le x Z).trans ?_
    have h1 := cutWeight_shift g.coarse Y Z
    have h2 : Real.sqrt (1 + r) ≤ (1 + (r : ℝ)) ^ 2 := by
      have h3 : (1 : ℝ) ≤ 1 + r := le_add_of_nonneg_right (Nat.cast_nonneg _)
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      rw [← pow_mul]
      exact le_self_pow₀ h3 (by norm_num)
    have h3 : gradCutWeight g.coarse Z ≤ (1 + (r : ℝ)) ^ 2 * gradCutWeight g.coarse Y *
        Real.exp (a * r / g.L) := by
      refine (h1.trans (mul_le_mul_of_nonneg_right h2 hψ.le)).trans
        (le_mul_of_one_le_right (by positivity) (Real.one_le_exp ?_))
      positivity
    have h4 : Real.exp (-a * stepNorm (g.liftIndex x - Z)) ≤
        Real.exp (-(a / 2) * stepNorm (g.liftIndex x - Z)) := by
      rw [Real.exp_le_exp]
      nlinarith [mul_nonneg ha.le (Nat.cast_nonneg (α := ℝ) (stepNorm (g.liftIndex x - Z)))]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left h3 (by positivity)) h4 (Real.exp_pos _).le
      (by positivity)).trans_eq ?_
    rw [hT]
    ring
  have hmoved : |gb.liftP φ Cb (x - shift g Z) Z - gb.liftP φ Cb (x - shift g Y) Z| ≤
      2 * B * Real.exp (4 * a) * T := by
    by_cases hne : shift g Y = shift g Z
    · rw [hne, sub_self, abs_zero]
      positivity
    · refine (h.moved_le x Y Z hne).trans_eq ?_
      rw [hT]
      ring
  refine (abs_sub_le _ (gb.liftP φ Cb (x - shift g Z) Z) _).trans
    ((add_le_add haligned hmoved).trans_eq ?_)
  rw [hT]
  unfold columnConst
  ring

end Columns

end SigmaModel.GradStripColumns

end
