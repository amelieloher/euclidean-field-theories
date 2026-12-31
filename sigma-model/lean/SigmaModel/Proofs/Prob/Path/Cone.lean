module

public import SigmaModel.Proofs.Prob.Path.Normalize
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Positivity

/-! Lipschitz coning away from an antipode, as in P2:L4598–4602. -/

public section

open scoped NNReal

namespace SigmaModel.ProbPath

noncomputable section

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem radius_unitize (u : Metric.sphere (0 : E) 1) (x : E) :
    ‖x‖ • (unitize u x : E) = x := by
  by_cases h : x = 0
  · simp [h]
  · have hx : 0 < ‖x‖ := norm_pos_iff.mpr h
    rw [unitize_coe u hx, smul_smul, mul_inv_cancel₀ hx.ne', one_smul]

private theorem radial_dist (u : Metric.sphere (0 : E) 1) (x y : E) :
    ‖x‖ * dist (unitize u x) (unitize u y) ≤ 2 * dist x y := by
  let a := (unitize u x : E)
  let b := (unitize u y : E)
  have he : ‖x‖ • (a-b) = x-y + (‖y‖-‖x‖) • b := by
    rw [smul_sub, sub_smul]
    change ‖x‖ • (unitize u x : E) - ‖x‖ • b = _
    rw [radius_unitize]
    have hb : ‖y‖ • b = y := radius_unitize u y
    rw [hb]
    abel
  change ‖x‖ * dist a b ≤ _
  rw [dist_eq_norm, ← norm_smul_of_nonneg (norm_nonneg x), he, dist_eq_norm]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs, show ‖b‖ = 1 from norm_eq_of_mem_sphere _, mul_one]
  have h := abs_norm_sub_norm_le y x
  rw [norm_sub_rev] at h
  linarith

private def rawCone (u : Metric.sphere (0 : E) 1) (p : Metric.sphere (0 : V) 1)
    (f : Metric.sphere (0 : E) 1 → Metric.sphere (0 : V) 1) (x : E) : V :=
  ‖x‖ • (f (unitize u x) : V) - (1-‖x‖) • (p : V)

private theorem rawCone_dist (u : Metric.sphere (0 : E) 1) (p : Metric.sphere (0 : V) 1)
    {f : Metric.sphere (0 : E) 1 → Metric.sphere (0 : V) 1} {L : ℝ≥0}
    (hf : LipschitzWith L f) (x y : E) :
    dist (rawCone u p f x) (rawCone u p f y) ≤ (2+2*(L : ℝ))*dist x y := by
  let a := (f (unitize u x) : V)
  let b := (f (unitize u y) : V)
  have he : rawCone u p f x - rawCone u p f y =
      ‖x‖ • (a-b) + (‖x‖-‖y‖) • b + (‖x‖-‖y‖) • (p : V) := by
    dsimp [rawCone, a, b]
    simp only [smul_sub, sub_smul, one_smul]
    abel
  rw [dist_eq_norm, he]
  have h₁ : ‖x‖ * ‖a-b‖ ≤ (L : ℝ)*(2*dist x y) := by
    have h := hf.dist_le_mul (unitize u x) (unitize u y)
    change dist a b ≤ _ at h
    rw [dist_eq_norm] at h
    calc
      _ ≤ ‖x‖ * ((L : ℝ)*dist (unitize u x) (unitize u y)) :=
        mul_le_mul_of_nonneg_left h (norm_nonneg _)
      _ = (L : ℝ)*(‖x‖*dist (unitize u x) (unitize u y)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (radial_dist u x y) L.coe_nonneg
  have h₂ : |‖x‖-‖y‖| ≤ dist x y := by
    rw [dist_eq_norm]
    exact abs_norm_sub_norm_le x y
  calc
    _ ≤ ‖‖x‖ • (a-b)‖ + ‖(‖x‖-‖y‖) • b‖ + ‖(‖x‖-‖y‖) • (p : V)‖ :=
      (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ = ‖x‖ * ‖a-b‖ + |‖x‖-‖y‖| + |‖x‖-‖y‖| := by
      rw [norm_smul_of_nonneg (norm_nonneg x), norm_smul, norm_smul, Real.norm_eq_abs,
        norm_eq_of_mem_sphere p, show ‖b‖ = 1 from norm_eq_of_mem_sphere _, mul_one]
    _ ≤ _ := by linarith

private theorem rawCone_lower (u : Metric.sphere (0 : E) 1) (p : Metric.sphere (0 : V) 1)
    {f : Metric.sphere (0 : E) 1 → Metric.sphere (0 : V) 1} {ε : ℝ}
    (hf : ∀ v, ε ≤ dist p (f v)) {x : E} (hx : ‖x‖ ≤ 1) :
    ε/4 ≤ ‖rawCone u p f x‖ := by
  let a := (f (unitize u x) : V)
  let b := (p : V)
  have ha : ‖a‖ = 1 := norm_eq_of_mem_sphere _
  have hb : ‖b‖ = 1 := norm_eq_of_mem_sphere _
  have h₁ : |2*‖x‖-1| ≤ ‖rawCone u p f x‖ := by
    have h := abs_norm_sub_norm_le (‖x‖ • a) ((1-‖x‖) • b)
    rw [norm_smul_of_nonneg (norm_nonneg x), norm_smul_of_nonneg (sub_nonneg.mpr hx),
      ha, hb, mul_one, mul_one] at h
    have he : ‖x‖ - (1-‖x‖) = 2*‖x‖-1 := by ring
    rw [he] at h
    exact h
  have he : a-b = (2 : ℝ) • rawCone u p f x + (1-2*‖x‖) • (a+b) := by
    dsimp [rawCone, a, b]
    rw [smul_sub, smul_smul, smul_smul, smul_add, sub_smul, sub_smul, one_smul, one_smul]
    have h : 2*(1-‖x‖) = 2-2*‖x‖ := by ring
    rw [h, sub_smul, two_smul]
    abel
  have h₂ : ‖a+b‖ ≤ 2 := by linarith [norm_add_le a b]
  have h₃ : |1-2*‖x‖| ≤ ‖rawCone u p f x‖ := by
    rw [abs_sub_comm]
    exact h₁
  have hε := hf (unitize u x)
  change ε ≤ dist b a at hε
  rw [dist_comm, dist_eq_norm, he] at hε
  have hbound := norm_add_le ((2 : ℝ) • rawCone u p f x) ((1-2*‖x‖) • (a+b))
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg
    (by norm_num : (0 : ℝ) ≤ 2)] at hbound
  have hprod := mul_le_mul h₃ h₂ (norm_nonneg _) (norm_nonneg (rawCone u p f x))
  linarith

/-- A sphere-valued Lipschitz boundary map avoiding a pole has a Lipschitz filling
of the closed unit ball of the source normed space. -/
theorem cone_extension (u : Metric.sphere (0 : E) 1) (p : Metric.sphere (0 : V) 1)
    {f : Metric.sphere (0 : E) 1 → Metric.sphere (0 : V) 1} {L : ℝ≥0}
    (hf : LipschitzWith L f) {ε : ℝ} (hε : 0 < ε) (hp : ∀ v, ε ≤ dist p (f v)) :
    ∃ g : E → Metric.sphere (0 : V) 1,
      LipschitzOnWith (⟨(8/ε)*(2+2*(L : ℝ)), by positivity⟩ : ℝ≥0) g
        (Metric.closedBall 0 1) ∧ ∀ v : Metric.sphere (0 : E) 1, g v = f v := by
  let g := fun x => unitize p (rawCone u p f x)
  refine ⟨g, lipschitzOnWith_iff_dist_le_mul.mpr ?_, ?_⟩
  · intro x hx y hy
    rw [Metric.mem_closedBall, dist_zero_right] at hx hy
    calc
      _ ≤ (2/(ε/4))*dist (rawCone u p f x) (rawCone u p f y) :=
        unitize_dist p (by positivity) (rawCone_lower u p hp hx) (rawCone_lower u p hp hy)
      _ ≤ (2/(ε/4))*((2+2*(L : ℝ))*dist x y) :=
        mul_le_mul_of_nonneg_left (rawCone_dist u p hf x y) (by positivity)
      _ = _ := by change _ = (8/ε)*(2+2*(L : ℝ))*dist x y; ring
  · intro v
    change unitize p (rawCone u p f v.val) = f v
    rw [rawCone, norm_eq_of_mem_sphere v, unitize_unit, sub_self, zero_smul, one_smul, sub_zero,
      unitize_unit]

end

end SigmaModel.ProbPath
