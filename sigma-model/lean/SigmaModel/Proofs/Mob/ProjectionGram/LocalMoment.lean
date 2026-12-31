module

public import SigmaModel.Proofs.Mob.ProjectionGram.Defect
public import SigmaModel.Proofs.Cost.AngleTensor.Lp

/-! The one-step moment estimate (L5313–L5322), from the observed angle and mean bounds. -/

public section

open MeasureTheory Matrix
open scoped ENNReal NNReal Matrix.Norms.L2Operator

namespace SigmaModel.MobProjectionGramAux

noncomputable section

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {ι : Type} [Fintype ι] [Nonempty ι]

omit [IsProbabilityMeasure μ] in
theorem average_lp {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : ℝ≥0} (hp : 1 ≤ p) {f : ι → Ω → E} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i, SpinLpLe μ p (f i) C) :
    SpinLpLe μ p (fun q => (Fintype.card ι : ℝ)⁻¹ • ∑ i, f i q) C := by
  have hh := SpinLpLe.sum hp Finset.univ f (fun _ => C) (fun i _ => h i) (fun _ _ => hC)
  have hs := hh.smul ((Fintype.card ι : ℝ)⁻¹)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    abs_of_nonneg (by positivity : 0 ≤ (Fintype.card ι : ℝ)⁻¹),
    ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero (α := ι)),
    one_mul] at hs
  convert hs using 1
  funext q
  simp [Finset.sum_apply]

/-- Input moments for one selected level, written in powers of its small parameter. -/
structure AngleMomentData (n : ℕ) (p : ℝ≥0) (α ε C : ℝ)
    (e : Ω → Amb n) (v : ι → Ω → Amb n) (u : Ω → Sph n)
    (z : ι → Ω → Sph n) (m : Ω → ℝ) : Prop where
  half_alpha : 1 / 2 ≤ α
  alpha_le : α ≤ 1
  small_alpha : 1 - α ≤ C * ε
  eps_pos : 0 < ε
  eps_le : ε ≤ 1
  C_nonneg : 0 ≤ C
  parent : ∀ q, e q = 0 ∨ ‖e q‖ = 1
  child : ∀ i q, v i q = 0 ∨ ‖v i q‖ = 1
  half_m : ∀ q, 1 / 2 ≤ m q
  m_le : ∀ q, m q ≤ 1
  e_meas : Measurable e
  v_meas : ∀ i, Measurable (v i)
  u_meas : Measurable u
  z_meas : ∀ i, Measurable (z i)
  m_meas : Measurable m
  tensor : SpinLpLe μ p (fun q =>
    let P := mobProjection (u q : Amb n)
    let M := (Fintype.card ι : ℝ)⁻¹ • ∑ i, vecMulVec (z i q : Amb n) (z i q : Amb n)
    P * M * P - ((1 - α ^ ((n : ℝ) / ((n : ℝ) - 2))) / n) • P) (C * ε ^ 2)
  radius : SpinLpLe μ p (fun q => m q - α ^ spinNu n 1) (C * ε ^ 2)
  parent_error : SpinLpLe μ (2 * p) (fun q => e q - (u q : Amb n)) (C * ε * Real.sqrt ε)
  child_error : ∀ i, SpinLpLe μ (2 * p) (fun q => v i q - (z i q : Amb n))
    (C * ε * Real.sqrt ε)
  chord_two : ∀ i, SpinLpLe μ (2 * p) (fun q => (z i q : Amb n) - u q) (C * Real.sqrt ε)
  chord_four : ∀ i, SpinLpLe μ (2 * (2 * p)) (fun q => (z i q : Amb n) - u q)
    (C * Real.sqrt ε)

/-- Deterministic bound used after replacing the observed directions. -/
def observedBudget {n : ℕ} (D α : ℝ) (u : Sph n) (z : ι → Sph n) (m : ℝ) : ℝ :=
  let P := mobProjection (u : Amb n)
  let M := (Fintype.card ι : ℝ)⁻¹ • ∑ i, vecMulVec (z i : Amb n) (z i : Amb n)
  D * (‖P * M * P - ((1 - α ^ ((n : ℝ) / ((n : ℝ) - 2))) / n) • P‖ +
    |m - α ^ spinNu n 1| + (1 - α) ^ 2 +
    (Fintype.card ι : ℝ)⁻¹ * ∑ i, (‖(z i : Amb n) - u‖ ^ 2) ^ 2)

def transferBudget {n : ℕ} (ε : ℝ) (e : Amb n) (v : ι → Amb n)
    (u : Sph n) (z : ι → Sph n) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ∑ i,
    (7 * ε⁻¹ * (‖e - (u : Amb n)‖ ^ 2 + ‖v i - (z i : Amb n)‖ ^ 2) +
      ε * ‖(z i : Amb n) - u‖ ^ 2)

private theorem envelope_moment {n r : ℕ} {p : ℝ≥0} (hp : 1 ≤ p)
    {α ε C D : ℝ} (hD : 0 ≤ D)
    {e : Ω → Amb n} {v : ι → Ω → Amb n} {u : Ω → Sph n}
    {z : ι → Ω → Sph n} {m : Ω → ℝ}
    (h : AngleMomentData (μ := μ) n p α ε C e v u z m) :
    SpinLpLe μ p (fun q => observedBudget D α (u q) (fun i => z i q) (m q) +
      (4 : ℝ) ^ r * r * transferBudget ε (e q) (fun i => v i q) (u q) (fun i => z i q) +
      r * ‖e q - (u q : Amb n)‖ ^ 2)
      ((D * (2 * C + C ^ 2 + C ^ 4) + (4 : ℝ) ^ r * r * (15 * C ^ 2) +
        r * C ^ 2) * ε ^ 2) := by
  have hε := h.eps_pos
  have hC := h.C_nonneg
  have hroot : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε.le
  have hroot' : (C * Real.sqrt ε) ^ 2 = C ^ 2 * ε := by rw [mul_pow, hroot]
  have herr' : (C * ε * Real.sqrt ε) ^ 2 = C ^ 2 * ε ^ 3 := by
    rw [mul_pow, mul_pow, hroot]; ring
  let a (q : Ω) := ‖e q - (u q : Amb n)‖ ^ 2
  let d (i : ι) (q : Ω) := ‖v i q - (z i q : Amb n)‖ ^ 2
  let t (i : ι) (q : Ω) := ‖(z i q : Amb n) - u q‖ ^ 2
  let Δ (q : Ω) :=
    ‖mobProjection (u q : Amb n) *
      ((Fintype.card ι : ℝ)⁻¹ • ∑ i, vecMulVec (z i q : Amb n) (z i q : Amb n)) *
      mobProjection (u q : Amb n) -
      ((1 - α ^ ((n : ℝ) / ((n : ℝ) - 2))) / n) • mobProjection (u q : Amb n)‖
  have ha : SpinLpLe μ p a (C ^ 2 * ε ^ 3) := by
    rw [← herr']; exact h.parent_error.norm_sq (by positivity)
  have hd (i : ι) : SpinLpLe μ p (d i) (C ^ 2 * ε ^ 3) := by
    rw [← herr']; exact (h.child_error i).norm_sq (by positivity)
  have ht (i : ι) : SpinLpLe μ p (t i) (C ^ 2 * ε) := by
    rw [← hroot']; exact (h.chord_two i).norm_sq (by positivity)
  have ht4 (i : ι) : SpinLpLe μ p (fun q => t i q ^ 2) (C ^ 4 * ε ^ 2) := by
    have hh := (h.chord_four i).norm_sq (by positivity)
    rw [hroot'] at hh
    have hh' := hh.norm_sq (by positivity)
    rw [show (C ^ 2 * ε) ^ 2 = C ^ 4 * ε ^ 2 by ring] at hh'
    convert hh' using 1
    funext q
    simp [t, Real.norm_of_nonneg (sq_nonneg ‖(z i q : Amb n) - u q‖)]
  have hΔ : SpinLpLe μ p Δ (C * ε ^ 2) := h.tensor.norm
  have hm : SpinLpLe μ p (fun q => |m q - α ^ spinNu n 1|) (C * ε ^ 2) := h.radius.norm
  have hconst : SpinLpLe μ p (fun _ => (1 - α) ^ 2) (C ^ 2 * ε ^ 2) := by
    apply SpinLpLe.uniform stronglyMeasurable_const
    intro q
    rw [Real.norm_of_nonneg (sq_nonneg _), ← mul_pow]
    exact pow_le_pow_left₀ (sub_nonneg.mpr h.alpha_le) h.small_alpha 2
  have hfour := average_lp hp (show 0 ≤ C ^ 4 * ε ^ 2 by positivity) ht4
  have hcore := (((hΔ.add hp hm (by positivity) (by positivity)).add hp hconst
    (by positivity) (by positivity)).add hp hfour (by positivity) (by positivity)).smul D
  let U (q : Ω) := D * (Δ q + |m q - α ^ spinNu n 1| + (1 - α) ^ 2 +
    (Fintype.card ι : ℝ)⁻¹ * ∑ i, t i q ^ 2)
  have hU : SpinLpLe μ p U (D * (C * ε ^ 2 + C * ε ^ 2 + C ^ 2 * ε ^ 2 +
      C ^ 4 * ε ^ 2)) := by
    rw [abs_of_nonneg hD] at hcore
    convert hcore using 1
  let V (q : Ω) := (Fintype.card ι : ℝ)⁻¹ * ∑ i,
    (7 * ε⁻¹ * (a q + d i q) + ε * t i q)
  have hV : SpinLpLe μ p V
      (7 * ε⁻¹ * (C ^ 2 * ε ^ 3 + C ^ 2 * ε ^ 3) + ε * (C ^ 2 * ε)) := by
    apply average_lp hp (by positivity)
    intro i
    have hx := (ha.add hp (hd i) (by positivity) (by positivity)).smul (7 * ε⁻¹)
    have hy := (ht i).smul ε
    rw [abs_of_nonneg (show 0 ≤ 7 * ε⁻¹ by positivity)] at hx
    rw [abs_of_nonneg hε.le] at hy
    exact hx.add hp hy (by positivity) (by positivity)
  have hW := (hU.add hp (hV.smul ((4 : ℝ) ^ r * r)) (by positivity) (by positivity)).add hp
    (ha.smul (r : ℝ)) (by positivity) (by positivity)
  have hW' : SpinLpLe μ p (fun q => U q + (4 : ℝ) ^ r * r * V q + r * a q)
      ((D * (2 * C + C ^ 2 + C ^ 4) + (4 : ℝ) ^ r * r * (15 * C ^ 2) +
        r * C ^ 2) * ε ^ 2) := by
    apply hW.mono
    rw [abs_of_nonneg (by positivity : 0 ≤ (4 : ℝ) ^ r * r),
      abs_of_nonneg (Nat.cast_nonneg r)]
    calc
      _ = (D * (2 * C + C ^ 2 + C ^ 4) + (4 : ℝ) ^ r * r * (15 * C ^ 2) +
          r * (C ^ 2 * ε)) * ε ^ 2 := by field_simp; ring
      _ ≤ _ := by
        gcongr
        exact mul_le_of_le_one_right (sq_nonneg C) h.eps_le
  exact hW'

theorem local_moment {n r : ℕ} (hn : 3 ≤ n) (hr : 0 < r)
    (hStep : MobProjectionStep.Stmt) :
    ∃ D : ℝ, 0 ≤ D ∧
      ∀ (Ω ι : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        [Fintype ι] [Nonempty ι], ∀ (p : ℝ≥0), 1 ≤ p → ∀ (α ε C : ℝ)
      (e : Ω → Amb n) (v : ι → Ω → Amb n) (u : Ω → Sph n)
      (z : ι → Ω → Sph n) (m : Ω → ℝ),
      AngleMomentData (μ := μ) n p α ε C e v u z m →
      SpinLpLe μ p (fun q => powerDefect r (e q) (fun i => v i q) (Real.sqrt α / m q))
        ((D * (2 * C + C ^ 2 + C ^ 4) + (4 : ℝ) ^ r * r * (15 * C ^ 2) +
          r * C ^ 2) * ε ^ 2) := by
  obtain ⟨D, hD, hstep⟩ := hStep n hn (2 * r : ℕ) (by exact_mod_cast (show 2 ≤ 2*r by omega))
  refine ⟨D, hD, ?_⟩
  intro Ω ι _ μ _ _ _ p hp α ε C e v u z m h
  have H := envelope_moment (r := r) hp hD h
  have hmeas := measurable_powerDefect (r := r) h.e_meas h.v_meas
    (measurable_const.div h.m_meas : Measurable fun q => Real.sqrt α / m q)
  refine H.of_pointwise hmeas.stronglyMeasurable fun q => ?_
  let U := observedBudget D α (u q) (fun i => z i q) (m q)
  let V := transferBudget ε (e q) (fun i => v i q) (u q) (fun i => z i q)
  have hU : 0 ≤ U := by dsimp [U, observedBudget]; positivity
  have hV : 0 ≤ V := by dsimp [V, transferBudget]; positivity [h.eps_pos]
  rw [Real.norm_of_nonneg (defect_nonneg _ _ _ _)]
  change _ ≤ ‖U + 4 ^ r * r * V + r * ‖e q - (u q : Amb n)‖ ^ 2‖
  rw [Real.norm_of_nonneg (by positivity)]
  apply defect_le_of_unit hr (h.parent q) (by positivity)
  intro w hw hw'
  have hm : 0 < m q := by linarith [h.half_m q]
  have hs₀ : 0 ≤ Real.sqrt α / m q := div_nonneg (Real.sqrt_nonneg _) hm.le
  have hscale : Real.sqrt α / m q ≤ 2 := by
    apply (div_le_iff₀ hm).mpr
    have hh := Real.sqrt_le_sqrt h.alpha_le
    rw [Real.sqrt_one] at hh
    linarith [h.half_m q]
  have hobs (x : Amb n) (hx : ‖x‖ = 1) (hx' : inner ℝ (u q : Amb n) x = 0) :
      |(Fintype.card ι : ℝ)⁻¹ * ∑ i,
        (Real.sqrt α / m q * ‖toEuclideanLin (mobProjection (z i q : Amb n)) x‖) ^
          (2 * r) - 1| ≤ U := by
    have hh := hstep ι (u q) (fun i => z i q) α (m q) h.half_alpha h.alpha_le
      (h.half_m q) (h.m_le q) x hx hx'
    simpa only [Real.rpow_natCast, U, observedBudget, pow_mul _ 2 2] using hh
  have hd := local_power_comparison (e q) (fun i => v i q) (u q) (fun i => z i q)
    (Real.sqrt α / m q) hs₀ hscale r hr U hU (fun i => h.child i q)
    h.eps_pos h.eps_le hobs w hw hw'
  simpa [powerDifference, hw, V, transferBudget] using hd

end

end SigmaModel.MobProjectionGramAux
