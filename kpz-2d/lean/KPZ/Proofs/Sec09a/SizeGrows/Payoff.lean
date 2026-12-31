module

public import KPZ.Defs.Sec09a.Level
import KPZ.Proofs.Foundations.Additivity.Weight
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Linarith
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Normalization

/-!
# Numerical bounds and the payoff on success or failure

The free heat kernel and the number of disjoint trials give the bounds in
Step 1 of the proof of Proposition 9.17. A quadratic bound for the fallback controls the
expected loss on the failure event.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.SizeGrowsProof

theorem attempts_pos {ℓ : ℝ} (hℓ : 0 ≤ ℓ) : 0 < levelAttempts ℓ := by
  have h : (1 : ℝ) ≤ Real.exp (0.89 * ℓ) := Real.one_le_exp (by positivity)
  exact Nat.le_floor (by exact_mod_cast h)

theorem failure_le_inv {ℓ : ℝ} (hℓ : 2 ≤ ℓ) :
    Real.exp (-(levelAttempts ℓ : ℝ) * Real.exp (-(0.88 * ℓ))) ≤
      (1 + ℓ / 200)⁻¹ := by
  let E := Real.exp (0.89 * ℓ)
  have hE : 2 ≤ E := by
    have h := Real.add_one_le_exp (0.89 * ℓ)
    change 0.89 * ℓ + 1 ≤ E at h
    linarith only [h, hℓ]
  have hfloor : E / 2 ≤ (levelAttempts ℓ : ℝ) := by
    have h := Nat.lt_floor_add_one E
    change E < (levelAttempts ℓ : ℝ) + 1 at h
    linarith only [h, hE]
  have hmul := mul_le_mul_of_nonneg_right hfloor (Real.exp_pos (-(0.88 * ℓ))).le
  have heq : E / 2 * Real.exp (-(0.88 * ℓ)) = Real.exp (0.01 * ℓ) / 2 := by
    dsimp only [E]
    rw [div_mul_eq_mul_div, ← Real.exp_add, show 0.89 * ℓ + -(0.88 * ℓ) = 0.01 * ℓ by ring]
  rw [heq] at hmul
  have hlin : ℓ / 200 ≤ (levelAttempts ℓ : ℝ) * Real.exp (-(0.88 * ℓ)) := by
    linarith only [hmul, Real.add_one_le_exp (0.01 * ℓ)]
  calc
    _ ≤ Real.exp (-(ℓ / 200)) := by
      apply Real.exp_le_exp.mpr
      linarith only [hlin]
    _ = (Real.exp (ℓ / 200))⁻¹ := Real.exp_neg _
    _ ≤ _ := inv_anti₀ (by linarith) (by linarith only [Real.add_one_le_exp (ℓ / 200)])

private theorem square_distance {s b : ℝ} (hs : 0 < s) (hb : 0 ≤ b) {c x y : Plane}
    (hx : x ∈ closedSquare c (Real.sqrt (s * b) / 16))
    (hy : y ∈ closedSquare c (Real.sqrt (s * b) / 16)) :
    ‖y - x‖ ^ 2 ≤ s * b / 128 := by
  have hc (j : Fin 2) : |(y - x) j| ≤ Real.sqrt (s * b) / 16 := by
    rw [PiLp.sub_apply]
    have h := abs_sub_le (y j) (c j) (x j)
    rw [abs_sub_comm (c j) (x j)] at h
    have hxj : |x j - c j| ≤ _ := hx j
    have hyj : |y j - c j| ≤ _ := hy j
    linarith only [h, hxj, hyj]
  have hp (j : Fin 2) : (y - x) j ^ 2 ≤ (Real.sqrt (s * b) / 16) ^ 2 := by
    rw [← sq_abs ((y - x) j)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hc j) 2
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
    sq_abs, sq_abs]
  nlinarith only [hp 0, hp 1, Real.sq_sqrt (mul_nonneg hs.le hb)]

/-- The loss from the free heat factor in the first pair. -/
theorem heat_log_lower {s b : ℝ} (hs : 2 ≤ s) (hb : 1 ≤ b) (hlog : Real.log s ≤ b)
    {c x y : Plane} (hx : x ∈ closedSquare c (Real.sqrt (s * b) / 16))
    (hy : y ∈ closedSquare c (Real.sqrt (s * b) / 16)) :
    -((Real.log (2 * Real.pi) + 2) * b) ≤ Real.log (heatKernel s (y - x)) := by
  have h0 : 0 < s := by linarith
  have hπ : 0 < 2 * Real.pi := by positivity
  have hπl : 0 ≤ Real.log (2 * Real.pi) :=
    Real.log_nonneg (by linarith only [Real.one_le_pi_div_two])
  have hd := square_distance h0 (by linarith) hx hy
  have hdist : ‖y - x‖ ^ 2 / (2 * s) ≤ b / 256 := by
    rw [div_le_iff₀ (by positivity : 0 < 2 * s)]
    nlinarith only [hd]
  rw [heatKernel, Real.log_mul (inv_ne_zero (mul_ne_zero hπ.ne' h0.ne')) (Real.exp_pos _).ne',
    Real.log_inv, Real.log_mul hπ.ne' h0.ne', Real.log_exp, neg_div]
  have hlogπ := mul_le_mul_of_nonneg_left hb hπl
  nlinarith only [hlogπ, hlog, hdist, hb]

/-- A successful confined trial also exceeds the threshold for the full height. -/
theorem trial_to_freeHeight {Ω : Type} [MeasurableSpace Ω]
    {η : Mollifier} {d v r s z : ℝ} {ξ : NoiseSpace ⊤ → Ω → ℝ} {x y : Plane} {ω : Ω}
    {B : Set Plane} (hs : 0 < s)
    (hm : twoEndedMass η d v ξ r (r + s) x y ω =
      ENNReal.ofReal (Real.exp (twoEndedHeight η d v ξ r (r + s) x y ω)))
    (h : ENNReal.ofReal (Real.exp z / heatKernel s (y - x)) ≤
      restrictedMass η d v ξ (Icc (r + 1) (r + s - 1)) r (r + s)
        (Kernel.const Ω (Measure.dirac (x, y))) B ω) :
    z ≤ freeHeight η d v ξ r (r + s) x y ω := by
  have hle : restrictedMass η d v ξ (Icc (r + 1) (r + s - 1)) r (r + s)
      (Kernel.const Ω (Measure.dirac (x, y))) B ω ≤
        twoEndedMass η d v ξ r (r + s) x y ω := by
    unfold restrictedMass twoEndedMass mass
    exact lintegral_mono fun _ => lintegral_mono fun _ => indicator_le_self' (fun _ _ => zero_le) _
  have hp := KPZ.Foundations.HeightHeat.kernel_pos hs (y - x)
  have h' := (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).1 (hm ▸ h.trans hle)
  have hx := (div_le_iff₀ hp).1 h'
  rw [← Real.exp_log hp, ← Real.exp_add, Real.exp_le_exp] at hx
  simpa only [freeHeight, add_sub_cancel_left] using hx

/-- The mean loss on failure, estimated by Young's inequality using the
unrestricted fallback's second moment. -/
theorem payoff_estimate {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ : MemLp Z 2 P)
    {b M L a : ℝ} (hb : 0 < b) (hM : 0 < M) (hL : 0 ≤ L)
    (hsecond : (∫ ω, Z ω ^ 2 ∂P) ≤ (M / 1000) * b ^ 2)
    {B : Set Ω} (hB : MeasurableSet B) (hprob : P.real B ≤ (1000 * (M + L + 1))⁻¹) :
    let W (ω : Ω) := a + 0.085 * b - Z ω ^ 2 / (M * b) -
      B.indicator (fun _ => (M + L + 0.085) * b) ω
    Integrable W P ∧ (a + 0.08 * b ≤ ∫ ω, W ω ∂P) ∧
      (∀ ω ∉ B, W ω ≤ a + 0.085 * b) ∧
      (∀ ω ∈ B, W ω ≤ a + Z ω - L * b) := by
  intro W
  let D (ω : Ω) := Z ω ^ 2 / (M * b)
  let R (ω : Ω) := B.indicator (fun _ => (M + L + 0.085) * b) ω
  have hD : Integrable D P := hZ.integrable_sq.div_const _
  have hR : Integrable R P := (integrable_const _).indicator hB
  have hW : Integrable W P := ((integrable_const _).sub hD).sub hR
  have hdb : (∫ ω, D ω ∂P) ≤ b / 1000 := by
    have he : (∫ ω, D ω ∂P) = (∫ ω, Z ω ^ 2 ∂P) / (M * b) :=
      integral_div (M * b) (fun ω => Z ω ^ 2)
    rw [he, div_le_iff₀ (mul_pos hM hb)]
    nlinarith only [hsecond]
  have hrb : (∫ ω, R ω ∂P) ≤ b / 1000 := by
    rw [show (∫ ω, R ω ∂P) = P.real B * ((M + L + 0.085) * b) by
      change (∫ ω, B.indicator (fun _ => (M + L + 0.085) * b) ω ∂P) = _
      rw [integral_indicator hB, setIntegral_const, smul_eq_mul]]
    have hP : 0 ≤ P.real B := measureReal_nonneg
    have hd : 0 < 1000 * (M + L + 1) := by positivity
    rw [inv_eq_one_div] at hprob
    have h := (le_div_iff₀ hd).1 hprob
    have hm := mul_le_mul_of_nonneg_left
      (show (M + L + 0.085) * b ≤ (M + L + 1) * b by nlinarith only [hb]) hP
    have hn := mul_le_mul_of_nonneg_right h hb.le
    nlinarith only [hm, hn]
  have hmean : (∫ ω, W ω ∂P) = a + 0.085 * b - (∫ ω, D ω ∂P) - ∫ ω, R ω ∂P := by
    change (∫ ω, a + 0.085 * b - D ω - R ω ∂P) = _
    have h1 : (∫ ω, a + 0.085 * b - D ω - R ω ∂P) =
        (∫ ω, a + 0.085 * b - D ω ∂P) - ∫ ω, R ω ∂P :=
      integral_sub ((integrable_const (a + 0.085 * b)).sub hD) hR
    rw [h1, integral_sub (integrable_const (a + 0.085 * b)) hD, integral_const, probReal_univ, one_smul]
  refine ⟨hW, by linarith only [hmean, hdb, hrb, hb], ?_, ?_⟩
  · intro ω hω
    dsimp only [W]
    rw [indicator_of_notMem hω, sub_zero]
    exact sub_le_self _ (div_nonneg (sq_nonneg _) (mul_nonneg hM.le hb.le))
  · intro ω hω
    dsimp only [W]
    rw [indicator_of_mem hω]
    have hMb := mul_pos hM hb
    have h : -(M * b) - Z ω ≤ Z ω ^ 2 / (M * b) := by
      rw [le_div_iff₀ hMb]
      nlinarith only [sq_nonneg (Z ω + M * b), sq_nonneg (Z ω)]
    linarith only [h]

end KPZ.SizeGrowsProof
