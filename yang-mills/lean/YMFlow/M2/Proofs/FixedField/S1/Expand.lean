module

public import YMFlow.M2.Proofs.FixedField.S1.Hyp
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# l.fixedfield, Step 1: Laplace's expansion to second order, uniformly in the parameter

From `lapHyp_of_data` and `laplace_estimate` (n = 2): `∫_{S} e^{-Ys} = Z₀(σ) + s² Z₂(σ) + O(s³)` uniformly for
`σ` small, the term of order `s` vanishing by parity (`Y_0`, `Y_2` even, `Y_1` odd), and `Z₀`, `Z₂` continuous
at `σ = 0` (dominated convergence).
-/

@[expose] public section

noncomputable section

open YMFlow.Lib.Laplace (abs_polyP_le continuous_polyP integrable_poly_gauss laplace_estimate polyP)
open YMFlow.Lib.Torus (compSum mem_PF)

namespace YMFlow.M2.Proofs.FixedField.S1

open Finset MeasureTheory Filter Topology

variable {ι : Type} [Fintype ι]

/-- `polyP` at `m = 0` is `1`. -/
theorem polyP_zero {T : Type} (Y : ℕ → T → ℝ) (n : ℕ) (y : T) : polyP Y n 0 y = 1 := by
  unfold polyP compSum
  rw [Finset.sum_eq_single 0]
  · simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul]
    rw [Finset.sum_eq_single (fun _ => 0)]
    · simp
    · intro b _ hb
      exact absurd (funext fun i => Fin.elim0 i) hb
    · intro h
      exact absurd (mem_PF.2 fun i => Fin.elim0 i) h
  · intro v _ hv
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun js _ => ?_)
    rw [if_neg]
    rintro ⟨h1, h2⟩
    have hv' : 0 < v := Nat.pos_of_ne_zero hv
    have := h1 ⟨0, hv'⟩
    have hle : js ⟨0, hv'⟩ ≤ ∑ b, js b := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ _)
    omega
  · intro h; simp at h

/-- Parity of `polyP`. -/
theorem polyP_neg {T : Type} [Neg T] (Y : ℕ → T → ℝ) (n : ℕ)
    (hY : ∀ j, 1 ≤ j → j ≤ n → ∀ y, Y j (-y) = (-1) ^ j * Y j y) (m : ℕ) (y : T) :
    polyP Y n m (-y) = (-1) ^ m * polyP Y n m y := by
  unfold polyP compSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [mul_left_comm]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun js hjs => ?_
  split_ifs with h
  · show ∏ i, Y (js i) (-y) = (-1) ^ m * ∏ i, Y (js i) y
    rw [Finset.prod_congr rfl fun i _ => hY (js i) (h.1 i) (mem_PF.1 hjs i) y, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, h.2]
  · simp

/-- `ContinuousAt` version of `continuous_polyP`. -/
theorem continuousAt_polyP {T : Type} [TopologicalSpace T] {Y : ℕ → T → ℝ} {n : ℕ} {x₀ : T}
    (hY : ∀ j, 1 ≤ j → j ≤ n → ContinuousAt (Y j) x₀) (m : ℕ) : ContinuousAt (polyP Y n m) x₀ := by
  unfold polyP compSum
  refine tendsto_finsetSum _ fun v _ => tendsto_const_nhds.mul (tendsto_finsetSum _ fun js hjs => ?_)
  split_ifs with h
  · exact tendsto_finsetProd _ fun i _ => hY _ (h.1 i) (mem_PF.1 hjs i)
  · exact tendsto_const_nhds

theorem tk_neg (f : ℝ × EuclideanSpace ℝ ι → ℝ) (k : ℕ) (σ : ℝ) (z : EuclideanSpace ℝ ι) :
    tk f k σ (-z) = (-1) ^ k * tk f k σ z := by
  rw [← neg_one_smul ℝ z, tk_smul]

theorem Yf_neg (F0 F1 : ℝ × EuclideanSpace ℝ ι → ℝ) (σ : ℝ) (j : ℕ) (y : EuclideanSpace ℝ ι) :
    Yf F0 F1 σ j (-y) = (-1) ^ j * Yf F0 F1 σ j y := by
  match j with
  | 0 => simp only [Yf, tk_neg]; ring
  | 1 => simp only [Yf, tk_neg]; ring
  | 2 => simp only [Yf, tk_neg]; ring
  | j + 3 => simp [Yf]

/-- The integral of an odd function vanishes. -/
theorem integral_odd {g : EuclideanSpace ℝ ι → ℝ} (hg : ∀ y, g (-y) = -g y) : ∫ y, g y = 0 := by
  have h := integral_neg_eq_self g (volume : Measure (EuclideanSpace ℝ ι))
  simp only [hg, integral_neg] at h
  linarith

theorem continuousAt_tk {f : ℝ × EuclideanSpace ℝ ι → ℝ} {k : ℕ} (hf : ContDiffAt ℝ k f 0)
    (z : EuclideanSpace ℝ ι) : ContinuousAt (fun σ => tk f k σ z) 0 := by
  unfold tk
  refine ContinuousAt.div_const ?_ _
  have h1 : ContinuousAt (iteratedFDeriv ℝ k f) ((0 : ℝ), (0 : EuclideanSpace ℝ ι)) :=
    hf.continuousAt_iteratedFDeriv le_rfl
  have h2 : ContinuousAt (fun σ : ℝ => ((σ, (0 : EuclideanSpace ℝ ι)) : ℝ × EuclideanSpace ℝ ι)) 0 :=
    (continuous_id.prodMk continuous_const).continuousAt
  have h3 := ContinuousAt.comp (g := iteratedFDeriv ℝ k f) (f := fun σ : ℝ => (σ, (0 : EuclideanSpace ℝ ι)))
    (x := 0) h1 h2
  exact (continuous_eval_const _).continuousAt.comp h3

theorem continuous_Yf (F0 F1 : ℝ × EuclideanSpace ℝ ι → ℝ) (σ : ℝ) (j : ℕ) : Continuous (Yf F0 F1 σ j) := by
  match j with
  | 0 => exact continuous_tk _ _ _
  | 1 => exact (continuous_tk _ _ _).add (continuous_tk _ _ _)
  | 2 => exact (continuous_tk _ _ _).add (continuous_tk _ _ _)
  | j + 3 => exact continuous_const

theorem continuousAt_Yf {F0 F1 : ℝ × EuclideanSpace ℝ ι → ℝ} (h0 : ContDiffAt ℝ 5 F0 0)
    (h1 : ContDiffAt ℝ 3 F1 0) (j : ℕ) (y : EuclideanSpace ℝ ι) :
    ContinuousAt (fun σ => Yf F0 F1 σ j y) 0 := by
  match j with
  | 0 => exact continuousAt_tk (h0.of_le (by norm_num)) y
  | 1 => exact (continuousAt_tk (h0.of_le (by norm_num)) y).add (continuousAt_tk (h1.of_le (by norm_num)) y)
  | 2 => exact (continuousAt_tk (h0.of_le (by norm_num)) y).add (continuousAt_tk (h1.of_le (by norm_num)) y)
  | j + 3 => exact continuousAt_const

/-- `Z_m(σ) = ∫ e^{-Y_0} P_m`. -/
def Zf (F0 F1 : ℝ × EuclideanSpace ℝ ι → ℝ) (m : ℕ) (σ : ℝ) : ℝ :=
  ∫ y, Real.exp (-Yf F0 F1 σ 0 y) * polyP (Yf F0 F1 σ) 2 m y

theorem Zf_one (F0 F1 : ℝ × EuclideanSpace ℝ ι → ℝ) (σ : ℝ) : Zf F0 F1 1 σ = 0 := by
  unfold Zf
  refine integral_odd fun y => ?_
  rw [Yf_neg, polyP_neg _ _ (fun j _ _ y => Yf_neg F0 F1 σ j y)]
  simp only [pow_zero, one_mul, pow_one, neg_one_mul, mul_neg]

/-- **Laplace's expansion to second order, uniformly in the parameter.** -/
theorem expand_of_data {F0 F1 : ℝ × EuclideanSpace ℝ ι → ℝ} {χ : ℝ → ℝ × EuclideanSpace ℝ ι → ℝ}
    {R : ℝ → Set (EuclideanSpace ℝ ι)} {σ₀ ρ₀ c M : ℝ} (h : ExpData F0 F1 χ R σ₀ ρ₀ c M) :
    ∃ C s₂ σ₁ : ℝ, 0 < s₂ ∧ 0 < σ₁ ∧ σ₁ ≤ σ₀ ∧
      (∀ σ, |σ| ≤ σ₁ → ∀ s, 0 < s → s ≤ s₂ →
        |(∫ y, (Sf R σ s).indicator (fun y => Real.exp (-Ysf F0 F1 χ σ s y)) y) - Zf F0 F1 0 σ -
          s ^ 2 * Zf F0 F1 2 σ| ≤ C * s ^ 3) ∧
      (∀ m, ContinuousAt (Zf F0 F1 m) 0) ∧ ∀ σ, |σ| ≤ σ₁ → 0 < Zf F0 F1 0 σ := by
  obtain ⟨C₀, C₁, C₂, ρ, σ₁, hρ, hσ₁, hσ₁₀, hH⟩ := lapHyp_of_data h
  obtain ⟨C, s₂, hs₂, -, hL⟩ := laplace_estimate (ι := ι) 2 h.c_pos hρ one_pos
  obtain ⟨CP, hCP, hP⟩ := abs_polyP_le (E := EuclideanSpace ℝ ι) 2 C₁
  have hbound : ∀ σ, |σ| ≤ σ₁ → ∀ m y, ‖Real.exp (-Yf F0 F1 σ 0 y) * polyP (Yf F0 F1 σ) 2 m y‖ ≤
      Real.exp C₀ * CP * ((1 + ‖y‖) ^ 8 * Real.exp (-c * ‖y‖ ^ 2)) := by
    intro σ hσ m y
    have hY := hH σ hσ
    have h1 : Real.exp (-Yf F0 F1 σ 0 y) ≤ Real.exp C₀ * Real.exp (-c * ‖y‖ ^ 2) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith [hY.1 y])
    have h2 := hP (Yf F0 F1 σ) hY.2.2.1 m y
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-Yf F0 F1 σ 0 y) * |polyP (Yf F0 F1 σ) 2 m y|
        ≤ (Real.exp C₀ * Real.exp (-c * ‖y‖ ^ 2)) * (CP * (1 + ‖y‖) ^ (2 * (2 + 2))) :=
          mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hint := (integrable_poly_gauss (ι := ι) h.c_pos 8).const_mul (Real.exp C₀ * CP)
  have hmeas : ∀ σ m, AEStronglyMeasurable
      (fun y => Real.exp (-Yf F0 F1 σ 0 y) * polyP (Yf F0 F1 σ) 2 m y) volume := fun σ m =>
    ((Real.continuous_exp.comp (continuous_Yf F0 F1 σ 0).neg).mul
      (continuous_polyP (fun j _ _ => continuous_Yf F0 F1 σ j) m)).aestronglyMeasurable
  have hnhds : ∀ᶠ σ in 𝓝 (0 : ℝ), |σ| ≤ σ₁ := by
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.2 hσ₁) hσ₁] with σ hσ
    exact abs_le.2 ⟨hσ.1.le, hσ.2.le⟩
  refine ⟨C, s₂, σ₁, hs₂, hσ₁, hσ₁₀, fun σ hσ s hs hss => ?_, fun m => ?_, fun σ hσ => ?_⟩
  · have := hL _ _ _ (hH σ hσ) s hs hss
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at this
    have e1 := Zf_one F0 F1 σ
    unfold Zf at e1 ⊢
    rw [e1] at this
    convert this using 2
    ring
  · refine continuousAt_of_dominated (Eventually.of_forall fun σ => hmeas σ m)
      (hnhds.mono fun σ hσ => Eventually.of_forall fun y => hbound σ hσ m y) hint
      (Eventually.of_forall fun y => ?_)
    have hP' := continuousAt_polyP (Y := fun j σ => Yf F0 F1 σ j y) (n := 2) (x₀ := 0)
      (fun j _ _ => continuousAt_Yf h.smooth_F0 h.smooth_F1 j y) m
    exact (Real.continuous_exp.continuousAt.comp (continuousAt_Yf h.smooth_F0 h.smooth_F1 0 y).neg).mul hP'
  · unfold Zf
    simp only [polyP_zero, mul_one]
    have hi : Integrable (fun y => Real.exp (-Yf F0 F1 σ 0 y)) volume := by
      refine hint.mono' (Real.continuous_exp.comp (continuous_Yf F0 F1 σ 0).neg).aestronglyMeasurable
        (Eventually.of_forall fun y => ?_)
      have := hbound σ hσ 0 y
      simpa [polyP_zero] using this
    rw [integral_pos_iff_support_of_nonneg (fun y => (Real.exp_pos _).le) hi]
    have : Function.support (fun y => Real.exp (-Yf F0 F1 σ 0 y)) = Set.univ :=
      Set.eq_univ_of_forall fun y => (Real.exp_pos _).ne'
    rw [this]
    exact Measure.measure_univ_pos.2 (NeZero.ne _)

end YMFlow.M2.Proofs.FixedField.S1
