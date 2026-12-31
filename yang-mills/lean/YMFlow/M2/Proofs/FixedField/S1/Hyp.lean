module

public import YMFlow.M2.Proofs.FixedField.S1.Taylor
public import YMFlow.Lib.Taylor.Taylor26

/-!
# l.fixedfield, Step 1: the hypotheses of Laplace's estimate, uniformly in a parameter

The exponent `Ys σ s z = s^{-2} F0(σ, s z) + F1(σ, s z) + s² χ_s(σ, s z)` with `F0` of class `C⁵` and `F1` of class
`C³` at `(0,0)`, `F0(σ,0) = F1(σ,0) = 0`, `D_aF0(σ,0) = 0`, `F0(σ,a) ≥ c|a|²` on the region `R σ` (which contains a
ball), `F1`, `χ` bounded on it and `|χ_s(σ,a)| ≤ M|a|` near `0`. Then `LapHyp 2` holds with the polynomials
`Y_0 = T²F0`, `Y_1 = T³F0 + T¹F1`, `Y_2 = T⁴F0 + T²F1` (`T^k f(σ)(z) = D^k f(σ,0)[(0,z)^k]/k!`), with constants
which do not depend on `σ` small.
-/

@[expose] public section

noncomputable section

open YMFlow.Lib.Laplace (LapHyp)
open YMFlow.Lib.Taylor (abs_iteratedFDeriv_diag_le pow_le_one_add_pow)

namespace YMFlow.M2.Proofs.FixedField.S1

open Finset MeasureTheory

variable {ι : Type} [Fintype ι]

/-- `T^k f(σ)(z) = D^k f(σ,0)[(0,z),…,(0,z)]/k!`. -/
def tk (f : ℝ × EuclideanSpace ℝ ι → ℝ) (k : ℕ) (σ : ℝ) (z : EuclideanSpace ℝ ι) : ℝ :=
  iteratedFDeriv ℝ k f (σ, 0) (fun _ => ((0 : ℝ), z)) / (Nat.factorial k)

/-- The exponent. -/
def Ysf (F0 F1 : ℝ × EuclideanSpace ℝ ι → ℝ) (χ : ℝ → ℝ × EuclideanSpace ℝ ι → ℝ) (σ s : ℝ) (z : EuclideanSpace ℝ ι) : ℝ :=
  (s ^ 2)⁻¹ * F0 (σ, s • z) + F1 (σ, s • z) + s ^ 2 * χ s (σ, s • z)

/-- The coefficients `Y_0, Y_1, Y_2`. -/
def Yf (F0 F1 : ℝ × EuclideanSpace ℝ ι → ℝ) (σ : ℝ) : ℕ → EuclideanSpace ℝ ι → ℝ
  | 0 => tk F0 2 σ
  | 1 => fun z => tk F0 3 σ z + tk F1 1 σ z
  | 2 => fun z => tk F0 4 σ z + tk F1 2 σ z
  | _ => fun _ => 0

/-- The scaled region. -/
def Sf (R : ℝ → Set (EuclideanSpace ℝ ι)) (σ s : ℝ) : Set (EuclideanSpace ℝ ι) := {z | s • z ∈ R σ}

theorem norm_zero_pair (z : EuclideanSpace ℝ ι) : ‖((0 : ℝ), z)‖ = ‖z‖ := by
  simp [Prod.norm_def]

theorem tk_smul (f : ℝ × EuclideanSpace ℝ ι → ℝ) (k : ℕ) (σ s : ℝ) (z : EuclideanSpace ℝ ι) : tk f k σ (s • z) = s ^ k * tk f k σ z := by
  unfold tk
  have : (fun _ : Fin k => ((0 : ℝ), s • z)) = fun _ => s • ((0 : ℝ), z) := by
    funext _; simp
  rw [this, ContinuousMultilinearMap.map_smul_univ]
  simp [Finset.prod_const, mul_div_assoc]

theorem continuous_tk (f : ℝ × EuclideanSpace ℝ ι → ℝ) (k : ℕ) (σ : ℝ) : Continuous (tk f k σ) := by
  unfold tk
  refine Continuous.div_const ?_ _
  exact (iteratedFDeriv ℝ k f (σ, 0)).cont.comp
    (continuous_pi fun _ => continuous_const.prodMk continuous_id)

theorem abs_tk_le (f : ℝ × EuclideanSpace ℝ ι → ℝ) (k : ℕ) (σ : ℝ) (z : EuclideanSpace ℝ ι) :
    |tk f k σ z| ≤ ‖iteratedFDeriv ℝ k f (σ, 0)‖ * ‖z‖ ^ k := by
  unfold tk
  rw [abs_div]
  have h1 := abs_iteratedFDeriv_diag_le f k (σ, 0) ((0 : ℝ), z)
  rw [norm_zero_pair] at h1
  have h3 : (1 : ℝ) ≤ |((Nat.factorial k : ℕ) : ℝ)| := by
    rw [abs_of_pos (by positivity)]; exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero _)
  calc |iteratedFDeriv ℝ k f (σ, 0) fun _ => ((0 : ℝ), z)| / |((Nat.factorial k : ℕ) : ℝ)|
      ≤ |iteratedFDeriv ℝ k f (σ, 0) fun _ => ((0 : ℝ), z)| / 1 :=
        div_le_div_of_nonneg_left (abs_nonneg _) one_pos h3
    _ ≤ _ := by rw [div_one]; exact h1

/-- The Taylor expansion of `f(σ, s z)` in `s`. -/
theorem taylor_pair {f : ℝ × EuclideanSpace ℝ ι → ℝ} (m : ℕ) (hf : ContDiffAt ℝ (m + 1) f 0) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ C : ℝ, 0 ≤ C ∧
      (∀ σ, |σ| ≤ 2 * ρ → ∀ k, k ≤ m + 1 → ‖iteratedFDeriv ℝ k f (σ, 0)‖ ≤ C) ∧
      (∀ σ, |σ| ≤ 2 * ρ → ∀ k, k ≤ m + 1 → ContDiffAt ℝ k f (σ, 0)) ∧
      ∀ σ, |σ| ≤ ρ → ∀ s z, 0 ≤ s → s * ‖z‖ ≤ ρ →
        |f (σ, s • z) - ∑ k ∈ range (m + 1), s ^ k * tk f k σ z| ≤ C * (s ^ (m + 1) * ‖z‖ ^ (m + 1)) := by
  obtain ⟨ρ, hρ, C, hC, hat, hbd, htay⟩ := exists_taylor_unif m hf
  have hn : ∀ σ : ℝ, ‖((σ, (0 : EuclideanSpace ℝ ι)) : ℝ × EuclideanSpace ℝ ι) - 0‖ = |σ| := by
    intro σ; simp [Prod.norm_def]
  refine ⟨ρ, hρ, C, hC, fun σ hσ k hk => hbd _ (by rw [hn]; exact hσ) k hk,
    fun σ hσ k hk => (hat _ (by rw [hn]; exact hσ)).of_le (by exact_mod_cast hk), ?_⟩
  intro σ hσ s z hs hsz
  have hv : ‖((0 : ℝ), s • z)‖ ≤ ρ := by
    rw [norm_zero_pair, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs]; exact hsz
  have h := htay (σ, 0) (by rw [hn]; exact hσ) ((0 : ℝ), s • z) hv
  have he : ((σ, (0 : EuclideanSpace ℝ ι)) : ℝ × EuclideanSpace ℝ ι) + ((0 : ℝ), s • z) = (σ, s • z) := by simp
  rw [he] at h
  have hs' : ∀ k ∈ range (m + 1), iteratedFDeriv ℝ k f (σ, 0) (fun _ => ((0 : ℝ), s • z)) / (Nat.factorial k) =
      s ^ k * tk f k σ z := by
    intro k _
    rw [← tk_smul]; rfl
  rw [Finset.sum_congr rfl hs', norm_zero_pair, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs,
    mul_pow] at h
  exact h

/-- The data of the exponent. -/
structure ExpData (F0 F1 : ℝ × EuclideanSpace ℝ ι → ℝ) (χ : ℝ → ℝ × EuclideanSpace ℝ ι → ℝ) (R : ℝ → Set (EuclideanSpace ℝ ι)) (σ₀ ρ₀ c M : ℝ) : Prop where
  σ₀_pos : 0 < σ₀
  ρ₀_pos : 0 < ρ₀
  c_pos : 0 < c
  M_nonneg : 0 ≤ M
  smooth_F0 : ContDiffAt ℝ 5 F0 0
  smooth_F1 : ContDiffAt ℝ 3 F1 0
  F0_zero : ∀ σ, |σ| ≤ σ₀ → F0 (σ, 0) = 0
  F1_zero : ∀ σ, |σ| ≤ σ₀ → F1 (σ, 0) = 0
  F0_crit : ∀ σ, |σ| ≤ σ₀ → ∀ z, tk F0 1 σ z = 0
  coer0 : ∀ σ, |σ| ≤ σ₀ → ∀ z, c * ‖z‖ ^ 2 ≤ tk F0 2 σ z
  ball_sub : ∀ σ, |σ| ≤ σ₀ → ∀ a : EuclideanSpace ℝ ι, ‖a‖ ≤ ρ₀ → a ∈ R σ
  coer : ∀ σ, |σ| ≤ σ₀ → ∀ a ∈ R σ, c * ‖a‖ ^ 2 ≤ F0 (σ, a)
  bound_F1 : ∀ σ, |σ| ≤ σ₀ → ∀ a ∈ R σ, |F1 (σ, a)| ≤ M
  bound_χ : ∀ σ, |σ| ≤ σ₀ → ∀ s, 0 < s → s ≤ 1 → ∀ a ∈ R σ, |χ s (σ, a)| ≤ M
  small_χ : ∀ σ, |σ| ≤ σ₀ → ∀ s, 0 < s → s ≤ 1 → ∀ a : EuclideanSpace ℝ ι, ‖a‖ ≤ ρ₀ → |χ s (σ, a)| ≤ M * ‖a‖
  meas : ∀ σ, |σ| ≤ σ₀ → ∀ s, 0 < s → s ≤ 1 →
    AEStronglyMeasurable ((Sf R σ s).indicator fun z => Real.exp (-Ysf F0 F1 χ σ s z)) volume

theorem tk_zero (f : ℝ × EuclideanSpace ℝ ι → ℝ) (σ : ℝ) (z : EuclideanSpace ℝ ι) : tk f 0 σ z = f (σ, 0) := by
  simp [tk]

/-- **`LapHyp 2` from the data of the exponent.** -/
theorem lapHyp_of_data {F0 F1 : ℝ × EuclideanSpace ℝ ι → ℝ} {χ : ℝ → ℝ × EuclideanSpace ℝ ι → ℝ}
    {R : ℝ → Set (EuclideanSpace ℝ ι)} {σ₀ ρ₀ c M : ℝ} (h : ExpData F0 F1 χ R σ₀ ρ₀ c M) :
    ∃ C₀ C₁ C₂ ρ σ₁ : ℝ, 0 < ρ ∧ 0 < σ₁ ∧ σ₁ ≤ σ₀ ∧ ∀ σ, |σ| ≤ σ₁ →
      LapHyp 2 c C₀ C₁ C₂ ρ 1 (Ysf F0 F1 χ σ) (Yf F0 F1 σ) (Sf R σ) := by
  obtain ⟨ρφ, hρφ, Cφ, hCφ, hbφ, -, htφ⟩ := taylor_pair 4 (by exact_mod_cast h.smooth_F0)
  obtain ⟨ρψ, hρψ, Cψ, hCψ, hbψ, -, htψ⟩ := taylor_pair 2 (by exact_mod_cast h.smooth_F1)
  have hM := h.M_nonneg
  set σ₁ := min σ₀ (min ρφ ρψ) with hσ₁
  set ρ := min ρ₀ (min ρφ ρψ) with hρ
  have hσ₁0 : 0 < σ₁ := lt_min h.σ₀_pos (lt_min hρφ hρψ)
  have hρ0 : 0 < ρ := lt_min h.ρ₀_pos (lt_min hρφ hρψ)
  refine ⟨2 * M, Cφ + Cψ, Cφ + Cψ + M, ρ, σ₁, hρ0, hσ₁0, min_le_left _ _, fun σ hσ => ?_⟩
  have hσ0 : |σ| ≤ σ₀ := hσ.trans (min_le_left _ _)
  have hσφ : |σ| ≤ ρφ := hσ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hσψ : |σ| ≤ ρψ := hσ.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hσφ2 : |σ| ≤ 2 * ρφ := by linarith
  have hσψ2 : |σ| ≤ 2 * ρψ := by linarith
  have hT : ∀ (f : ℝ × EuclideanSpace ℝ ι → ℝ) (C : ℝ), (∀ k, k ≤ 4 → ‖iteratedFDeriv ℝ k f (σ, 0)‖ ≤ C) →
      ∀ k, k ≤ 4 → ∀ z, |tk f k σ z| ≤ C * ‖z‖ ^ k := fun f C hC k hk z =>
    (abs_tk_le f k σ z).trans (mul_le_mul_of_nonneg_right (hC k hk) (pow_nonneg (norm_nonneg _) _))
  have hTφ := hT F0 Cφ fun k hk => hbφ σ hσφ2 k (by omega)
  have hTψ : ∀ k, k ≤ 3 → ∀ z, |tk F1 k σ z| ≤ Cψ * ‖z‖ ^ k := fun k hk z =>
    (abs_tk_le F1 k σ z).trans (mul_le_mul_of_nonneg_right (hbψ σ hσψ2 k hk) (pow_nonneg (norm_nonneg _) _))
  refine ⟨fun y => ?_, fun j hj => ?_, fun j hj1 hj2 y => ?_, fun s hs hs1 y hsy => ?_,
    fun s hs hs1 y hy => ?_, fun s hs hs1 => h.meas σ hσ0 s hs hs1⟩
  · have := h.coer0 σ hσ0 y
    simp only [Yf]
    linarith
  · interval_cases j
    · exact continuous_tk _ _ _
    · exact (continuous_tk _ _ _).add (continuous_tk _ _ _)
    · exact (continuous_tk _ _ _).add (continuous_tk _ _ _)
  · have hy0 := norm_nonneg y
    interval_cases j
    · simp only [Yf]
      have h1 := hTφ 3 (by norm_num) y
      have h2 := hTψ 1 (by norm_num) y
      have h3 : ‖y‖ ^ 3 ≤ (1 + ‖y‖) ^ (1 + 2) := pow_le_one_add_pow hy0 (by norm_num)
      have h4 : ‖y‖ ^ 1 ≤ (1 + ‖y‖) ^ (1 + 2) := pow_le_one_add_pow hy0 (by norm_num)
      calc |tk F0 3 σ y + tk F1 1 σ y| ≤ |tk F0 3 σ y| + |tk F1 1 σ y| := abs_add_le _ _
        _ ≤ Cφ * ‖y‖ ^ 3 + Cψ * ‖y‖ ^ 1 := add_le_add h1 h2
        _ ≤ Cφ * (1 + ‖y‖) ^ (1 + 2) + Cψ * (1 + ‖y‖) ^ (1 + 2) :=
          add_le_add (mul_le_mul_of_nonneg_left h3 hCφ) (mul_le_mul_of_nonneg_left h4 hCψ)
        _ = _ := by ring
    · simp only [Yf]
      have h1 := hTφ 4 (by norm_num) y
      have h2 := hTψ 2 (by norm_num) y
      have h3 : ‖y‖ ^ 4 ≤ (1 + ‖y‖) ^ (2 + 2) := pow_le_one_add_pow hy0 (by norm_num)
      have h4 : ‖y‖ ^ 2 ≤ (1 + ‖y‖) ^ (2 + 2) := pow_le_one_add_pow hy0 (by norm_num)
      calc |tk F0 4 σ y + tk F1 2 σ y| ≤ |tk F0 4 σ y| + |tk F1 2 σ y| := abs_add_le _ _
        _ ≤ Cφ * ‖y‖ ^ 4 + Cψ * ‖y‖ ^ 2 := add_le_add h1 h2
        _ ≤ Cφ * (1 + ‖y‖) ^ (2 + 2) + Cψ * (1 + ‖y‖) ^ (2 + 2) :=
          add_le_add (mul_le_mul_of_nonneg_left h3 hCφ) (mul_le_mul_of_nonneg_left h4 hCψ)
        _ = _ := by ring
  · have hy0 := norm_nonneg y
    have hsy' : s * ‖y‖ ≤ ρ := le_trans (by nlinarith) hsy
    have hsyn : ‖s • y‖ ≤ ρ₀ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs]; exact hsy'.trans (min_le_left _ _)
    refine ⟨h.ball_sub σ hσ0 _ hsyn, ?_⟩
    have eφ := htφ σ hσφ s y hs.le (hsy'.trans ((min_le_right _ _).trans (min_le_left _ _)))
    have eψ := htψ σ hσψ s y hs.le (hsy'.trans ((min_le_right _ _).trans (min_le_right _ _)))
    have eχ := h.small_χ σ hσ0 s hs hs1 _ hsyn
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs] at eχ
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, tk_zero, h.F0_zero σ hσ0,
      h.F1_zero σ hσ0, h.F0_crit σ hσ0, zero_add, mul_zero] at eφ eψ
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Yf, Ysf]
    have hs2 : (s ^ 2)⁻¹ * s ^ 2 = 1 := inv_mul_cancel₀ (by positivity)
    set e1 := F0 (σ, s • y) - (s ^ 2 * tk F0 2 σ y + s ^ 3 * tk F0 3 σ y + s ^ 4 * tk F0 4 σ y)
    set e2 := F1 (σ, s • y) - (s ^ 1 * tk F1 1 σ y + s ^ 2 * tk F1 2 σ y)
    have key : (s ^ 2)⁻¹ * F0 (σ, s • y) + F1 (σ, s • y) + s ^ 2 * χ s (σ, s • y) -
        (s ^ 0 * tk F0 2 σ y + s ^ 1 * (tk F0 3 σ y + tk F1 1 σ y) +
          s ^ 2 * (tk F0 4 σ y + tk F1 2 σ y)) = (s ^ 2)⁻¹ * e1 + e2 + s ^ 2 * χ s (σ, s • y) := by
      simp only [e1, e2]
      field_simp
      ring
    rw [key]
    have hs3 : (s ^ 2)⁻¹ * (Cφ * (s ^ (4 + 1) * ‖y‖ ^ (4 + 1))) = s ^ 3 * (Cφ * ‖y‖ ^ 5) := by
      field_simp
      ring
    have hb1 : |(s ^ 2)⁻¹ * e1| ≤ s ^ 3 * (Cφ * ‖y‖ ^ 5) := by
      rw [abs_mul, abs_of_pos (by positivity), ← hs3]
      exact mul_le_mul_of_nonneg_left eφ (by positivity)
    have hb3 : |s ^ 2 * χ s (σ, s • y)| ≤ s ^ 3 * (M * ‖y‖) := by
      rw [abs_mul, abs_of_pos (by positivity)]
      calc s ^ 2 * |χ s (σ, s • y)| ≤ s ^ 2 * (M * (s * ‖y‖)) :=
            mul_le_mul_of_nonneg_left eχ (by positivity)
        _ = _ := by ring
    have hy5 : ‖y‖ ^ 5 ≤ (1 + ‖y‖) ^ (2 + 3) := pow_le_one_add_pow hy0 (by norm_num)
    have hy3 : ‖y‖ ^ 3 ≤ (1 + ‖y‖) ^ (2 + 3) := pow_le_one_add_pow hy0 (by norm_num)
    have hy1 : ‖y‖ ^ 1 ≤ (1 + ‖y‖) ^ (2 + 3) := pow_le_one_add_pow hy0 (by norm_num)
    have hs3p : 0 ≤ s ^ 3 := by positivity
    calc |(s ^ 2)⁻¹ * e1 + e2 + s ^ 2 * χ s (σ, s • y)|
        ≤ |(s ^ 2)⁻¹ * e1| + |e2| + |s ^ 2 * χ s (σ, s • y)| := abs_add_three _ _ _
      _ ≤ s ^ 3 * (Cφ * ‖y‖ ^ 5) + Cψ * (s ^ (2 + 1) * ‖y‖ ^ (2 + 1)) + s ^ 3 * (M * ‖y‖) :=
          add_le_add (add_le_add hb1 eψ) hb3
      _ = s ^ 3 * (Cφ * ‖y‖ ^ 5 + Cψ * ‖y‖ ^ 3 + M * ‖y‖ ^ 1) := by ring
      _ ≤ s ^ 3 * (Cφ * (1 + ‖y‖) ^ (2 + 3) + Cψ * (1 + ‖y‖) ^ (2 + 3) + M * (1 + ‖y‖) ^ (2 + 3)) := by
          gcongr
      _ = (Cφ + Cψ + M) * s ^ (2 + 1) * (1 + ‖y‖) ^ (2 + 3) := by ring
  · have hc := h.coer σ hσ0 _ hy
    have hψb := h.bound_F1 σ hσ0 _ hy
    have hχb := h.bound_χ σ hσ0 s hs hs1 _ hy
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs, mul_pow] at hc
    simp only [Ysf]
    have h1 : c * ‖y‖ ^ 2 ≤ (s ^ 2)⁻¹ * F0 (σ, s • y) := by
      rw [le_inv_mul_iff₀ (by positivity)]; linarith
    have h2 : -M ≤ F1 (σ, s • y) := by linarith [abs_le.1 hψb]
    have h3 : -M ≤ s ^ 2 * χ s (σ, s • y) := by
      have : |s ^ 2 * χ s (σ, s • y)| ≤ M := by
        rw [abs_mul, abs_of_pos (by positivity)]
        calc s ^ 2 * |χ s (σ, s • y)| ≤ 1 * M := mul_le_mul (pow_le_one₀ hs.le hs1) hχb
              (abs_nonneg _) zero_le_one
          _ = M := one_mul M
      linarith [abs_le.1 this]
    linarith

end YMFlow.M2.Proofs.FixedField.S1
