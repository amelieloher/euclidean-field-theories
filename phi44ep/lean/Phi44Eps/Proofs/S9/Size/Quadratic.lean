module

public import Phi44Eps.Proofs.S9.Size.Family
public import Phi44Eps.Statements.S9.ObservationBounds
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# The quadratic form in the exponential moments

Paper `paper/phi44eps.tex`, lines 3057–3062: the bound of `⟨D'(z - ·), G D'(z - ·)⟩`, where `G` is the covariance of the field at zero source.

The paper estimates `G^{1/2}` applied to one heat kernel and uses the triangle inequality for the seminorm. Here the semigroup property is used instead: since the rows of `D'` are mixtures of heat kernels,
`⟨D'(z - ·), G D'(z - ·)⟩ = ∬ ∑_d G(d) p_{t+s-a/2}(d) dκ(t) dκ(s)` (`sum_quadratic_le`), and `∑_d G(d) p_τ(d) ≤ C τ^{(α-3)/2}` follows from the hypothesis on the balls by a sum over shells (`tsum_mul_le_of_ballMass`).
-/

public section

open MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.ObsSize

/-! ### Shells -/

/-- `∑_n (n+1)⁻²`. -/
private theorem summable_shell : Summable fun n : ℕ => (((n : ℝ) + 1) ^ 2)⁻¹ := by
  have h := (summable_nat_add_iff 1).2 (Real.summable_nat_pow_inv.2 one_lt_two)
  exact h.congr fun n => by push_cast; ring

/-- The hypothesis on the balls gives the sum of `G` against a function that decays like `(1 + ρ/s)⁻⁴`. The constant is absolute. -/
theorem tsum_mul_le_of_ballMass : ∃ C > (0 : ℝ), ∀ {X : Type} {ε C₁ : ℝ} {ρ G q : X → ℝ}, 0 ≤ ε → ε ≤ 1 / 5 → (∀ x, 0 ≤ ρ x) → HasBallMass ε C₁ ρ G →
    ∀ {s b : ℝ}, 1 ≤ s → 0 ≤ b → (∀ x, q x ≤ b * ((1 + ρ x / s) ^ 4)⁻¹) →
      ∑' x, ENNReal.ofReal (q x) * ENNReal.ofReal (G x) ≤ ENNReal.ofReal (C * |C₁| * b * s ^ alphaExp ε) := by
  classical
  refine ⟨1 + ∑' n : ℕ, (((n : ℝ) + 1) ^ 2)⁻¹, by
    have h : 0 ≤ ∑' n : ℕ, (((n : ℝ) + 1) ^ 2)⁻¹ := tsum_nonneg fun n => by positivity
    linarith, ?_⟩
  intro X ε C₁ ρ G q hε hε1 hρ hG s b hs hb hq
  have hs0 : 0 < s := by linarith
  have hα : alphaExp ε ≤ 2 := by unfold alphaExp; linarith
  let c : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal (b * (((n : ℝ) + 1) ^ 4)⁻¹)
  have h1 (x : X) : ENNReal.ofReal (q x) * ENNReal.ofReal (G x) ≤ ∑' n : ℕ, c n * {x | ρ x ≤ ((n : ℝ) + 1) * s}.indicator (fun x => ENNReal.ofReal (G x)) x := by
    refine le_trans ?_ (ENNReal.le_tsum ⌊ρ x / s⌋₊)
    have h2 : 0 ≤ ρ x / s := div_nonneg (hρ x) hs0.le
    have h3 : x ∈ {x' | ρ x' ≤ ((⌊ρ x / s⌋₊ : ℝ) + 1) * s} := ((div_lt_iff₀ hs0).1 (Nat.lt_floor_add_one (ρ x / s))).le
    rw [Set.indicator_of_mem h3]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ((hq x).trans (mul_le_mul_of_nonneg_left ?_ hb))) _
    have h4 : (⌊ρ x / s⌋₊ : ℝ) + 1 ≤ 1 + ρ x / s := by linarith [Nat.floor_le h2]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) h4 4)
  have h2 (n : ℕ) : ∑' x, {x | ρ x ≤ ((n : ℝ) + 1) * s}.indicator (fun x => ENNReal.ofReal (G x)) x ≤ ENNReal.ofReal (|C₁| * (((n : ℝ) + 1) ^ 2 * s ^ alphaExp ε)) := by
    have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) n; linarith
    have h3 := hG (((n : ℝ) + 1) * s) (by nlinarith)
    rw [← tsum_subtype]
    refine h3.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [Real.mul_rpow (by linarith) hs0.le]
    have h4 : ((n : ℝ) + 1) ^ alphaExp ε ≤ ((n : ℝ) + 1) ^ 2 := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hn (by push_cast; exact hα)
    exact mul_le_mul (le_abs_self _) (mul_le_mul_of_nonneg_right h4 (by positivity)) (by positivity) (abs_nonneg _)
  calc ∑' x, ENNReal.ofReal (q x) * ENNReal.ofReal (G x)
      ≤ ∑' x, ∑' n : ℕ, c n * {x | ρ x ≤ ((n : ℝ) + 1) * s}.indicator (fun x => ENNReal.ofReal (G x)) x := ENNReal.tsum_le_tsum h1
    _ = ∑' n : ℕ, c n * ∑' x, {x | ρ x ≤ ((n : ℝ) + 1) * s}.indicator (fun x => ENNReal.ofReal (G x)) x := by
      rw [ENNReal.tsum_comm]
      simp only [ENNReal.tsum_mul_left]
    _ ≤ ∑' n : ℕ, ENNReal.ofReal (|C₁| * b * s ^ alphaExp ε * (((n : ℝ) + 1) ^ 2)⁻¹) := by
      refine ENNReal.tsum_le_tsum fun n => (mul_le_mul_right (h2 n) _).trans_eq ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp
    _ = ENNReal.ofReal (|C₁| * b * s ^ alphaExp ε * ∑' n : ℕ, (((n : ℝ) + 1) ^ 2)⁻¹) := by
      rw [← tsum_mul_left, ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) (summable_shell.mul_left _)]
    _ ≤ _ := by
      refine ENNReal.ofReal_le_ofReal ?_
      have : 0 ≤ |C₁| * b * s ^ alphaExp ε := by positivity
      linarith

/-! ### The quadratic form -/

variable {X : Type} [AddCommGroup X] [Countable X] {p : ℝ → X → ℝ} {κ : Measure ℝ} [IsFiniteMeasure κ] {a : ℝ}

/-- `D' * D' = ∬ p_{t+s-a/2} dκ dκ`. -/
private theorem tsum_mix_mul_mix (hp : HeatFamily p) (hκ : ∀ᵐ t ∂κ, a ≤ t) (ha : 0 ≤ a) (d : X) :
    ∑' w, ENNReal.ofReal (mix κ p (a / 4) w) * ENNReal.ofReal (mix κ p (a / 4) (d - w)) = ∫⁻ t, ∫⁻ s, ENNReal.ofReal (p (s - (a / 4 - (t - a / 4))) d) ∂κ ∂κ := by
  have h4 : a / 4 ≤ a := by linarith
  calc _ = ∑' w, ∫⁻ t, ENNReal.ofReal (p (t - a / 4) w) * ENNReal.ofReal (mix κ p (a / 4) (d - w)) ∂κ := by
        refine tsum_congr fun w => ?_
        rw [ofReal_mix hp hκ h4 w, lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    _ = ∫⁻ t, ∑' w, ENNReal.ofReal (p (t - a / 4) w) * ENNReal.ofReal (mix κ p (a / 4) (d - w)) ∂κ :=
        (lintegral_tsum fun w => ((hp.measurable _ w).ennreal_ofReal.mul_const _).aemeasurable).symm
    _ = _ := lintegral_congr_ae (hκ.mono fun t ht => by
        simp only
        rw [tsum_conv_mix hp hκ h4 (by linarith), ofReal_mix hp hκ (by linarith)])

/-- **The quadratic form** `⟨D'(z - ·), G D'(z - ·)⟩ ≤ κ(ℝ)² sup_{τ ≥ a} ∑_d G(d) p_τ(d)`, on every finite set. -/
theorem sum_quadratic_le (hp : HeatFamily p) (hκ : ∀ᵐ t ∂κ, a ≤ t) (ha : 0 ≤ a) {G : X → ℝ} (hG : ∀ x, 0 ≤ G x) {S : ℝ} (hS : 0 ≤ S)
    (h2 : ∀ τ, a ≤ τ → ∑' x, ENNReal.ofReal (p τ x) * ENNReal.ofReal (G x) ≤ ENNReal.ofReal S) (z : X) (s : Finset X) :
    ∑ y ∈ s, ∑ y' ∈ s, mix κ p (a / 4) (z - y) * G (y - y') * mix κ p (a / 4) (z - y') ≤ κ.real Set.univ ^ 2 * S := by
  have h4 : a / 4 ≤ a := by linarith
  have hD (x : X) : 0 ≤ mix κ p (a / 4) x := mix_nonneg hp hκ h4 x
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ENNReal.ofReal_sum_of_nonneg fun y _ => Finset.sum_nonneg fun y' _ => mul_nonneg (mul_nonneg (hD _) (hG _)) (hD _)]
  have e1 (y : X) : ENNReal.ofReal (∑ y' ∈ s, mix κ p (a / 4) (z - y) * G (y - y') * mix κ p (a / 4) (z - y')) =
      ∑ y' ∈ s, ENNReal.ofReal (mix κ p (a / 4) (z - y)) * ENNReal.ofReal (G (y - y')) * ENNReal.ofReal (mix κ p (a / 4) (z - y')) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun y' _ => mul_nonneg (mul_nonneg (hD _) (hG _)) (hD _)]
    exact Finset.sum_congr rfl fun y' _ => by rw [ENNReal.ofReal_mul (mul_nonneg (hD _) (hG _)), ENNReal.ofReal_mul (hD _)]
  simp only [e1]
  calc _ ≤ ∑' y, ∑' y', ENNReal.ofReal (mix κ p (a / 4) (z - y)) * ENNReal.ofReal (G (y - y')) * ENNReal.ofReal (mix κ p (a / 4) (z - y')) :=
        (Finset.sum_le_sum fun y _ => ENNReal.sum_le_tsum s).trans (ENNReal.sum_le_tsum s)
    _ = ∑' y, ∑' d, ENNReal.ofReal (G d) * (ENNReal.ofReal (mix κ p (a / 4) (z - y)) * ENNReal.ofReal (mix κ p (a / 4) (d - (y - z)))) := by
        refine tsum_congr fun y => ?_
        rw [← (Equiv.subLeft y).tsum_eq]
        refine tsum_congr fun d => ?_
        simp only [Equiv.subLeft_apply]
        rw [show y - (y - d) = d by abel, show z - (y - d) = d - (y - z) by abel]
        ring
    _ = ∑' d, ENNReal.ofReal (G d) * ∑' w, ENNReal.ofReal (mix κ p (a / 4) w) * ENNReal.ofReal (mix κ p (a / 4) (d - w)) := by
        rw [ENNReal.tsum_comm]
        refine tsum_congr fun d => ?_
        rw [ENNReal.tsum_mul_left, ← (Equiv.subRight z).tsum_eq fun w => ENNReal.ofReal (mix κ p (a / 4) w) * ENNReal.ofReal (mix κ p (a / 4) (d - w))]
        congr 1
        refine tsum_congr fun y => ?_
        simp only [Equiv.subRight_apply]
        rw [← mix_even hp (y - z), neg_sub]
    _ = ∑' d, ∫⁻ t, ∫⁻ s, ENNReal.ofReal (p (s - (a / 4 - (t - a / 4))) d) * ENNReal.ofReal (G d) ∂κ ∂κ := by
        refine tsum_congr fun d => ?_
        rw [tsum_mix_mul_mix hp hκ ha, mul_comm, ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
        exact lintegral_congr fun t => (lintegral_mul_const' _ _ ENNReal.ofReal_ne_top).symm
    _ = ∫⁻ t, ∫⁻ s, ∑' d, ENNReal.ofReal (p (s - (a / 4 - (t - a / 4))) d) * ENNReal.ofReal (G d) ∂κ ∂κ := by
        have hm (d : X) : Measurable fun q : ℝ × ℝ => ENNReal.ofReal (p (q.2 - (a / 4 - (q.1 - a / 4))) d) * ENNReal.ofReal (G d) :=
          ((hp.cont d).comp (by fun_prop : Continuous fun q : ℝ × ℝ => q.2 - (a / 4 - (q.1 - a / 4)))).measurable.ennreal_ofReal.mul_const _
        rw [← lintegral_tsum fun d => (hm d).lintegral_prod_right'.aemeasurable]
        exact lintegral_congr fun t => (lintegral_tsum fun d => ((hm d).comp measurable_prodMk_left).aemeasurable).symm
    _ ≤ ∫⁻ _, ∫⁻ _, ENNReal.ofReal S ∂κ ∂κ := by
        refine lintegral_mono_ae (hκ.mono fun t ht => lintegral_mono_ae (hκ.mono fun s hs => h2 _ ?_))
        linarith
    _ = _ := by
        rw [lintegral_const, lintegral_const, ENNReal.ofReal_mul (by positivity), pow_two, ENNReal.ofReal_mul measureReal_nonneg, ofReal_measureReal]
        ring

end Phi44Eps.Proofs.ObsSize
