module

public import Phi44Eps.Proofs.S9.Size.Chain
import Phi44Eps.Proofs.S9.Size.Quadratic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# The heat kernels at all lengths

`HeatBounds` contains the bounds of the heat kernels of `ℤ³` or of a torus at the times `s² ≥ 1` (e.ferro.heat, line 970). Here the bounds that the proof of Lemma 9.9 uses are deduced from them: those of `K_{r/2}` and its differences
(`HeatBounds.siteKernels`), the sum against a covariance (`exists_ball_le`; `paper/phi44eps.tex`, lines 3057–3062) and the first moment (`HeatBounds.growth_le`).

For `1 ≤ r < 2` the time `r²/4` of `K_{r/2}` is smaller than one, and the paper's bounds of the heat kernel do not apply. In this range `p_t(x) ≤ p_{t+1}(x)/p_1(0)`, by the semigroup property.
-/

public section

open scoped ENNReal

namespace Phi44Eps.Proofs.ObsSize

/-- Bounds of the heat kernels of a group of sites at the times `s² ≥ 1`. `L` is the set of lengths for which the kernels decay as on `ℤ³`; on a torus these are the lengths up to the side. -/
structure HeatBounds {X : Type} [AddCommGroup X] (p : ℝ → X → ℝ) (ρ : X → ℝ) (e : Fin 3 → X) (c W : ℝ) (D : ℕ → ℝ) (L : ℝ → Prop) : Prop where
  family : HeatFamily p
  dist_nonneg : ∀ x, 0 ≤ ρ x
  dist_step : ∀ k x, ρ x ≤ ρ (x + e k) + 1
  const_nonneg : ∀ M, 0 ≤ D M
  origin_pos : 0 < c
  origin : c ≤ p 1 0
  length_mono : ∀ s r, s ≤ r → L r → L s
  weight : ∀ M s, 1 ≤ s → ∀ x, p (s ^ 2) x ≤ D M * ((1 + ρ x / s) ^ M)⁻¹
  first : ∀ s, 1 ≤ s → ∑' x, ENNReal.ofReal (p (s ^ 2) x * (1 + ρ x / s)) ≤ ENNReal.ofReal W
  differences : ∀ M dirs, dirs.length ≤ 2 → ∀ s, 1 ≤ s → L s → ∀ x, |gdiffs e dirs (p (s ^ 2)) x| ≤ D M * (s ^ (3 + dirs.length))⁻¹ * ((1 + ρ x / s) ^ M)⁻¹
  far : ∀ r, 1 ≤ r → L r → ∀ s, r ≤ s → ∃ s', r ≤ s' ∧ ∀ x, p (s ^ 2) x ≤ D 4 * (s' ^ 3)⁻¹ * ((1 + ρ x / s') ^ 4)⁻¹
  riemann : ∀ s, 1 ≤ s → ∑' x, ENNReal.ofReal ((1 + ρ x / s) ^ 6)⁻¹ ≤ ENNReal.ofReal (64 * s ^ 3)

/-- The constant of the decay of the kernels of `K_{r/2}` and its differences. -/
@[expose] noncomputable def decayConst (c : ℝ) (D : ℕ → ℝ) (M : ℕ) : ℝ := 32 * D M + 32 * (c⁻¹ * D M * 2 ^ M * (1 + 2 ^ M) ^ 2)

namespace HeatBounds

variable {X : Type} [AddCommGroup X] {p : ℝ → X → ℝ} {ρ : X → ℝ} {e : Fin 3 → X} {c W : ℝ} {D : ℕ → ℝ} {L : ℝ → Prop} (hb : HeatBounds p ρ e c W D L)
include hb

/-- A heat kernel is bounded by a constant multiple of the kernel at a time that is larger by one. -/
private theorem le_succ {t : ℝ} (ht : 0 ≤ t) (x : X) : p t x ≤ c⁻¹ * p (1 + t) x := by
  have h := le_hasSum (hb.family.conv 1 t zero_le_one ht x) 0 fun y _ => mul_nonneg (hb.family.nonneg 1 zero_le_one y) (hb.family.nonneg t ht _)
  rw [sub_zero] at h
  have h1 := (mul_le_mul_of_nonneg_right hb.origin (hb.family.nonneg t ht x)).trans h
  rw [← div_eq_inv_mul, le_div_iff₀ hb.origin_pos]
  linarith

/-- The supremum of the heat kernel decreases with the time. -/
private theorem le_of_le {s t A : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (h : ∀ x, p s x ≤ A) (x : X) : p t x ≤ A := by
  have ht : 0 ≤ t - s := by linarith
  have h1 := hb.family.conv (t - s) s ht hs x
  rw [sub_add_cancel] at h1
  have h2 := hasSum_le (fun y => mul_le_mul_of_nonneg_left (h (x - y)) (hb.family.nonneg _ ht y)) h1 ((hb.family.hasSum_one _ ht).mul_right A)
  rwa [one_mul] at h2

/-- The differences of a function that decays. -/
private theorem gdiffs_le {r A : ℝ} (hr : 1 ≤ r) (M : ℕ) {f : X → ℝ} (h : ∀ x, |f x| ≤ A * ((1 + ρ x / r) ^ M)⁻¹) (dirs : List (Fin 3)) (x : X) :
    |gdiffs e dirs f x| ≤ A * (1 + 2 ^ M) ^ dirs.length * ((1 + ρ x / r) ^ M)⁻¹ := by
  have hr0 : 0 < r := by linarith
  have hw (x : X) : 1 ≤ 1 + ρ x / r := by have := div_nonneg (hb.dist_nonneg x) hr0.le; linarith
  have hA : 0 ≤ A := by
    have h1 := (abs_nonneg _).trans (h x)
    exact nonneg_of_mul_nonneg_left h1 (inv_pos.2 (pow_pos (by linarith [hw x]) M))
  induction dirs generalizing x with
  | nil => simpa [gdiffs_nil] using h x
  | cons k dirs ih =>
    have h1 : 1 + ρ x / r ≤ 2 * (1 + ρ (x + e k) / r) := by
      have h2 : ρ x / r ≤ ρ (x + e k) / r + 1 / r := by rw [← add_div]; exact div_le_div_of_nonneg_right (hb.dist_step k x) hr0.le
      have h3 : 1 / r ≤ 1 := (div_le_one hr0).2 hr
      have := div_nonneg (hb.dist_nonneg (x + e k)) hr0.le
      linarith
    have h2 : ((1 + ρ (x + e k) / r) ^ M)⁻¹ ≤ 2 ^ M * ((1 + ρ x / r) ^ M)⁻¹ := by
      have h3 := pow_le_pow_left₀ (by linarith [hw x]) h1 M
      have h4 : 0 < (1 + ρ x / r) ^ M := pow_pos (by linarith [hw x]) M
      have h5 : 0 < (1 + ρ (x + e k) / r) ^ M := pow_pos (by linarith [hw (x + e k)]) M
      rw [mul_pow] at h3
      rw [← div_eq_mul_inv, le_div_iff₀ h4, ← div_eq_inv_mul, div_le_iff₀ h5]
      exact h3
    rw [gdiffs_cons, List.length_cons, pow_succ]
    refine (abs_sub _ _).trans ((add_le_add ((ih (x + e k)).trans (mul_le_mul_of_nonneg_left h2 (by positivity))) (ih x)).trans_eq ?_)
    ring

private theorem small_le {r : ℝ} (hr : 1 ≤ r) (hr2 : r < 2) (M : ℕ) (x : X) : |p (r ^ 2 / 4) x| ≤ c⁻¹ * D M * 2 ^ M * ((1 + ρ x / r) ^ M)⁻¹ := by
  have ht : 0 ≤ r ^ 2 / 4 := by positivity
  have hc := inv_pos.2 hb.origin_pos
  have h1 : (1 : ℝ) ≤ 1 + r ^ 2 / 4 := by linarith
  have h2 : 1 ≤ √(1 + r ^ 2 / 4) := Real.one_le_sqrt.2 h1
  have h3 : √(1 + r ^ 2 / 4) ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by nlinarith⟩
  have h4 := hb.weight M _ h2 x
  rw [Real.sq_sqrt (by linarith)] at h4
  have hρ := hb.dist_nonneg x
  have h5 : 1 + ρ x / r ≤ 2 * (1 + ρ x / √(1 + r ^ 2 / 4)) := by
    have h6 : ρ x / r ≤ ρ x := div_le_self hρ hr
    have h7 : ρ x / 2 ≤ ρ x / √(1 + r ^ 2 / 4) := div_le_div_of_nonneg_left hρ (by linarith) h3
    linarith
  have h8 : 0 < 1 + ρ x / r := by have := div_nonneg hρ (by linarith : (0 : ℝ) ≤ r); linarith
  have h9 : 0 < 1 + ρ x / √(1 + r ^ 2 / 4) := by have := div_nonneg hρ (by linarith : (0 : ℝ) ≤ √(1 + r ^ 2 / 4)); linarith
  have h10 : ((1 + ρ x / √(1 + r ^ 2 / 4)) ^ M)⁻¹ ≤ 2 ^ M * ((1 + ρ x / r) ^ M)⁻¹ := by
    have h11 := pow_le_pow_left₀ h8.le h5 M
    rw [mul_pow] at h11
    rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos h8 M), ← div_eq_inv_mul, div_le_iff₀ (pow_pos h9 M)]
    exact h11
  rw [abs_of_nonneg (hb.family.nonneg _ ht x)]
  refine (hb.le_succ ht x).trans ((mul_le_mul_of_nonneg_left (h4.trans (mul_le_mul_of_nonneg_left h10 (hb.const_nonneg M))) hc.le).trans_eq ?_)
  ring

/-- The bounds of `K_{r/2}` and its differences. -/
private theorem kernel_le {r : ℝ} (hr : 1 ≤ r) (hL : L r) (M : ℕ) (dirs : List (Fin 3)) (hd : dirs.length ≤ 2) (x : X) :
    |r ^ dirs.length * gdiffs e dirs (p (r ^ 2 / 4)) x| ≤ decayConst c D M * (r ^ 3)⁻¹ * ((1 + ρ x / r) ^ M)⁻¹ := by
  have hr0 : 0 < r := by linarith
  have hD := hb.const_nonneg M
  have hc := inv_pos.2 hb.origin_pos
  have hw : 0 < 1 + ρ x / r := by have := div_nonneg (hb.dist_nonneg x) hr0.le; linarith
  have hw' : 0 < ((1 + ρ x / r) ^ M)⁻¹ := inv_pos.2 (pow_pos hw M)
  have h0 : 0 ≤ c⁻¹ * D M * 2 ^ M * (1 + 2 ^ M) ^ 2 := by positivity
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ r ^ dirs.length), decayConst]
  rcases le_or_gt 2 r with h2 | h2
  · have h3 := hb.differences M dirs hd (r / 2) (by linarith) (hb.length_mono _ r (by linarith) hL) x
    rw [div_pow, show (2 : ℝ) ^ 2 = 4 by norm_num] at h3
    have h4 : ((1 + ρ x / (r / 2)) ^ M)⁻¹ ≤ ((1 + ρ x / r) ^ M)⁻¹ := by
      refine inv_anti₀ (pow_pos hw M) (pow_le_pow_left₀ hw.le ?_ M)
      have := div_le_div_of_nonneg_left (hb.dist_nonneg x) (by linarith : 0 < r / 2) (by linarith : r / 2 ≤ r)
      linarith
    have h5 : r ^ dirs.length * ((r / 2) ^ (3 + dirs.length))⁻¹ ≤ 32 * (r ^ 3)⁻¹ := by
      have e1 : r ^ dirs.length * ((r / 2) ^ (3 + dirs.length))⁻¹ = 2 ^ (3 + dirs.length) * (r ^ 3)⁻¹ := by
        rw [div_pow, inv_div, pow_add r]
        field_simp
      rw [e1]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      calc (2 : ℝ) ^ (3 + dirs.length) ≤ 2 ^ 5 := pow_le_pow_right₀ one_le_two (by omega)
        _ = 32 := by norm_num
    calc _ ≤ r ^ dirs.length * (D M * ((r / 2) ^ (3 + dirs.length))⁻¹ * ((1 + ρ x / r) ^ M)⁻¹) :=
          mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_left h4 (by positivity))) (by positivity)
      _ = D M * (r ^ dirs.length * ((r / 2) ^ (3 + dirs.length))⁻¹) * ((1 + ρ x / r) ^ M)⁻¹ := by ring
      _ ≤ D M * (32 * (r ^ 3)⁻¹) * ((1 + ρ x / r) ^ M)⁻¹ := by gcongr
      _ ≤ _ := by
        have h6 : 0 ≤ c⁻¹ * D M * 2 ^ M * (1 + 2 ^ M) ^ 2 * (r ^ 3)⁻¹ * ((1 + ρ x / r) ^ M)⁻¹ := by positivity
        linarith
  · have h3 := hb.gdiffs_le hr M (hb.small_le hr h2 M) dirs x
    have h4' : (0 : ℝ) < 2 ^ M := by positivity
    have h4 : (1 + (2 : ℝ) ^ M) ^ dirs.length ≤ (1 + 2 ^ M) ^ 2 := pow_le_pow_right₀ (by linarith) hd
    have h5 : r ^ dirs.length ≤ 4 := by
      calc r ^ dirs.length ≤ r ^ 2 := pow_le_pow_right₀ hr hd
        _ ≤ 2 ^ 2 := pow_le_pow_left₀ hr0.le h2.le 2
        _ = 4 := by norm_num
    have h6 : 1 ≤ 8 * (r ^ 3)⁻¹ := by
      rw [← div_eq_mul_inv, one_le_div (by positivity)]
      calc r ^ 3 ≤ 2 ^ 3 := pow_le_pow_left₀ hr0.le h2.le 3
        _ = 8 := by norm_num
    have h7 : r ^ dirs.length ≤ 32 * (r ^ 3)⁻¹ := by linarith
    calc _ ≤ 32 * (r ^ 3)⁻¹ * (c⁻¹ * D M * 2 ^ M * (1 + 2 ^ M) ^ 2 * ((1 + ρ x / r) ^ M)⁻¹) := by
          refine mul_le_mul h7 (h3.trans ?_) (abs_nonneg _) (by positivity)
          gcongr
      _ ≤ _ := by
        have h8 : 0 ≤ D M * (r ^ 3)⁻¹ * ((1 + ρ x / r) ^ M)⁻¹ := by positivity
        linarith

/-- The heat kernel at the times `t ≥ r²/2`. -/
private theorem diag_le {r : ℝ} (hr : 1 ≤ r) (hL : L r) {t : ℝ} (ht : r ^ 2 / 2 ≤ t) (x : X) : p t x ≤ (46656 + 8 * D 0) * (r ^ 3)⁻¹ := by
  have hr0 : 0 < r := by linarith
  have hD := hb.const_nonneg 0
  have h0 : 0 ≤ D 0 * (r ^ 3)⁻¹ := by positivity
  have h1 : 0 < (r ^ 3)⁻¹ := by positivity
  rcases le_or_gt 2 r with h2 | h2
  · refine hb.le_of_le (s := (r / 2) ^ 2) (by positivity) (by nlinarith) (fun y => ?_) x
    have h3 := (le_abs_self _).trans (hb.differences 0 [] (by simp) (r / 2) (by linarith) (hb.length_mono _ r (by linarith) hL) y)
    simp only [gdiffs_nil, List.length_nil, add_zero, pow_zero, inv_one, mul_one] at h3
    have e1 : ((r / 2) ^ 3)⁻¹ = 8 * (r ^ 3)⁻¹ := by rw [div_pow, inv_div]; norm_num [div_eq_mul_inv]
    rw [e1] at h3
    linarith
  · have h6 : 1 ≤ 8 * (r ^ 3)⁻¹ := by
      rw [← div_eq_mul_inv, one_le_div (by positivity)]
      calc r ^ 3 ≤ 2 ^ 3 := pow_le_pow_left₀ hr0.le h2.le 3
        _ = 8 := by norm_num
    have h7 := hb.family.le_one ((by positivity : 0 ≤ r ^ 2 / 2).trans ht) x
    linarith

/-- The kernels at the length `r`. -/
theorem siteKernels {r : ℝ} (hr : 1 ≤ r) (hL : L r) : SiteKernels p ρ e r (46656 + 8 * D 0) (decayConst c D) where
  family := hb.family
  dist_nonneg := hb.dist_nonneg
  const_nonneg := by linarith [hb.const_nonneg 0]
  decay_nonneg M := by
    have := hb.const_nonneg M
    have := inv_pos.2 hb.origin_pos
    unfold decayConst
    positivity
  riemann := (hb.riemann r hr).trans (ENNReal.ofReal_le_ofReal (by have := hb.const_nonneg 0; gcongr; linarith))
  diag t ht := hb.diag_le hr hL ht 0
  kernel := hb.kernel_le hr hL

/-- The first moment at all times `t ≤ R²`. -/
theorem growth_le {R : ℝ} (hR : 1 ≤ R) {t : ℝ} (ht : 0 ≤ t) (htR : t ≤ R ^ 2) : ∑' x, ENNReal.ofReal (p t x * (1 + ρ x / R)) ≤ ENNReal.ofReal (2 * c⁻¹ * W) := by
  have hc := inv_pos.2 hb.origin_pos
  have h2 : 1 ≤ √(1 + t) := Real.one_le_sqrt.2 (by linarith)
  have h3 : √(1 + t) ≤ 2 * R := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  have h4 := hb.first _ h2
  rw [Real.sq_sqrt (by linarith)] at h4
  calc _ ≤ ∑' x, ENNReal.ofReal (2 * c⁻¹) * ENNReal.ofReal (p (1 + t) x * (1 + ρ x / √(1 + t))) := ENNReal.tsum_le_tsum fun x => by
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hρ := hb.dist_nonneg x
        have h5 : 1 + ρ x / R ≤ 2 * (1 + ρ x / √(1 + t)) := by
          have h6 : ρ x / (2 * R) ≤ ρ x / √(1 + t) := div_le_div_of_nonneg_left hρ (by linarith) h3
          have h7 : ρ x / R = 2 * (ρ x / (2 * R)) := by field_simp
          linarith
        have h8 : 0 ≤ 1 + ρ x / R := by have := div_nonneg hρ (by linarith : (0 : ℝ) ≤ R); linarith
        have h9 := hb.family.nonneg (1 + t) (by linarith) x
        refine (mul_le_mul (hb.le_succ ht x) h5 h8 (by positivity)).trans_eq ?_
        ring
    _ ≤ _ := by
        rw [ENNReal.tsum_mul_left, ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * c⁻¹)]
        exact mul_le_mul_right h4 _

end HeatBounds

/-- **The heat kernel against a covariance**, `∑_x p_τ(x) G(x) ≤ C r^{α-3}` for `τ ≥ r²`; `K` is the constant of `tsum_mul_le_of_ballMass`. -/
theorem exists_ball_le : ∃ K > (0 : ℝ), ∀ {X : Type} [AddCommGroup X] {p : ℝ → X → ℝ} {ρ : X → ℝ} {e : Fin 3 → X} {c W : ℝ} {D : ℕ → ℝ} {L : ℝ → Prop}, HeatBounds p ρ e c W D L →
    ∀ {ε C₁ r : ℝ} {G : X → ℝ}, 0 ≤ ε → ε ≤ 1 / 5 → HasBallMass ε C₁ ρ G → 1 ≤ r → L r →
    ∀ τ, r ^ 2 ≤ τ → ∑' x, ENNReal.ofReal (p τ x) * ENNReal.ofReal (G x) ≤ ENNReal.ofReal (K * |C₁| * D 4 * r ^ (alphaExp ε - 3)) := by
  obtain ⟨K, hK, h⟩ := tsum_mul_le_of_ballMass
  refine ⟨K, hK, fun {X} _ {p ρ e c W D L} hb {ε C₁ r G} hε hε1 hG hr hL τ hτ => ?_⟩
  have hD := hb.const_nonneg 4
  have h1 : r ≤ √τ := Real.le_sqrt_of_sq_le hτ
  obtain ⟨s, hs, h2⟩ := hb.far r hr hL √τ h1
  rw [Real.sq_sqrt ((sq_nonneg r).trans hτ)] at h2
  have hr0 : 0 < r := by linarith
  have hs0 : 0 < s := by linarith
  refine (h hε hε1 hb.dist_nonneg hG (hr.trans hs) (by positivity) h2).trans (ENNReal.ofReal_le_ofReal ?_)
  have e1 : (s ^ 3)⁻¹ * s ^ alphaExp ε = s ^ (alphaExp ε - 3) := by
    rw [← Real.rpow_natCast, ← Real.rpow_neg hs0.le, ← Real.rpow_add hs0]
    congr 1
    push_cast
    ring
  have h3 : s ^ (alphaExp ε - 3) ≤ r ^ (alphaExp ε - 3) := Real.rpow_le_rpow_of_nonpos hr0 hs (by unfold alphaExp; linarith)
  calc _ = K * |C₁| * D 4 * ((s ^ 3)⁻¹ * s ^ alphaExp ε) := by ring
    _ ≤ _ := by rw [e1]; exact mul_le_mul_of_nonneg_left h3 (by positivity)

end Phi44Eps.Proofs.ObsSize
