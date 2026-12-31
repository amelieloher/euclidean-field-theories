module

public import Phi44.Proofs.S12.Transfers.VectorEnergy
import Phi44.Proofs.S7.Capacity.Conjugation

/-!
# Curvature bound on the covariance cross term

The lower Hessian bound permits a positive shift by the earlier
coupling, as at paper lines 4064–4066.
-/

open Filter MeasureTheory Matrix
open scoped ENNReal Matrix

namespace Phi44.Proofs.Transfers

/-- Two-term Cauchy–Schwarz for the real and imaginary energies. -/
public theorem sqrt_two_sum_le {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    Real.sqrt a * Real.sqrt c + Real.sqrt b * Real.sqrt d ≤
      Real.sqrt (a + b) * Real.sqrt (c + d) := by
  have hh := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 2))
    (![Real.sqrt a, Real.sqrt b]) (![Real.sqrt c, Real.sqrt d])
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt (add_nonneg ha hb), Real.sq_sqrt (add_nonneg hc hd)]
  simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sq_sqrt hc, Real.sq_sqrt hd] using hh

variable {I : Type*} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
private theorem dot_self_nonneg (u : I → ℝ) : 0 ≤ u ⬝ᵥ u := by
  simpa only [star_trivial] using dotProduct_star_self_nonneg u

private theorem dot_shift (H : Matrix I I ℝ) (u : I → ℝ) (a : ℝ) :
    u ⬝ᵥ ((H + a • 1) *ᵥ u) = u ⬝ᵥ (H *ᵥ u) + a * (u ⬝ᵥ u) := by
  simp only [add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]

omit [DecidableEq I] in
/-- Covariance action preserves the Euclidean square up to a factor four. -/
private theorem covariance_action (S : Matrix I I ℝ) (hS : S.PosSemidef)
    (hSle : ∀ u, u ⬝ᵥ (S *ᵥ u) ≤ 2 * (u ⬝ᵥ u)) (v : I → ℝ) :
    (S *ᵥ v) ⬝ᵥ (S *ᵥ v) ≤ 4 * (v ⬝ᵥ v) := by
  let u := S *ᵥ v
  have hs : FormLE 0 S := by
    intro w
    simpa only [star_trivial, zero_mulVec, dotProduct_zero] using hS.dotProduct_mulVec_nonneg w
  have h := capacity_form_cauchy hS.isHermitian.isSymm hs u v
  change |u ⬝ᵥ u| ≤ _ at h
  rw [abs_of_nonneg (dot_self_nonneg u)] at h
  have hh := h.trans (mul_le_mul (Real.sqrt_le_sqrt (hSle u)) (Real.sqrt_le_sqrt (hSle v))
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hs := pow_le_pow_left₀ (dot_self_nonneg u) hh 2
  rw [mul_pow, Real.sq_sqrt (by positivity [dot_self_nonneg u]),
    Real.sq_sqrt (by positivity [dot_self_nonneg v])] at hs
  rcases eq_or_lt_of_le (dot_self_nonneg u) with hu | hu
  · rw [← hu]
    positivity [dot_self_nonneg v]
  · have hh' : (u ⬝ᵥ u) * (u ⬝ᵥ u) ≤ (4 * (v ⬝ᵥ v)) * (u ⬝ᵥ u) := by nlinarith only [hs]
    exact le_of_mul_le_mul_right hh' hu

/-- A real quadratic estimate using a nonnegative shifted Hessian. -/
private theorem covariance_cross_real (H S : Matrix I I ℝ)
    (hH : H.IsSymm) (hS : S.PosSemidef)
    (hSle : ∀ u, u ⬝ᵥ (S *ᵥ u) ≤ 2 * (u ⬝ᵥ u))
    {B L g : ℝ} (hB : 0 ≤ B) (hL : 0 ≤ L) (hg : 0 ≤ g) (hg1 : g ≤ 1)
    (hLow : ∀ u, -(L - 1) * g * (u ⬝ᵥ u) ≤ u ⬝ᵥ (H *ᵥ u))
    (hHigh : ∀ u, u ⬝ᵥ (H *ᵥ u) ≤ B * (u ⬝ᵥ u)) (v : I → ℝ) :
    let q := v ⬝ᵥ (H *ᵥ v) + L * g * (v ⬝ᵥ v)
    g * (v ⬝ᵥ v) ≤ q ∧
      |v ⬝ᵥ ((S * H) *ᵥ v)| ≤ (2 * Real.sqrt (B + L) + 2 * L) *
        Real.sqrt (v ⬝ᵥ v) * Real.sqrt q := by
  let n := v ⬝ᵥ v
  let u := S *ᵥ v
  let P := H + (L * g) • 1
  let q := v ⬝ᵥ (P *ᵥ v)
  have hn : 0 ≤ n := dot_self_nonneg v
  have hP (w : I → ℝ) : g * (w ⬝ᵥ w) ≤ w ⬝ᵥ (P *ᵥ w) := by
    rw [dot_shift]
    nlinarith only [hLow w]
  have hP₀ : FormLE 0 P := by
    intro w
    rw [zero_mulVec, dotProduct_zero]
    exact (mul_nonneg hg (dot_self_nonneg w)).trans (hP w)
  have hPs : P.IsSymm := hH.add (Matrix.isSymm_one.smul _)
  have hPu : u ⬝ᵥ (P *ᵥ u) ≤ (B + L) * (4 * n) := by
    have hu := dot_self_nonneg u
    calc
      _ = u ⬝ᵥ (H *ᵥ u) + L * g * (u ⬝ᵥ u) := dot_shift H u _
      _ ≤ (B + L) * (u ⬝ᵥ u) := by
        have hLg := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg1 hL) hu
        linarith only [hHigh u, hLg]
      _ ≤ _ := mul_le_mul_of_nonneg_left (covariance_action S hS hSle v) (add_nonneg hB hL)
  have hh := (capacity_form_cauchy hPs hP₀ u v).trans
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hPu) (Real.sqrt_nonneg q))
  rw [Real.sqrt_mul (add_nonneg hB hL), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
    show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at hh
  have hqv : g * n ≤ q := hP v
  have hq : 0 ≤ q := (mul_nonneg hg hn).trans hqv
  have hsmall : g * n ≤ Real.sqrt n * Real.sqrt q := by
    apply (sq_le_sq₀ (mul_nonneg hg hn) (by positivity)).mp
    simp only [mul_pow, Real.sq_sqrt hn, Real.sq_sqrt hq]
    have hgg : g * g ≤ g := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hg1 hg
    nlinarith only [mul_le_mul_of_nonneg_right hgg (sq_nonneg n),
      mul_le_mul_of_nonneg_right hqv hn]
  have hSuv : 0 ≤ u ⬝ᵥ v := by
    rw [dotProduct_comm]
    simpa only [star_trivial, u] using hS.dotProduct_mulVec_nonneg v
  have hSv := hSle v
  rw [dotProduct_comm v (S *ᵥ v)] at hSv
  have hshift : |L * g * (u ⬝ᵥ v)| ≤ 2 * L * (Real.sqrt n * Real.sqrt q) := by
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg hL hg) hSuv)]
    calc
      _ ≤ (2 * L) * (g * n) := by
        have := mul_le_mul_of_nonneg_left hSv (mul_nonneg hL hg)
        nlinarith only [this]
      _ ≤ _ := mul_le_mul_of_nonneg_left hsmall (by positivity)
  have hmain : v ⬝ᵥ ((S * H) *ᵥ v) = u ⬝ᵥ (P *ᵥ v) - L * g * (u ⬝ᵥ v) := by
    rw [← mulVec_mulVec, ← dotProduct_transpose_mulVec, hS.isHermitian.isSymm.eq,
      dotProduct_comm (H *ᵥ v)]
    simp only [P, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
    change u ⬝ᵥ (H *ᵥ v) = _
    ring
  change g * n ≤ v ⬝ᵥ (H *ᵥ v) + L * g * n ∧
    |v ⬝ᵥ ((S * H) *ᵥ v)| ≤ (2 * Real.sqrt (B + L) + 2 * L) *
      Real.sqrt n * Real.sqrt (v ⬝ᵥ (H *ᵥ v) + L * g * n)
  rw [← dot_shift]
  refine ⟨hqv, ?_⟩
  rw [hmain]
  exact (abs_sub _ _).trans ((add_le_add hh hshift).trans_eq (by ring))

/-- The covariance cross term bound for the complex terminal vector. -/
public theorem covariance_cross (H S : Matrix I I ℝ)
    (hH : H.IsSymm) (hS : S.PosSemidef)
    (hSle : ∀ u, u ⬝ᵥ (S *ᵥ u) ≤ 2 * (u ⬝ᵥ u))
    {B L g : ℝ} (hB : 0 ≤ B) (hL : 0 ≤ L) (hg : 0 ≤ g) (hg1 : g ≤ 1)
    (hLow : ∀ u, -(L - 1) * g * (u ⬝ᵥ u) ≤ u ⬝ᵥ (H *ᵥ u))
    (hHigh : ∀ u, u ⬝ᵥ (H *ᵥ u) ≤ B * (u ⬝ᵥ u)) (v : I → ℂ) :
    let q := quadratic H v + L * g * energy v
    g * energy v ≤ q ∧
      |quadratic (S * H) v| ≤ (2 * Real.sqrt (B + L) + 2 * L) * Real.sqrt (energy v) * Real.sqrt q := by
  let u (i : I) := (v i).re
  let w (i : I) := (v i).im
  let Q (x : I → ℝ) := x ⬝ᵥ (H *ᵥ x) + L * g * (x ⬝ᵥ x)
  let A := 2 * Real.sqrt (B + L) + 2 * L
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  obtain ⟨hu₀, hu⟩ := covariance_cross_real H S hH hS hSle hB hL hg hg1 hLow hHigh u
  obtain ⟨hw₀, hw⟩ := covariance_cross_real H S hH hS hSle hB hL hg hg1 hLow hHigh w
  have hn : energy v = (u ⬝ᵥ u) + (w ⬝ᵥ w) := by
    simpa only [dotProduct, ← sq, u, w] using energy_split v
  have hq : quadratic H v + L * g * energy v = Q u + Q w := by
    rw [quadratic_split, hn]
    dsimp only [Q, u, w]
    ring
  dsimp only
  rw [hq, hn, quadratic_split]
  refine ⟨by rw [mul_add]; exact add_le_add hu₀ hw₀, ?_⟩
  change |u ⬝ᵥ ((S * H) *ᵥ u) + w ⬝ᵥ ((S * H) *ᵥ w)| ≤ _
  refine (abs_add_le ..).trans ((add_le_add hu hw).trans ?_)
  calc
    _ = A * (Real.sqrt (u ⬝ᵥ u) * Real.sqrt (Q u) + Real.sqrt (w ⬝ᵥ w) * Real.sqrt (Q w)) := by
      change A * Real.sqrt (u ⬝ᵥ u) * Real.sqrt (Q u) + A * Real.sqrt (w ⬝ᵥ w) * Real.sqrt (Q w) = _
      ring
    _ ≤ A * (Real.sqrt ((u ⬝ᵥ u) + (w ⬝ᵥ w)) * Real.sqrt (Q u + Q w)) :=
      mul_le_mul_of_nonneg_left (sqrt_two_sum_le (dot_self_nonneg u) (dot_self_nonneg w)
        ((mul_nonneg hg (dot_self_nonneg u)).trans hu₀) ((mul_nonneg hg (dot_self_nonneg w)).trans hw₀)) hA
    _ = _ := by change _ = A * Real.sqrt ((u ⬝ᵥ u) + (w ⬝ᵥ w)) * Real.sqrt (Q u + Q w); ring

end Phi44.Proofs.Transfers
