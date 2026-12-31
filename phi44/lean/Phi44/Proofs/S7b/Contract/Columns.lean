module

public import Phi44.Proofs.S7.Coercive.Geometry
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Ring

/-! Smoothing the pointwise and finite-sum column bounds at paper lines 1209–1211. -/

open Finset Real

namespace Phi44.Proofs

private theorem contract_sum_pow {ι : Type*} [Fintype ι] (q f : ι → ℝ)
    (hq : ∀ i, 0 ≤ q i) (hf : ∀ i, 0 ≤ f i) {M : ℝ} (hM : ∑ i, q i ≤ M)
    (hm : 1 ≤ ∑ i, q i) {p : ℕ} (hp : 1 ≤ p) :
    (∑ i, q i * f i) ^ p ≤ M ^ p * ∑ i, q i * f i ^ p := by
  let m := ∑ i, q i
  have hmpos : 0 < m := zero_lt_one.trans_le hm
  have hs : ∑ i, q i / m = 1 := by rw [← sum_div, div_self hmpos.ne']
  have h := (convexOn_rpow (p := (p : ℝ)) (by exact_mod_cast hp)).map_sum_le
    (w := fun i => q i / m) (p := f) (fun i _ => div_nonneg (hq i) hmpos.le)
    hs (fun i _ => hf i)
  simp only [smul_eq_mul, div_mul_eq_mul_div, ← sum_div, rpow_natCast] at h
  rw [div_pow] at h
  have h' := (div_le_iff₀ (pow_pos hmpos p)).mp h
  have hsum : 0 ≤ ∑ i, q i * f i ^ p :=
    sum_nonneg fun i _ => mul_nonneg (hq i) (pow_nonneg (hf i) _)
  calc
    _ ≤ ((∑ i, q i * f i ^ p) / m) * m ^ p := h'
    _ ≤ (∑ i, q i * f i ^ p) * M ^ p :=
      mul_le_mul (div_le_self hsum hm) (pow_le_pow_left₀ hmpos.le hM _) (by positivity)
        hsum
    _ = _ := mul_comm _ _

variable {b n : ℕ} [NeZero b] [NeZero n]

/-- The exponentially weighted smoothed column of line 1209. -/
@[expose] public noncomputable def contractSmoothed (r ϱ : ℝ)
    (y : TorusSite n) (v : TorusField (b * n)) (u : TorusSite (b * n)) : ℝ :=
  exp (4 * ϱ * torusDist u (scaleSite b y) / b) *
    ∑ x, exp (-r * torusDist u x) * |v x|

public theorem contractSmoothed_nonneg (r ϱ : ℝ) (y : TorusSite n)
    (v : TorusField (b * n)) (u : TorusSite (b * n)) :
    0 ≤ contractSmoothed r ϱ y v u :=
  mul_nonneg (exp_nonneg _) (sum_nonneg fun _ _ => mul_nonneg (exp_nonneg _) (abs_nonneg _))

/-- The four estimates of line 1211, with a single enlarged column constant. -/
public theorem contract_smoothed_bounds {r ϱ c₀ ζ U W E : ℝ} (hr : 0 < r)
    (hϱ : 0 ≤ ϱ) (hc₀ : 4 * ϱ ≤ c₀) (hbr : 4 * ϱ ≤ (r / 2) * b)
    (hU : 0 ≤ U) (hW : 0 ≤ W) (hE : 0 ≤ E)
    (y : TorusSite n) (v w : TorusField (b * n)) (hw : ∀ u, 0 ≤ w u)
    (h₂ : ∑ x, (exp (c₀ * torusDist x (scaleSite b y) / b) * v x) ^ 2 ≤ U * (b : ℝ) ^ 2)
    (h₄ : ∑ x, (exp (c₀ * torusDist x (scaleSite b y) / b) * v x) ^ 4 ≤ U)
    (hinfty : ∀ x, (b : ℝ) ^ ζ * (exp (c₀ * torusDist x (scaleSite b y) / b) * |v x|) ≤ U)
    (hweighted : ∑ u, ∑ x, w u * exp (-(r / 2) * torusDist u x) *
      exp (8 * ϱ * torusDist x (scaleSite b y) / b) * v x ^ 2 ≤ W * E) :
    let B := (1 + coerciveExpMass (r / 2)) ^ 2 * (1 + U + W)
    let A := contractSmoothed r ϱ y v
    (∑ u, A u ^ 2 ≤ B ^ 2 * (b : ℝ) ^ 2) ∧ (∑ u, A u ^ 4 ≤ B ^ 4) ∧
    (∀ u, A u ≤ B * (b : ℝ) ^ (-ζ)) ∧ (∑ u, w u * A u ^ 2 ≤ B ^ 2 * E) := by
  let A := contractSmoothed r ϱ y v
  let d (x : TorusSite (b * n)) := torusDist x (scaleSite b y)
  let K (u x : TorusSite (b * n)) := exp (-(r / 2) * torusDist u x)
  let G (x : TorusSite (b * n)) := exp (4 * ϱ * d x / b) * |v x|
  let H (x : TorusSite (b * n)) := exp (c₀ * d x / b) * |v x|
  let M := 1 + coerciveExpMass (r / 2)
  let L := 1 + U + W
  let B := M ^ 2 * L
  have hb : (0 : ℝ) < b := Nat.cast_pos.mpr (NeZero.pos b)
  have hM : 1 ≤ M := by linarith only [coerciveExpMass_pos (half_pos hr)]
  have hL : 1 ≤ L := by dsimp only [L]; linarith
  have hg (x) : 0 ≤ G x := mul_nonneg (exp_nonneg _) (abs_nonneg _)
  have hk (u x) : 0 ≤ K u x := exp_nonneg _
  have hGH (x) : G x ≤ H x := by
    refine mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) (abs_nonneg _)
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc₀ (coercive_dist_nonneg _ _)) hb.le
  have hrow (u) : ∑ x, K u x ≤ M :=
    (coercive_sum_exp _ (half_pos hr) u).trans (by dsimp only [M]; linarith)
  have hcol (x) : ∑ u, K u x ≤ M := by
    simpa only [K, coercive_dist_comm _ x] using hrow x
  have hmass (u) : 1 ≤ ∑ x, K u x := by
    have hu : K u u = 1 := by simp [K, coercive_dist_self]
    rw [← hu]
    exact single_le_sum (fun x _ => hk u x) (mem_univ u)
  have hA (u) : A u ≤ ∑ x, K u x * G x := by
    change exp (4 * ϱ * d u / b) * (∑ x, exp (-r * torusDist u x) * |v x|) ≤ _
    rw [mul_sum]
    apply sum_le_sum
    intro x _
    simp only [K, G, ← mul_assoc, ← exp_add]
    refine mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) (abs_nonneg _)
    have ht := coercive_dist_triangle u x (scaleSite b y)
    have hh := mul_le_mul_of_nonneg_left ht (show 0 ≤ 4 * ϱ / (b : ℝ) by positivity)
    have hbr' : 4 * ϱ / (b : ℝ) ≤ r / 2 := (div_le_iff₀ hb).mpr hbr
    have hh' := mul_le_mul_of_nonneg_right hbr' (coercive_dist_nonneg u x)
    change 4 * ϱ * d u / ↑b + -r * torusDist u x ≤ -(r / 2) * torusDist u x + 4 * ϱ * d x / ↑b
    dsimp only [d]
    simp only [div_mul_eq_mul_div, mul_add] at hh hh'
    linarith only [hh, hh']
  have hAp (p : ℕ) (hp : 1 ≤ p) (u) : A u ^ p ≤ M ^ p * ∑ x, K u x * G x ^ p :=
    (pow_le_pow_left₀ (contractSmoothed_nonneg _ _ _ _ _) (hA u) _).trans
      (contract_sum_pow (K u) G (hk u) hg (hrow u) (hmass u) hp)
  -- Summing the pointwise power estimate also uses the mass of a column of K.
  have hUnweighted (p : ℕ) (hp : 1 ≤ p) :
      ∑ u, A u ^ p ≤ M ^ (p + 1) * ∑ x, H x ^ p := by
    calc
      _ ≤ ∑ u, M ^ p * ∑ x, K u x * G x ^ p := sum_le_sum fun u _ => hAp p hp u
      _ = M ^ p * ∑ x, (∑ u, K u x) * G x ^ p := by
        rw [← mul_sum, sum_comm]
        simp only [sum_mul]
      _ ≤ M ^ p * ∑ x, M * H x ^ p := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => ?_) (by positivity)
        exact mul_le_mul (hcol x) (pow_le_pow_left₀ (hg x) (hGH x) _) (pow_nonneg (hg x) _) (by positivity)
      _ = _ := by rw [← mul_sum, pow_succ, mul_assoc]
  have hHs₂ : ∑ x, H x ^ 2 ≤ U * (b : ℝ) ^ 2 := by
    simpa only [H, mul_pow, sq_abs] using h₂
  have hHs₄ : ∑ x, H x ^ 4 ≤ U := by
    have hpow (x : ℝ) : |x| ^ 4 = x ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, sq_abs, ← pow_mul]
    simpa only [H, mul_pow, hpow] using h₄
  have hMle : M ≤ M ^ 2 := by
    simpa only [pow_one] using pow_le_pow_right₀ hM (show 1 ≤ (2 : ℕ) by decide)
  have hWL (p : ℕ) (hp : 1 ≤ p) : U ≤ L ^ p := by
    have hu : U ≤ L := by dsimp only [L]; linarith
    exact hu.trans (by simpa only [pow_one] using (pow_le_pow_right₀ hL hp))
  have hWW : W ≤ L ^ 2 := by
    have hw' : W ≤ L := by dsimp only [L]; linarith
    exact hw'.trans (by simpa only [pow_one] using (pow_le_pow_right₀ hL (show 1 ≤ (2 : ℕ) by decide)))
  have hInf (x) : H x ≤ U * (b : ℝ) ^ (-ζ) := by
    rw [rpow_neg hb.le, ← div_eq_mul_inv]
    exact (le_div_iff₀ (rpow_pos_of_pos hb _)).mpr (by simpa only [H, d, mul_comm] using hinfty x)
  change (∑ u, A u ^ 2 ≤ B ^ 2 * (b : ℝ) ^ 2) ∧ (∑ u, A u ^ 4 ≤ B ^ 4) ∧
    (∀ u, A u ≤ B * (b : ℝ) ^ (-ζ)) ∧ (∑ u, w u * A u ^ 2 ≤ B ^ 2 * E)
  refine ⟨?_, ?_, ?_, ?_⟩
  ·
    calc
      _ ≤ M ^ (2 + 1) * (U * (b : ℝ) ^ 2) :=
        (hUnweighted 2 (by decide)).trans (mul_le_mul_of_nonneg_left hHs₂ (by positivity))
      _ ≤ _ := by
        dsimp only [B]
        rw [mul_pow, ← pow_mul, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (pow_le_pow_right₀ hM (show 2 + 1 ≤ 2 * 2 by decide))
            (hWL 2 (by decide)) hU (by positivity)) (sq_nonneg _)
  · calc
      _ ≤ M ^ (4 + 1) * U := (hUnweighted 4 (by decide)).trans
        (mul_le_mul_of_nonneg_left hHs₄ (by positivity))
      _ ≤ _ := by
        dsimp only [B]
        rw [mul_pow, ← pow_mul]
        exact mul_le_mul (pow_le_pow_right₀ hM (show 4 + 1 ≤ 2 * 4 by decide))
          (hWL 4 (by decide)) hU (by positivity)
  · intro u
    calc
      _ ≤ ∑ x, K u x * (U * (b : ℝ) ^ (-ζ)) :=
        (hA u).trans (sum_le_sum fun x _ =>
          mul_le_mul_of_nonneg_left ((hGH x).trans (hInf x)) (hk u x))
      _ ≤ M * (U * (b : ℝ) ^ (-ζ)) := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (hrow u) (by positivity)
      _ ≤ _ := by
        dsimp only [B, L]
        rw [mul_assoc]
        exact mul_le_mul hMle (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
          (by positivity) (sq_nonneg _)
  · have hGsq (x) : G x ^ 2 = exp (8 * ϱ * d x / b) * v x ^ 2 := by
      rw [show G x = exp (4 * ϱ * d x / b) * |v x| from rfl, mul_pow, sq_abs,
        pow_two, ← exp_add]
      congr 2
      ring
    calc
      _ ≤ ∑ u, w u * (M ^ 2 * ∑ x, K u x * G x ^ 2) := sum_le_sum fun u _ =>
        mul_le_mul_of_nonneg_left (hAp 2 (by decide) u) (hw u)
      _ = M ^ 2 * (∑ u, ∑ x, w u * K u x * G x ^ 2) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro u _
        simp only [mul_sum]
        exact sum_congr rfl fun x _ => by ring
      _ ≤ M ^ 2 * (W * E) := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        simpa only [hGsq, K, d, mul_assoc] using hweighted
      _ ≤ _ := by
        dsimp only [B]
        rw [mul_pow, ← pow_mul, mul_assoc]
        exact mul_le_mul (pow_le_pow_right₀ hM (show 2 ≤ 2 * 2 by decide))
          (mul_le_mul_of_nonneg_right hWW hE) (by positivity) (by positivity)

end Phi44.Proofs
