module

public import Phi44.Proofs.S8b.Coef.LiftedShortDrop
public import Phi44.Statements.S7.GaussianReference
public import Phi44.Statements.S8a.Reference
import Phi44.Proofs.S8b.Coef.LiftedCovariance
import Phi44.Proofs.S8b.Coef.MassComparison
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Comparing quadratic and cubic covariance decreases

The short drop keeps its decay when multiplied by the power difference
factor. The change in either long covariance costs one linear displacement
factor, which the short drop absorbs (paper line 2168).
-/

open Filter Matrix Real
open scoped Topology

namespace Phi44.Proofs

/-- The two coarse sides of a scheduled step differ by the block factor. -/
public theorem coef_levelSide_succ {b Q M m : ℕ} (hm : m < M) :
    b * levelSide Q b M (m + 1) = levelSide Q b M m := by
  have h : M - m = (M - (m + 1)) + 1 := by omega
  rw [levelSide, levelSide, h, pow_succ]
  ac_rfl

/-- Scheduled torus and massless lattice power drops agree up to the scale
ratio in a localized bound when the displacement is lifted by its shortest
representative. -/
public theorem coef_scheduled_power_drop
    (hs : ReferenceSymbols.Stmt) (hv : ReferenceZ4.limit.Stmt)
    (hg : GaussianReference.onZ4.Stmt) (hgt : GaussianReference.Stmt) (hd : ReferenceKernels.massDerivative.Stmt)
    (hr : ReferenceChain.Stmt) (hl : ReferenceChain.onZ4.Stmt) (hc : ReferenceChain.compose.Stmt)
    (hk : StepKernels.Stmt) (hkl : StepKernels.onZ4.Stmt) :
    ∀ᶠ _ρ in 𝓝[>] (0 : ℝ), ∀ (b : ℕ) [NeZero b], 3 ≤ b → Odd b →
      ∃ a > (0 : ℝ), ∃ C > (0 : ℝ), ∀ (Q M : ℕ) [NeZero Q] {θ : ℝ},
        IsDepthRatio b θ Q → θ ≤ 1 → ∀ (s : Stop b θ M) (m : ℕ), m < s.n →
        ∀ ν ∈ Set.Icc (1 / 2 : ℝ) 2,
        let N := levelSide Q b M (m + 1)
        let S := b ^ (m + 1 - 0) * N
        let L := (b : ℝ) ^ m
        ∀ (y : Site) (z : TorusSite S) (k : ℕ), k = 2 ∨ k = 3 →
          |stepDecrease b m N ν (s.sched m) k
              (coef_reduce S (y + torusLift z)) (coef_reduce S y) -
            stepDecreaseZ4 b m ν 0 k (y + torusLift z) y| ≤
            C * (L ^ (2 * k))⁻¹ * (L / (b : ℝ) ^ s.n) *
              exp (-a * (siteNorm (torusLift z) / L)) := by
  filter_upwards [hk] with ρ htorus
  intro b _ hb ho
  obtain ⟨_, _, Bₜ, hBₜ, htorus⟩ := htorus b hb ho
  obtain ⟨c, hc₀, B₀, hB₀, hlat⟩ := hkl b hb ho
  obtain ⟨U, hU, hlong⟩ := coef_scheduled_levelZeroCov_lifted hs hv hg hgt hd b hb ho
  obtain ⟨e, he, V, hV, hshort⟩ := coef_short_drop_lift hv hg hd hr hl hc b hb ho
  have hb₁ : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  let a := min e (c / b)
  have ha : 0 < a := lt_min he (div_pos hc₀ (Nat.cast_pos.mpr (NeZero.pos b)))
  let B := 1 + Bₜ + B₀
  have hB : 1 ≤ B := by dsimp [B]; linarith
  let C := 2 * V * (3 * B ^ 2) + B₀ * (6 * ((1 + b) * U) * B) * (1 + 2 / a)
  refine ⟨a / 2, half_pos ha, C, by dsimp [C]; positivity, ?_⟩
  intro Q M _ θ hQ hθ s m hm ν hν N S L y z k hkk
  let t := s.sched m
  let r := L / (b : ℝ) ^ s.n
  let x := y + torusLift z
  let d := siteNorm (torusLift z) / L
  have hL : 0 < L := by dsimp [L]; positivity
  have hr₀ : 0 ≤ r := by dsimp [r]; positivity
  have hd₀ : 0 ≤ d := div_nonneg (sqrt_nonneg _) hL.le
  have hside : b * N = levelSide Q b M m := coef_levelSide_succ (hm.trans_le s.n_le)
  have hN : Even N := hQ.2.2.1.mul_right _
  have ht' : s.sched (m + 1) ≤ 1 :=
    (mul_le_of_le_one_right s.θ'_pos.le (zpow_le_one_of_nonpos₀ hb₁ (by omega))).trans (s.upper.trans hθ)
  have hpos : 0 < (b : ℝ) ^ 2 := by positivity
  have ht : t ∈ Set.Ioc (0 : ℝ) ((b : ℝ) ^ 2)⁻¹ := by
    refine ⟨s.sched_pos m, ?_⟩
    rw [s.sched_succ (NeZero.ne b), mul_comm] at ht'
    simpa only [one_div] using (le_div_iff₀ hpos).mpr ht'
  have hsize : 1 ≤ t * ((b * N : ℕ) : ℝ) ^ 2 := by
    rw [hside]
    exact s.one_le_sched_mul_sq hQ ((hm.trans_le s.n_le).le)
  have hroot : √t ≤ r := coef_stop_sqrt_sched s hθ m
  have hinv : ((b * N : ℕ) : ℝ)⁻¹ ≤ √t := by
    apply (sq_le_sq₀ (by positivity) (sqrt_nonneg _)).mp
    rw [sq_sqrt ht.1.le, inv_pow, ← one_div]
    exact (div_le_iff₀ (pow_pos (Nat.cast_pos.mpr (NeZero.pos (b * N))) 2)).mpr hsize
  have hrates (w : ℝ) (hw : a / 2 ≤ w) : exp (-w * d) ≤ exp (-(a / 2) * d) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hw) hd₀)
  let u := levelZeroCov b m (b * N) ν t (coef_reduce (b ^ (m - 0) * (b * N)) x)
    (coef_reduce (b ^ (m - 0) * (b * N)) y)
  let v := levelZeroCov b (m + 1) N ν ((b : ℝ) ^ 2 * t) (coef_reduce S x) (coef_reduce S y)
  let u₀ := levelZeroCovZ4 b m ν 0 x y
  let v₀ := levelZeroCovZ4 b (m + 1) ν 0 x y
  have hpow (j : ℕ) :
      stepDecrease b m N ν t j (coef_reduce S x) (coef_reduce S y) = u ^ j - v ^ j := by
    have H (w : Site) : (siteCast (levelZero_side_eq b m N)).symm (coef_reduce S w) =
        coef_reduce (b ^ (m - 0) * (b * N)) w := by
      rw [← coef_reduce_siteCast (levelZero_side_eq b m N) w, Equiv.symm_apply_apply]
    simp only [stepDecrease, Matrix.of_apply, H, u, v]
  have hzero : (0 : ℝ) ∈ Set.Icc 0 ((b : ℝ) ^ 2)⁻¹ := ⟨le_rfl, by positivity⟩
  have hK := htorus N hN m ν hν t ht hsize
  have hK₀ := hlat m ν hν 0 hzero
  have hden : (((b : ℝ) ^ (m + 1)) ^ 2)⁻¹ ≤ L⁻¹ ^ 2 := by
    rw [inv_pow]
    refine inv_anti₀ (by positivity) (pow_le_pow_left₀ hL.le ?_ _)
    rw [pow_succ]
    exact le_mul_of_one_le_right hL.le hb₁
  have hu : |u| ≤ B * L⁻¹ ^ 2 := by
    rw [inv_pow]
    exact (hK.2.2.1 _ _).trans (mul_le_mul_of_nonneg_right (by dsimp [B]; linarith) (by positivity))
  have hv : |v| ≤ B * L⁻¹ ^ 2 :=
    (hK.2.2.2.1 _ _).trans (mul_le_mul (by dsimp [B]; linarith) hden (by positivity) (by positivity))
  have hu₀ : |u₀| ≤ B * L⁻¹ ^ 2 := by
    rw [inv_pow]
    exact (hK₀.2.2.1 x y).2.2.1.trans
      (mul_le_mul_of_nonneg_right (by dsimp [B]; linarith) (by positivity))
  have hv₀ : |v₀| ≤ B * L⁻¹ ^ 2 := by
    simpa only [mul_zero] using ((hK₀.2.2.1 x y).2.2.2.trans
      (mul_le_mul (by dsimp [B]; linarith) hden (by positivity) (by positivity)))
  let D := (1 + b) * U * L⁻¹ ^ 2 * (1 + d) * r
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hdU : |u - u₀| ≤ D := by
    have H : ∀ (T : ℕ), ∀ [NeZero T], T = levelSide Q b M m →
        |levelZeroCov b m T ν t (coef_reduce (b ^ (m - 0) * T) x)
          (coef_reduce (b ^ (m - 0) * T) y) - u₀| ≤ U * L⁻¹ ^ 2 * (1 + d) * r := by
      intro T _ hT
      subst T
      simpa only [Nat.sub_zero, x, add_sub_cancel_left] using hlong Q M hQ hθ s m hm.le ν hν x y
    exact (H (b * N) hside).trans (by
      dsimp only [D]
      nlinarith only [show 0 ≤ (b : ℝ) * U * L⁻¹ ^ 2 * (1 + d) * r by positivity])
  have hdV : |v - v₀| ≤ D := by
    have H := hlong Q M hQ hθ s (m + 1) (by omega) ν hν x y
    rw [s.sched_succ (NeZero.ne b)] at H
    simp only [x, add_sub_cancel_left] at H
    refine H.trans ?_
    have hL' : (b : ℝ) ^ (m + 1) = L * b := pow_succ _ _
    have hden' : (((b : ℝ) ^ (m + 1))⁻¹) ^ 2 ≤ L⁻¹ ^ 2 := by simpa only [inv_pow] using hden
    have hdist : siteNorm (torusLift z) / (b : ℝ) ^ (m + 1) ≤ d :=
      div_le_div_of_nonneg_left (sqrt_nonneg _) hL (by rw [hL']; exact le_mul_of_one_le_right hL.le hb₁)
    have hR : (b : ℝ) ^ (m + 1) / (b : ℝ) ^ s.n = b * r := by rw [hL']; dsimp [r]; ring
    rw [hR]
    refine (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hden' hU.le)
      (add_le_add_right hdist 1) (add_nonneg (a := (1 : ℝ)) zero_le_one
        (div_nonneg (sqrt_nonneg _) (show 0 ≤ (b : ℝ) ^ (m + 1) by positivity)))
      (by positivity)) le_rfl (by positivity) (by positivity)).trans ?_
    dsimp only [D]
    nlinarith only [show 0 ≤ U * L⁻¹ ^ 2 * (1 + d) * r by positivity]
  have hdiff : |(u - v) - (u₀ - v₀)| ≤
      2 * V * L⁻¹ ^ 2 * r * exp (-(a / 2) * d) := by
    have H := hshort N hN m hν ht y z
    rw [hpow 1] at H
    simp only [pow_one, stepDecreaseZ4, mul_zero] at H
    have hsmall : √t + ((b * N : ℕ) : ℝ)⁻¹ ≤ 2 * r := by linarith only [hroot, hinv]
    exact H.trans ((mul_le_mul (mul_le_mul_of_nonneg_left hsmall (by positivity))
      (hrates e ((half_le_self ha.le).trans (min_le_left _ _))) (exp_nonneg _) (by positivity)).trans_eq (by ring))
  have hdrop : |u₀ - v₀| ≤ B₀ * L⁻¹ ^ 2 * exp (-a * d) := by
    have H := hK₀.2.2.2.2 1 (by simp) x y
    simp only [stepDecreaseZ4, pow_one, mul_zero, Nat.mul_one, x, add_sub_cancel_left] at H
    rw [← inv_pow ((b : ℝ) ^ m) 2] at H
    refine H.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity))
    rw [pow_succ]
    change -c * siteNorm (torusLift z) / (L * b) ≤ -a * d
    rw [show -c * siteNorm (torusLift z) / (L * b) = -(c / b) * d by dsimp [d]; ring]
    exact mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) hd₀
  have H := coef_power_drop_difference (show 0 ≤ B * L⁻¹ ^ 2 by positivity) hD
    (show 0 ≤ B₀ * L⁻¹ ^ 2 * exp (-a * d) by positivity)
    (show 0 ≤ 2 * V * L⁻¹ ^ 2 * r * exp (-(a / 2) * d) by positivity)
    hu hv hu₀ hv₀ hdU hdV hdrop hdiff k hkk
  rw [hpow k]
  simp only [stepDecreaseZ4, mul_zero]
  refine H.trans ?_
  have hW := coef_one_add_mul_exp ha hd₀
  have hBp (j : ℕ) (hj : j ≤ 2) : B ^ j ≤ B ^ 2 := pow_le_pow_right₀ hB hj
  change _ ≤ C * (L ^ (2 * k))⁻¹ * r * exp (-(a / 2) * d)
  rw [← inv_pow L (2 * k)]
  rcases hkk with rfl | rfl <;> norm_num only [Nat.reduceSub, Nat.reduceMul, pow_zero, pow_one]
  · have h₁ := mul_le_mul_of_nonneg_right (hBp 1 (by omega))
      (show 0 ≤ 2 * V * L⁻¹ ^ 4 * r * exp (-(a / 2) * d) * 3 by positivity)
    have h₂ := mul_le_mul_of_nonneg_right hB
      (show 0 ≤ B₀ * (6 * ((1 + b) * U)) * L⁻¹ ^ 4 * r * ((1 + d) * exp (-a * d)) by positivity)
    have h₃ := mul_le_mul_of_nonneg_left hW
      (show 0 ≤ B₀ * (6 * ((1 + b) * U) * B) * L⁻¹ ^ 4 * r by positivity)
    dsimp only [C, D]
    nlinarith only [h₁, h₂, h₃]
  · have h₃ := mul_le_mul_of_nonneg_left hW
      (show 0 ≤ B₀ * (6 * ((1 + b) * U) * B) * L⁻¹ ^ 6 * r by positivity)
    dsimp only [C, D]
    nlinarith only [h₃]

end Phi44.Proofs
