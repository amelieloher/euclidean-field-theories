module

public import Phi44.Statements.S8a.Reference
public import Phi44.Statements.S7.GaussianReference
public import Phi44.Statements.Foundations.S7.ReferenceChain
public import Phi44.Statements.Foundations.S7.ReferenceCompose
import Phi44.Proofs.S8b.Coef.ContractionNorm
import Phi44.Proofs.S8b.Coef.ProfileStiffness
import Phi44.Proofs.S8b.Coef.Stiffness
import Phi44.Proofs.S7.Levels.Geometry
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stiffness Lipschitz estimate for the quartic step tensor

The localized bounds for the conditional covariance, interpolation and
quartic profiles combine with the uniform entrywise bound for the long
covariance line (paper lines 2124 and 2138).
-/

open Matrix Real

namespace Phi44.Proofs

private theorem coef_graph_scale_cast {s s' N : ℕ} [NeZero s] [NeZero s'] [NeZero N]
    (e : s = s') (x : TorusSite (s * N)) (y : TorusSite N) :
    torusDist1 (siteCast (congrArg (fun k => k * N) e) x) (scaleSite s' y) =
      torusDist1 x (scaleSite s y) := by
  subst s'
  rfl

/-- The conditional mean for the next link has exponential Lipschitz control
at the next scale. -/
public theorem coef_refJ_stiffness (href : GaussianReference.Stmt) (hc : ReferenceChain.compose.Stmt) :
    ∃ a > (0 : ℝ), ∃ K > (0 : ℝ), ∀ (b : ℕ) [NeZero b], 3 ≤ b → Odd b →
      ∀ (N : ℕ) [NeZero N], Even N → ∀ (m : ℕ) (t : ℝ), t ∈ Set.Ioc (0 : ℝ) ((b : ℝ) ^ 2)⁻¹ →
      ∀ ν ∈ Set.Icc (1 / 2 : ℝ) 2, ∀ ν' ∈ Set.Icc (1 / 2 : ℝ) 2,
      ∀ x y, let W := K * exp (-a * torusDist1 x (scaleSite b y) / b)
        |refJ b m N ν t x y| ≤ W ∧
        |refJ b m N ν t x y - refJ b m N ν' t x y| ≤ W * |ν - ν'| := by
  obtain ⟨a, ha, K, hK, hmean⟩ := coef_condMean_stiffness href
  refine ⟨a, ha, K, hK, ?_⟩
  intro b _ hb ho N _ hN m t ht ν hν ν' hν' x y W
  have hb₀ : (1 : ℝ) ≤ b := by exact_mod_cast Nat.one_le_of_lt (NeZero.pos b)
  have ht' : (b : ℝ) ^ 2 * t ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨mul_pos (by positivity) ht.1, by
      rw [mul_comm]
      exact (le_div_iff₀ (show 0 < (b : ℝ) ^ 2 by positivity)).mp (by simpa only [one_div] using ht.2)⟩
  have hν₀ : 0 < ν := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hν.1
  have hν'₀ : 0 < ν' := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hν'.1
  have hpow : b = b ^ (m + 1 - m) := by rw [show m + 1 - m = 1 by omega, pow_one]
  let e := siteCast (congrArg (fun k => k * N) hpow)
  have he : torusDist1 (e x) (scaleSite (b ^ (m + 1 - m)) y) =
      torusDist1 x (scaleSite b y) := coef_graph_scale_cast hpow x y
  have hlink p (hp : 0 < p) :
      refJ b m N p t x y = condMean b m (m + 1) N p ((b : ℝ) ^ 2 * t) (e x) y :=
    (hc b ho N p t hp ht.1).2.2 m x y
  have h := hmean b hb ho N hN (m + 1) m m.le_succ _ ht' ν hν ν' hν' (e x) y
  dsimp only at h
  rw [← hlink ν hν₀, ← hlink ν' hν'₀, he,
    show (b : ℝ) ^ (m + 1 - m) = b by rw [show m + 1 - m = 1 by omega, pow_one]] at h
  have hW : K / b * exp (-a * torusDist1 x (scaleSite b y) / b) ≤ W := by
    exact mul_le_mul_of_nonneg_right (div_le_self hK.le hb₀) (exp_nonneg _)
  exact ⟨h.1.trans hW, h.2.trans (mul_le_mul_of_nonneg_right hW (abs_nonneg _))⟩

/-- Passing from Euclidean to graph distance costs a factor of two in the rate. -/
public theorem coef_graph_decay {N : ℕ} [NeZero N] {a r B : ℝ}
    (ha : 0 ≤ a) (hr : 2 * r ≤ a) (hB : 0 ≤ B)
    {x y : TorusSite N} {v : ℝ} (h : v ≤ B * exp (-a * torusDist x y)) :
    v ≤ B * exp (-r * torusDist1 x y) := by
  refine h.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hB)
  have hh := levels_dist1_le_two_dist x y
  have hd : 0 ≤ (torusDist1 x y : ℝ) := Nat.cast_nonneg _
  nlinarith only [mul_le_mul_of_nonneg_left hh ha, mul_le_mul_of_nonneg_right hr hd]

private theorem coef_cov_stiffness_at
    (href : ReferenceTotals.partRef.Stmt) :
    ∃ K > (0 : ℝ), ∀ (b : ℕ) [NeZero b], 3 ≤ b → Odd b →
      ∀ (N : ℕ) [NeZero N], Even N → ∀ (m : ℕ) (t : ℝ), t ∈ Set.Ioc (0 : ℝ) 1 →
      1 ≤ t * (N : ℝ) ^ 2 →
      ∀ ν ∈ Set.Icc (1 / 2 : ℝ) 2, ∀ ν' ∈ Set.Icc (1 / 2 : ℝ) 2,
      ∀ x y, |refCov b m N ν t x y - refCov b m N ν' t x y| ≤ K * |ν - ν'| := by
  obtain ⟨_, _, K, hK, href⟩ := href
  refine ⟨K, hK, ?_⟩
  intro b _ hb ho N _ hN m t ht hsize ν hν ν' hν' x y
  have h p (hp : p ∈ Set.Icc (1 / 2 : ℝ) 2) := href b hb ho N hN m p hp t ht hsize
  simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun p hp => ((h p hp).2.1 x y).1.hasDerivAt.hasDerivWithinAt)
    (fun p hp => (Real.norm_eq_abs _).trans_le ((h p hp).2.2.2.2.2.2.2.1 x y))
    (convex_Icc (1 / 2 : ℝ) 2) hν' hν

/-- The quartic step tensors are Lipschitz in the stiffness uniformly in
the level and in the side of the torus. This applies also at the primed
level since the torus and its mass satisfy the same conditions. -/
public theorem coef_stepN_stiffness
    (href : GaussianReference.Stmt) (htotal : ReferenceTotals.partRef.Stmt)
    (hr : ReferenceChain.Stmt) (hc : ReferenceChain.compose.Stmt) :
    ∃ r > (0 : ℝ), ∀ ϱ ∈ Set.Icc (0 : ℝ) r, ∀ (b : ℕ) [NeZero b], 3 ≤ b → Odd b →
      ∃ K > (0 : ℝ), ∀ (N : ℕ) [NeZero N], Even N → ∀ (m : ℕ) (t : ℝ),
        t ∈ Set.Ioc (0 : ℝ) ((b : ℝ) ^ 2)⁻¹ → 1 ≤ t * ((b * N : ℕ) : ℝ) ^ 2 →
        ∀ ν ∈ Set.Icc (1 / 2 : ℝ) 2, ∀ ν' ∈ Set.Icc (1 / 2 : ℝ) 2,
        norm4 ϱ (fun xs => stepN b m N ν t xs - stepN b m N ν' t xs) ≤ K * |ν - ν'| := by
  obtain ⟨p, hp, P, hP, hprofile⟩ := coef_quarticProfile_stiffness href
  obtain ⟨j, hj, J, hJ, hlink⟩ := coef_refJ_stiffness href hc
  obtain ⟨g, hg, hgamma⟩ := coef_gamma_stiffness href
  obtain ⟨c, hc₀, C, hC, hbase⟩ := href
  obtain ⟨V, hV, hcov⟩ := coef_cov_stiffness_at htotal
  let a := min p (min j (min (c / 2) (g / 2)))
  have ha : 0 < a := by dsimp [a]; positivity
  have hap : a ≤ p := min_le_left _ _
  have haj : a ≤ j := le_trans (min_le_right _ _) (min_le_left _ _)
  have hac : a ≤ c / 2 := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hag : a ≤ g / 2 := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
  refine ⟨a / 8, by positivity, ?_⟩
  intro ϱ hϱ b _ hb ho
  obtain ⟨G, hG, hgamma⟩ := hgamma b hb ho
  have hb₀ : (1 : ℝ) ≤ b := by exact_mod_cast Nat.one_le_of_lt (NeZero.pos b)
  have hbp : (0 : ℝ) < b := zero_lt_one.trans_le hb₀
  let α := a / (b : ℝ)
  let U := P + J + 3 * C
  let D := P + J + 2 * V + G
  let S := (2 * (1 - exp (-(α / 2)))⁻¹) ^ 4
  let W := (2 * (1 - exp (-(α * b / 32)))⁻¹) ^ 4
  have hα : 0 < α := div_pos ha hbp
  have hU : 0 < U := by dsimp [U]; positivity
  have hD₀ : 0 < D := by dsimp [D]; positivity
  have hS : 0 < S := by
    have hh := exp_lt_one_iff.mpr (show -(α / 2) < 0 by linarith)
    dsimp [S]
    positivity
  have hW : 0 < W := by
    have hh := exp_lt_one_iff.mpr (show -(α * b / 32) < 0 by linarith [mul_pos hα hbp])
    dsimp [W]
    positivity
  refine ⟨432 * U ^ 7 * D * S ^ 8 * W ^ 3, by positivity, ?_⟩
  intro N _ hN m t ht hsize ν hν ν' hν'
  have ht₁ : t ∈ Set.Ioc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans (inv_le_one_of_one_le₀ (one_le_pow₀ hb₀))⟩
  have hN' : Even (b * N) := hN.mul_left _
  have hν₀ : 0 < ν := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hν.1
  have hν'₀ : 0 < ν' := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hν'.1
  let Δ := |ν - ν'|
  have hΔ : 0 ≤ Δ := abs_nonneg _
  let δ := D * Δ
  have hδ : 0 ≤ δ := mul_nonneg hD₀.le hΔ
  have hr₀ : 8 * ϱ ≤ α * b := by
    rw [div_mul_cancel₀ _ hbp.ne']
    linarith only [hϱ.2]
  have hαp : α ≤ p := (div_le_self ha.le hb₀).trans hap
  have hαj : α ≤ j / b := div_le_div_of_nonneg_right haj hbp.le
  have hαc : 2 * α ≤ c / b := by
    dsimp only [α]
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith only [hac]) hbp.le
  have hαg : 2 * α ≤ g / b := by
    dsimp only [α]
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith only [hag]) hbp.le
  have hP₁ : P ≤ U := by dsimp [U]; linarith
  have hP₂ : P ≤ D := by dsimp [D]; linarith
  have hJ₁ : J ≤ U := by dsimp [U]; linarith
  have hJ₂ : J ≤ D := by dsimp [D]; linarith
  have hC₁ : C ≤ U := by dsimp [U]; linarith
  have hG₂ : G ≤ D := by dsimp [D]; linarith
  have hgrow {A B k k' d : ℝ} (hAB : A ≤ B) (hB : 0 ≤ B) (hkk : k ≤ k') (hd : 0 ≤ d) :
      A * exp (-k' * d) ≤ B * exp (-k * d) :=
    mul_le_mul hAB (exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_right hkk hd]))
      (exp_nonneg _) hB
  have hPbase v (hv : v ∈ Set.Icc (1 / 2 : ℝ) 2) (x r e f : TorusSite (b * N)) :
      |quarticProfile b m (b * N) v t ![x, r, e, f]| ≤
        U * exp (-α * (torusDist1 x r + torusDist1 x e + torusDist1 x f)) :=
    (hprofile b hb ho (b * N) hN' m t ht₁ v hv v hv x r e f).1.trans
      (hgrow hP₁ hU.le hαp (by positivity))
  have hPdiff (x r e f : TorusSite (b * N)) :
      |quarticProfile b m (b * N) ν t ![x, r, e, f] - quarticProfile b m (b * N) ν' t ![x, r, e, f]| ≤
        δ * exp (-α * (torusDist1 x r + torusDist1 x e + torusDist1 x f)) := by
    refine (hprofile b hb ho (b * N) hN' m t ht₁ ν hν ν' hν' x r e f).2.trans ?_
    change P * exp _ * Δ ≤ _
    rw [mul_right_comm P]
    exact hgrow (mul_le_mul_of_nonneg_right hP₂ hΔ) hδ hαp (by positivity)
  have hJbase v (hv : v ∈ Set.Icc (1 / 2 : ℝ) 2) x y :
      |refJ b m N v t x y| ≤ U * exp (-α * torusDist1 x (scaleSite b y)) := by
    have hh := (hlink b hb ho N hN m t ht v hv v hv x y).1
    rw [show -j * (torusDist1 x (scaleSite b y) : ℝ) / b =
        -(j / (b : ℝ)) * torusDist1 x (scaleSite b y) by ring] at hh
    exact hh.trans (hgrow hJ₁ hU.le hαj (by positivity))
  have hJdiff x y : |refJ b m N ν t x y - refJ b m N ν' t x y| ≤
      δ * exp (-α * torusDist1 x (scaleSite b y)) := by
    have hh := (hlink b hb ho N hN m t ht ν hν ν' hν' x y).2
    rw [show -j * (torusDist1 x (scaleSite b y) : ℝ) / b =
        -(j / (b : ℝ)) * torusDist1 x (scaleSite b y) by ring, mul_right_comm J] at hh
    exact hh.trans (hgrow (mul_le_mul_of_nonneg_right hJ₂ hΔ) hδ hαj (by positivity))
  have hGbase v (hv : v ∈ Set.Icc (1 / 2 : ℝ) 2) x y :
      |refGamma b m N v t x y| ≤ U * exp (-α * torusDist1 x y) := by
    have hh := (hbase b hb ho).2 N hN m v hv t ht₁ x y
    rw [show -c * torusDist x y / b = -(c / (b : ℝ)) * torusDist x y by ring] at hh
    exact (coef_graph_decay (by positivity) hαc hC.le hh).trans
      (mul_le_mul_of_nonneg_right hC₁ (exp_nonneg _))
  have hGdiff x y : |refGamma b m N ν t x y - refGamma b m N ν' t x y| ≤
      δ * exp (-α * torusDist1 x y) := by
    have hh := hgamma N hN m t ht₁ ν hν ν' hν' x y
    rw [show -g * torusDist x y / b = -(g / (b : ℝ)) * torusDist x y by ring] at hh
    exact (coef_graph_decay (by positivity) hαg (by positivity) hh).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hG₂ hΔ) (exp_nonneg _))
  have hCbase x y : |((2 : ℝ) • refCov b m (b * N) ν t - refGamma b m N ν t) x y| ≤ U := by
    have hh := ((hbase b hb ho).1 (b * N) hN' m ν hν t ht₁).2.2.2.2.2.2.2.1 hsize x y
    have hv : |refCov b m (b * N) ν t x y| ≤ C := hh.trans (div_le_self hC.le
      (one_le_pow₀ (le_add_of_nonneg_right (show 0 ≤ torusDist x y from Real.sqrt_nonneg _))))
    have hg₀ := (hbase b hb ho).2 N hN m ν hν t ht₁ x y
    have hg₁ : |refGamma b m N ν t x y| ≤ C := hg₀.trans <|
      mul_le_of_le_one_right hC.le (exp_le_one_iff.mpr (by
        exact div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc₀.le) (Real.sqrt_nonneg _)) hbp.le))
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    dsimp only [U]
    linarith only [hv, hg₁, hP.le, hJ.le]
  have hCdiff x y : |((((2 : ℝ) • refCov b m (b * N) ν t - refGamma b m N ν t) -
      ((2 : ℝ) • refCov b m (b * N) ν' t - refGamma b m N ν' t)) x y)| ≤ δ := by
    have hv := hcov b hb ho (b * N) hN' m t ht₁ hsize ν hν ν' hν' x y
    have hg₀ := hgamma N hN m t ht₁ ν hν ν' hν' x y
    have hg₁ : |refGamma b m N ν t x y - refGamma b m N ν' t x y| ≤ G * Δ := hg₀.trans <|
      mul_le_of_le_one_right (mul_nonneg hG.le hΔ) (exp_le_one_iff.mpr (by
        exact div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hg.le) (Real.sqrt_nonneg _)) hbp.le))
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    rw [show 2 * refCov b m (b * N) ν t x y - refGamma b m N ν t x y -
        (2 * refCov b m (b * N) ν' t x y - refGamma b m N ν' t x y) =
        2 * (refCov b m (b * N) ν t x y - refCov b m (b * N) ν' t x y) -
          (refGamma b m N ν t x y - refGamma b m N ν' t x y) by ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    dsimp only [δ, D]
    nlinarith only [hv, hg₁, mul_nonneg hP.le hΔ, mul_nonneg hJ.le hΔ]
  exact (coef_stepN_kernel_difference hr hc b ho N m m ν t ν' t hν₀ ht.1 hν'₀ ht.1
    hα hU.le hδ hϱ.1 hr₀ (hPbase ν hν) (hPbase ν' hν') hPdiff
    (hJbase ν hν) (hJbase ν' hν') hJdiff (hGbase ν hν) (hGbase ν' hν') hGdiff hCbase hCdiff).trans_eq
      (by dsimp only [δ, Δ, S, W]; ring)

end Phi44.Proofs
