module

public import Phi44.Statements.S7.ConsecutiveLevels
public import Phi44.Statements.S7.GaussianReference
public import Phi44.Statements.Foundations.S7.ReferenceChain
public import Phi44.Statements.Foundations.S7.ReferenceCompose
import Phi44.Proofs.S8b.Coef.ContractionNorm
import Phi44.Proofs.S8b.Coef.ProfileStiffness
import Phi44.Proofs.S8b.Coef.StepNStiffness
import Phi44.Proofs.S7.Levels.Geometry
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Consecutive-level difference of the quartic step tensors

Use the graph-weighted contraction with the small estimates of `e.levels`
and `e.long`. For the two short matrix factors, interpolating the unweighted
difference with the separate localized bounds gives simultaneous smallness
and decay (paper line 2138).
-/

open Matrix Real Finset

namespace Phi44.Proofs

private theorem coef_norm4_pointwise {N : ℕ} [NeZero N] {ρ D : ℝ} (hρ : 0 ≤ ρ) (hD : 0 ≤ D)
    (F : (Fin 4 → TorusSite N) → ℝ) (hF : norm4 ρ F ≤ D) (a r e f : TorusSite N) :
    |F ![a, r, e, f]| ≤ D * exp (-(ρ / 8) * (torusDist1 a r + torusDist1 a e + torusDist1 a f)) := by
  let w (a r e f : TorusSite N) :=
    exp (ρ * (torusDist a r + torusDist a e + torusDist a f) / 4) * |F ![a, r, e, f]|
  let s := (torusDist1 a r : ℝ) + torusDist1 a e + torusDist1 a f
  let t := torusDist a r + torusDist a e + torusDist a f
  have hw (a r e f : TorusSite N) : 0 ≤ w a r e f := mul_nonneg (exp_nonneg _) (abs_nonneg _)
  have hh : w a r e f ≤ norm4 ρ F := by
    refine le_ciSup_of_le (Set.finite_range _).bddAbove a ?_
    exact (single_le_sum (f := w a r e) (fun v _ => hw a r e v) (mem_univ f)).trans <|
      (single_le_sum (f := fun z => ∑ v, w a r z v) (fun z _ => sum_nonneg fun v _ => hw a r z v)
        (mem_univ e)).trans <|
      single_le_sum (f := fun y => ∑ z, ∑ v, w a y z v)
        (fun y _ => sum_nonneg fun z _ => sum_nonneg fun v _ => hw a y z v) (mem_univ r)
  have hs : s ≤ 2 * t := by
    dsimp only [s, t]
    linarith only [levels_dist1_le_two_dist a r, levels_dist1_le_two_dist a e,
      levels_dist1_le_two_dist a f]
  have h := (hh.trans hF)
  change exp (ρ * t / 4) * |F ![a, r, e, f]| ≤ D at h
  calc
    _ ≤ D / exp (ρ * t / 4) := (le_div_iff₀ (exp_pos _)).mpr (by rwa [mul_comm])
    _ = D * exp (-(ρ * t / 4)) := by rw [exp_neg, div_eq_mul_inv]
    _ ≤ _ := mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by
      nlinarith only [mul_le_mul_of_nonneg_left hs hρ])) hD

private theorem coef_interpolate_levels {x A τ α d : ℝ} (hx : 0 ≤ x) (hA : 0 ≤ A) (hτ : 0 ≤ τ)
    (hflat : x ≤ A * τ ^ 2) (hlocal : x ≤ A * exp (-(2 * α) * d)) :
    x ≤ A * τ * exp (-α * d) := by
  apply (sq_le_sq₀ hx (by positivity)).mp
  calc
    _ ≤ (A * τ ^ 2) * (A * exp (-(2 * α) * d)) := by
      rw [pow_two]
      exact mul_le_mul hflat hlocal hx (by positivity)
    _ = _ := by
      rw [mul_pow, mul_pow, pow_two (exp _), ← exp_add]
      rw [show -α * d + -α * d = -(2 * α) * d by ring]
      ring

/-- The profiles, short lines and long lines at consecutive levels have
common bounds. Every difference gains one power of the scale. -/
public theorem coef_consecutive_step_factors
    (href : GaussianReference.Stmt) (hlevels : ConsecutiveLevels.Stmt)
    (hc : ReferenceChain.compose.Stmt) :
    ∃ r > (0 : ℝ), ∀ ϱ ∈ Set.Ioc (0 : ℝ) r, ∀ (b : ℕ) [NeZero b], 64 ≤ b → Odd b →
      ∃ c > (0 : ℝ), ∃ α > (0 : ℝ), ∃ U > (0 : ℝ), ∃ B > (0 : ℝ),
      8 * ϱ ≤ α * b ∧ ∀ (N : ℕ) [NeZero N], Even N →
        ∀ (m : ℕ), 1 ≤ m → ∀ (t : ℝ), t ∈ Set.Ioc (0 : ℝ) ((b : ℝ) ^ 2)⁻¹ →
        1 ≤ t * ((b * N : ℕ) : ℝ) ^ 2 → ∀ ν ∈ Set.Icc (1 / 2 : ℝ) 2,
      let δ := B * ((b : ℝ) ^ m) ^ (-c)
      let P k := quarticProfile b k (b * N) ν t
      let J k := refJ b k N ν t
      let G k := refGamma b k N ν t
      let C k := refCov b k (b * N) ν t
      let d (x y : TorusSite (b * N)) := (torusDist1 x y : ℝ)
      (∀ k x r e f, |P k ![x, r, e, f]| ≤ U * exp (-α * (d x r + d x e + d x f))) ∧
      (∀ x r e f, |(P m - P (m - 1)) ![x, r, e, f]| ≤ δ * exp (-α * (d x r + d x e + d x f))) ∧
      (∀ k x y, |J k x y| ≤ U * exp (-α * d x (scaleSite b y))) ∧
      (∀ x y, |(J m - J (m - 1)) x y| ≤ δ * exp (-α * d x (scaleSite b y))) ∧
      (∀ k x y, |G k x y| ≤ U * exp (-α * d x y)) ∧
      (∀ x y, |(G m - G (m - 1)) x y| ≤ δ * exp (-α * d x y)) ∧
      (∀ k x y, |C k x y| ≤ U) ∧ (∀ x y, |(C m - C (m - 1)) x y| ≤ δ) := by
  obtain ⟨p, hp, P, hP, hprofile⟩ := coef_quarticProfile_stiffness href
  obtain ⟨j, hj, J, hJ, hlink⟩ := coef_refJ_stiffness href hc
  obtain ⟨g, hg, C, hC, hbase⟩ := href
  obtain ⟨c, hc₀, r, hr₀, hlevels⟩ := hlevels
  let a := min p (min (j / 2) (g / 4))
  have ha : 0 < a := by dsimp [a]; positivity
  have hap : a ≤ p := min_le_left _ _
  have haj : 2 * a ≤ j := by
    have := (min_le_right p _).trans (min_le_left (j / 2) (g / 4))
    change a ≤ j / 2 at this
    linarith
  have hag : 4 * a ≤ g := by
    have := (min_le_right p _).trans (min_le_right (j / 2) (g / 4))
    change a ≤ g / 4 at this
    linarith
  refine ⟨min r (a / 8), by positivity, ?_⟩
  intro ϱ hϱ b _ hb ho
  have hϱr : ϱ ∈ Set.Ioc (0 : ℝ) r := ⟨hϱ.1, hϱ.2.trans (min_le_left _ _)⟩
  have hϱa : ϱ ≤ a / 8 := hϱ.2.trans (min_le_right _ _)
  have hb₃ : 3 ≤ b := by omega
  have hb₀ : (64 : ℝ) ≤ b := by exact_mod_cast hb
  have hbp : (0 : ℝ) < b := (by norm_num : (0 : ℝ) < 64).trans_le hb₀
  obtain ⟨B, hB, hshort, hlong⟩ := hlevels ϱ hϱr b hb₃ ho
  let α := min (a / (b : ℝ)) (ϱ / 8)
  let U := P + J + 3 * C
  let D := 4 * B + 4 * U
  have hα : 0 < α := lt_min (div_pos ha hbp) (div_pos hϱ.1 (by norm_num))
  have hU : 0 < U := by dsimp [U]; positivity
  have hD₀ : 0 < D := by dsimp [D]; positivity
  have hrw : 8 * ϱ ≤ α * b := by
    apply (div_le_iff₀ hbp).mp
    apply le_min
    · exact div_le_div_of_nonneg_right (by linarith) hbp.le
    · apply (div_le_iff₀ hbp).mpr
      nlinarith only [mul_le_mul_of_nonneg_left hb₀ hϱ.1.le]
  refine ⟨c / 2, by positivity, α, hα, U, hU, D, hD₀, hrw, ?_⟩
  intro N _ hN m hm t ht hsize ν hν
  have hb₁ : (1 : ℝ) ≤ b := (by norm_num : (1 : ℝ) ≤ 64).trans hb₀
  have ht₁ : t ∈ Set.Ioc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans (inv_le_one_of_one_le₀ (one_le_pow₀ hb₁))⟩
  have hN' : Even (b * N) := hN.mul_left _
  let L := (b : ℝ) ^ m
  let τ := L ^ (-(c / 2))
  let δ := D * τ
  have hL : 1 ≤ L := one_le_pow₀ hb₁
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hτ : 0 ≤ τ := rpow_nonneg hLp.le _
  have hτ₁ : τ ≤ 1 := rpow_le_one_of_one_le_of_nonpos hL (by linarith)
  have hτ₂ : τ ^ 2 = L ^ (-c) := by
    rw [pow_two]
    change L ^ (-(c / 2)) * L ^ (-(c / 2)) = _
    rw [← rpow_add hLp, show -(c / 2) + -(c / 2) = -c by ring]
  have hτsq : τ ^ 2 ≤ τ := by nlinarith only [mul_nonneg hτ (sub_nonneg.mpr hτ₁)]
  have hδ : 0 ≤ δ := mul_nonneg hD₀.le hτ
  have hαa : α ≤ a / b := min_le_left _ _
  have hαϱ : α ≤ ϱ / 8 := min_le_right _ _
  have hαp : α ≤ p := hαa.trans ((div_le_self ha.le hb₁).trans hap)
  have hαj : 2 * α ≤ j / b := by
    nlinarith only [mul_le_mul_of_nonneg_left hαa (show (0 : ℝ) ≤ 2 by norm_num),
      div_le_div_of_nonneg_right haj hbp.le, show 2 * (a / b) = (2 * a) / b by ring]
  have hαg : 2 * (2 * α) ≤ g / b := by
    nlinarith only [mul_le_mul_of_nonneg_left hαa (show (0 : ℝ) ≤ 4 by norm_num),
      div_le_div_of_nonneg_right hag hbp.le, show 4 * (a / b) = (4 * a) / b by ring]
  have hP₁ : P ≤ U := by dsimp [U]; linarith
  have hJ₁ : J ≤ U := by dsimp [U]; linarith
  have hC₁ : C ≤ U := by dsimp [U]; linarith
  have hBD : B ≤ D := by dsimp [D]; linarith
  have h2BD : 2 * B ≤ D := by dsimp [D]; linarith
  have h2UD : 2 * U ≤ D := by dsimp [D]; linarith
  have hgrow {A B k k' d : ℝ} (hAB : A ≤ B) (hB : 0 ≤ B) (hkk : k ≤ k') (hd : 0 ≤ d) :
      A * exp (-k' * d) ≤ B * exp (-k * d) :=
    mul_le_mul hAB (exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_right hkk hd]))
      (exp_nonneg _) hB
  have hPbase k (x r e f : TorusSite (b * N)) :
      |quarticProfile b k (b * N) ν t ![x, r, e, f]| ≤
        U * exp (-α * (torusDist1 x r + torusDist1 x e + torusDist1 x f)) :=
    (hprofile b hb₃ ho (b * N) hN' k t ht₁ ν hν ν hν x r e f).1.trans
      (hgrow hP₁ hU.le hαp (by positivity))
  have hl := hlong (b * N) hN' m hm ν hν t ht₁
  have hPdiff (x r e f : TorusSite (b * N)) :
      |quarticProfile b m (b * N) ν t ![x, r, e, f] - quarticProfile b (m - 1) (b * N) ν t ![x, r, e, f]| ≤
        δ * exp (-α * (torusDist1 x r + torusDist1 x e + torusDist1 x f)) := by
    refine (coef_norm4_pointwise hϱ.1.le (show 0 ≤ B * L ^ (-c) by positivity) _ hl.2 x r e f).trans ?_
    rw [← hτ₂]
    exact hgrow (mul_le_mul hBD hτsq (sq_nonneg _) hD₀.le) hδ hαϱ (by positivity)
  have hJbase k x y :
      |refJ b k N ν t x y| ≤ U * exp (-(2 * α) * torusDist1 x (scaleSite b y)) := by
    have hh := (hlink b hb₃ ho N hN k t ht ν hν ν hν x y).1
    rw [show -j * (torusDist1 x (scaleSite b y) : ℝ) / b =
        -(j / (b : ℝ)) * torusDist1 x (scaleSite b y) by ring] at hh
    exact hh.trans (hgrow hJ₁ hU.le hαj (by positivity))
  have hGbase k x y : |refGamma b k N ν t x y| ≤ U * exp (-(2 * α) * torusDist1 x y) := by
    have hh := (hbase b hb₃ ho).2 N hN k ν hν t ht₁ x y
    rw [show -g * torusDist x y / b = -(g / (b : ℝ)) * torusDist x y by ring] at hh
    exact (coef_graph_decay (by positivity) hαg hC.le hh).trans
      (mul_le_mul_of_nonneg_right hC₁ (exp_nonneg _))
  have hsmall x y y' : |(refCov b m (b * N) ν t)⁻¹ x y - (refCov b (m - 1) (b * N) ν t)⁻¹ x y| +
      |refGamma b m N ν t x y - refGamma b (m - 1) N ν t x y| +
      |refJ b m N ν t x y' - refJ b (m - 1) N ν t x y'| ≤ 2 * B * τ ^ 2 := by
    refine (hshort N hN m hm ν hν t ht₁ x y y').trans ?_
    have he (d : ℝ) (hd : 0 ≤ d) : exp (-c * d / b) ≤ 1 :=
      exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr hc₀.le) hd) hbp.le)
    have h₁ := he (torusDist x y) (Real.sqrt_nonneg _)
    have h₂ := he (torusDist x (scaleSite b y')) (Real.sqrt_nonneg _)
    rw [← hτ₂]
    calc
      _ ≤ B * τ ^ 2 * (1 + 1) :=
        mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by positivity)
      _ = _ := by ring
  have hJdiff x y : |refJ b m N ν t x y - refJ b (m - 1) N ν t x y| ≤
      δ * exp (-α * torusDist1 x (scaleSite b y)) := by
    apply coef_interpolate_levels (abs_nonneg _) hD₀.le hτ
    · have h := hsmall x x y
      exact (le_add_of_nonneg_left (add_nonneg (abs_nonneg _) (abs_nonneg _))).trans
        (h.trans (mul_le_mul_of_nonneg_right h2BD (sq_nonneg _)))
    · refine (abs_sub _ _).trans ((add_le_add (hJbase m x y) (hJbase (m - 1) x y)).trans ?_)
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (by linarith only [h2UD]) (exp_nonneg _)
  have hGdiff x y : |refGamma b m N ν t x y - refGamma b (m - 1) N ν t x y| ≤
      δ * exp (-α * torusDist1 x y) := by
    apply coef_interpolate_levels (abs_nonneg _) hD₀.le hτ
    · have h := hsmall x y 0
      exact ((le_add_of_nonneg_left (abs_nonneg _)).trans (le_add_of_nonneg_right (abs_nonneg _))).trans
        (h.trans (mul_le_mul_of_nonneg_right h2BD (sq_nonneg _)))
    · refine (abs_sub _ _).trans ((add_le_add (hGbase m x y) (hGbase (m - 1) x y)).trans ?_)
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (by linarith only [h2UD]) (exp_nonneg _)
  have hCbase k x y : |refCov b k (b * N) ν t x y| ≤ U := by
    have hh := ((hbase b hb₃ ho).1 (b * N) hN' k ν hν t ht₁).2.2.2.2.2.2.2.1 hsize x y
    exact (hh.trans (div_le_self hC.le (one_le_pow₀ (le_add_of_nonneg_right (Real.sqrt_nonneg _))))).trans hC₁
  have hCdiff x y : |(refCov b m (b * N) ν t - refCov b (m - 1) (b * N) ν t) x y| ≤ δ := by
    have hv := hl.1 x y
    rw [← hτ₂] at hv
    exact hv.trans (mul_le_mul hBD hτsq (sq_nonneg _) hD₀.le)
  have hweak : α ≤ 2 * α := by linarith
  exact ⟨hPbase, hPdiff, fun k x y => (hJbase k x y).trans (hgrow le_rfl hU.le hweak (by positivity)),
    hJdiff, fun k x y => (hGbase k x y).trans (hgrow le_rfl hU.le hweak (by positivity)),
    hGdiff, hCbase, hCdiff⟩

/-- At fixed mass and stiffness the quartic step tensor changes by a power
of the block length between consecutive levels. -/
public theorem coef_stepN_consecutive
    (href : GaussianReference.Stmt) (hlevels : ConsecutiveLevels.Stmt)
    (hr : ReferenceChain.Stmt) (hc : ReferenceChain.compose.Stmt) :
    ∃ r > (0 : ℝ), ∀ ϱ ∈ Set.Ioc (0 : ℝ) r, ∀ (b : ℕ) [NeZero b], 64 ≤ b → Odd b →
      ∃ c > (0 : ℝ), ∃ K > (0 : ℝ), ∀ (N : ℕ) [NeZero N], Even N →
        ∀ (m : ℕ), 1 ≤ m → ∀ (t : ℝ), t ∈ Set.Ioc (0 : ℝ) ((b : ℝ) ^ 2)⁻¹ →
        1 ≤ t * ((b * N : ℕ) : ℝ) ^ 2 → ∀ ν ∈ Set.Icc (1 / 2 : ℝ) 2,
        norm4 ϱ (fun xs => stepN b m N ν t xs - stepN b (m - 1) N ν t xs) ≤
          K * ((b : ℝ) ^ m) ^ (-c) := by
  obtain ⟨r, hr₀, h⟩ := coef_consecutive_step_factors href hlevels hc
  refine ⟨r, hr₀, ?_⟩
  intro ϱ hϱ b _ hb ho
  obtain ⟨c, hc₀, α, hα, U, hU, B, hB, hrate, h⟩ := h ϱ hϱ b hb ho
  let S := (2 * (1 - exp (-(α / 2)))⁻¹) ^ 4
  let W := (2 * (1 - exp (-(α * b / 32)))⁻¹) ^ 4
  have hS : 0 < S := by
    have hh := exp_lt_one_iff.mpr (show -(α / 2) < 0 by linarith)
    dsimp [S]
    positivity
  have hW : 0 < W := by
    have hb' : (0 : ℝ) < b := Nat.cast_pos.mpr (NeZero.pos b)
    have hh := exp_lt_one_iff.mpr (show -(α * b / 32) < 0 by linarith [mul_pos hα hb'])
    dsimp [W]
    positivity
  refine ⟨c, hc₀, 432 * (3 * U) ^ 7 * (3 * B) * S ^ 8 * W ^ 3, by positivity, ?_⟩
  intro N _ hN m hm t ht hsize ν hν
  let δ := B * ((b : ℝ) ^ m) ^ (-c)
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hν₀ : 0 < ν := by linarith [hν.1]
  obtain ⟨hP, hPd, hJ, hJd, hG, hGd, hC, hCd⟩ := h N hN m hm t ht hsize ν hν
  have hU₃ : U ≤ 3 * U := by linarith
  have hδ₃ : δ ≤ 3 * δ := by linarith
  have hE (x y : TorusSite (b * N)) : exp (-α * (torusDist1 x y : ℝ)) ≤ 1 :=
    exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα.le) (Nat.cast_nonneg _))
  have hΓbound (k : ℕ) (x y : TorusSite (b * N)) : |refGamma b k N ν t x y| ≤ U :=
    (hG k x y).trans (mul_le_of_le_one_right hU.le (hE x y))
  have hΓdiff x y : |(refGamma b m N ν t - refGamma b (m - 1) N ν t) x y| ≤ δ :=
    (hGd x y).trans (mul_le_of_le_one_right hδ (hE x y))
  have hlong x y : |((2 : ℝ) • refCov b m (b * N) ν t - refGamma b m N ν t) x y| ≤ 3 * U := by
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith only [hC m x y, hΓbound m x y]
  have hlong' x y : |(((2 : ℝ) • refCov b m (b * N) ν t - refGamma b m N ν t) -
      ((2 : ℝ) • refCov b (m - 1) (b * N) ν t - refGamma b (m - 1) N ν t)) x y| ≤ 3 * δ := by
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at *
    rw [show 2 * refCov b m (b * N) ν t x y - refGamma b m N ν t x y -
        (2 * refCov b (m - 1) (b * N) ν t x y - refGamma b (m - 1) N ν t x y) =
      2 * (refCov b m (b * N) ν t x y - refCov b (m - 1) (b * N) ν t x y) -
        (refGamma b m N ν t x y - refGamma b (m - 1) N ν t x y) by ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith only [hCd x y, hΓdiff x y]
  exact (coef_stepN_kernel_difference hr hc b ho N m (m - 1) ν t ν t hν₀ ht.1 hν₀ ht.1
    hα (by positivity : 0 ≤ 3 * U) (by positivity : 0 ≤ 3 * δ) hϱ.1.le hrate
    (fun x y z w => (hP m x y z w).trans (mul_le_mul_of_nonneg_right hU₃ (exp_nonneg _)))
    (fun x y z w => (hP (m - 1) x y z w).trans (mul_le_mul_of_nonneg_right hU₃ (exp_nonneg _)))
    (fun x y z w => (hPd x y z w).trans (mul_le_mul_of_nonneg_right hδ₃ (exp_nonneg _)))
    (fun x y => (hJ m x y).trans (mul_le_mul_of_nonneg_right hU₃ (exp_nonneg _)))
    (fun x y => (hJ (m - 1) x y).trans (mul_le_mul_of_nonneg_right hU₃ (exp_nonneg _)))
    (fun x y => (hJd x y).trans (mul_le_mul_of_nonneg_right hδ₃ (exp_nonneg _)))
    (fun x y => (hG m x y).trans (mul_le_mul_of_nonneg_right hU₃ (exp_nonneg _)))
    (fun x y => (hG (m - 1) x y).trans (mul_le_mul_of_nonneg_right hU₃ (exp_nonneg _)))
    (fun x y => (hGd x y).trans (mul_le_mul_of_nonneg_right hδ₃ (exp_nonneg _)))
    hlong hlong').trans_eq (by dsimp only [δ, S, W]; ring)

end Phi44.Proofs
