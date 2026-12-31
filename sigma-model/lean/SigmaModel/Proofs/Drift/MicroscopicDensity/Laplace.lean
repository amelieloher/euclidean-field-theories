module

public import SigmaModel.Proofs.Drift.MicroscopicDensity.Chart
public import SigmaModel.Proofs.Drift.MicroscopicDensity.Gaussian
import SigmaModel.Proofs.Bg.Complex.Laplace.LaplaceTwo
import SigmaModel.Proofs.Bg.Gauss2.Inverse.Envelope
import Mathlib.Analysis.Asymptotics.Lemmas

/-! # The second-order microscopic integral, L2513–L2525 -/

public section

open Asymptotics Filter Finset MeasureTheory Matrix
open scoped Topology Matrix
open SigmaModel.GaussianCoordinates

namespace SigmaModel.DriftMicroDensity

noncomputable section

variable {s d : ℕ} [NeZero s]

private abbrev Radii (s : ℕ) := Site s s → ℝ

private theorem card_sites (s : ℕ) [NeZero s] :
    (Fintype.card (Site s s) : ℝ) = (s : ℝ) ^ 2 := by
  simp [Fintype.card_prod, ZMod.card, pow_two]

private def areaApprox (d : ℕ) (q : Radii s) : ℝ :=
  let v := (s : ℝ) ^ 2
  (1 - d / v) / 2 * (∑ x, q x) + ((1 / 4 - d / (8 * v)) * (∑ x, q x ^ 2) -
    d / (8 * v ^ 2) * (∑ x, q x) ^ 2)

private def heightEnergy (q : Radii s) : ℝ :=
  (∑ x, ∑ i : Fin 2, (q x - q (x + step s s i)) ^ 2 *
    ((height (q x) + height (q (x + step s s i))) ^ 2)⁻¹) / 2

private def heightApprox (q : Radii s) : ℝ :=
  (∑ x, ∑ i : Fin 2, (q x - q (x + step s s i)) ^ 2) / 8 +
    (∑ x, ∑ i : Fin 2, (q x - q (x + step s s i)) ^ 2 * (q x + q (x + step s s i))) / 16

private theorem height_remainder :
    (fun q : Radii s => heightEnergy q - heightApprox q) =O[𝓝 0] (fun q => ‖q‖ ^ 4) := by
  have h (x y : Site s s) :
      (fun q : Radii s => (q x - q y) ^ 2 *
        (((height (q x) + height (q y)) ^ 2)⁻¹ - (1 / 4 + (q x + q y) / 8)))
        =O[𝓝 0] (fun q => ‖q‖ ^ 4) := by
    have hcoord (i : Site s s) : (fun q : Radii s => q i) =O[𝓝 0] fun q => ‖q‖ :=
      IsBigO.of_norm_le fun q => norm_le_pi_norm q i
    exact ((((hcoord x).sub (hcoord y)).pow 2).mul (bond_inverse_second x y)).congr_right
      (fun q => by ring)
  have h' := IsBigO.fun_sum (s := (univ : Finset (Site s s))) fun x _ =>
    IsBigO.fun_sum (s := (univ : Finset (Fin 2))) fun i _ => h x (x + step s s i)
  refine (h'.const_mul_left (1 / 2 : ℝ)).congr_left ?_
  intro q
  have he (x y : Site s s) :
      (q x - q y) ^ 2 * (((height (q x) + height (q y)) ^ 2)⁻¹ -
        (1 / 4 + (q x + q y) / 8)) =
      (q x - q y) ^ 2 * ((height (q x) + height (q y)) ^ 2)⁻¹ -
        (q x - q y) ^ 2 * (1 / 4) - ((q x - q y) ^ 2 * (q x + q y)) * (1 / 8) := by ring
  simp only [he, heightEnergy, heightApprox, sum_sub_distrib, ← sum_mul]
  ring

private theorem local_remainders (d : ℕ) :
    ∃ δ C : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ 0 < C ∧ ∀ q : Radii s, ‖q‖ ≤ δ →
      |logArea d q - areaApprox d q| ≤ C * ‖q‖ ^ 3 ∧
      |heightEnergy q - heightApprox q| ≤ C * ‖q‖ ^ 4 := by
  have ha : (fun q : Radii s => logArea d q - areaApprox d q) =O[𝓝 0] (fun q => ‖q‖ ^ 3) := by
    simpa only [areaApprox, card_sites] using (log_area_second (ι := Site s s) d)
  obtain ⟨A, hA, ha⟩ := ha.exists_pos
  obtain ⟨B, hB, hb⟩ := (height_remainder (s := s)).exists_pos
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff_ball.mp (ha.bound.and hb.bound)
  refine ⟨min (r / 2) (1 / 2), A + B, lt_min (by positivity) (by norm_num),
    min_le_right _ _, by positivity, fun q hq => ?_⟩
  have hqr : q ∈ Metric.ball (0 : Radii s) r := by
    rw [Metric.mem_ball, dist_zero_right]
    exact (hq.trans (min_le_left _ _)).trans_lt (by linarith)
  obtain ⟨h₁, h₂⟩ := h q hqr
  simp only [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg q) _)] at h₁ h₂
  exact ⟨h₁.trans (by gcongr; linarith), h₂.trans (by gcongr; linarith)⟩

private theorem radii_norm (t : ℝ) (ht : 0 ≤ t) (z : Free s d) :
    ‖radii t z‖ = t * ‖(driftRadiusSq (gauge z) : Radii s)‖ := by
  change ‖t • (driftRadiusSq (gauge z) : Radii s)‖ = _
  rw [norm_smul, Real.norm_of_nonneg ht]

private theorem radii_bound :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ z : Free s d, ‖(driftRadiusSq (gauge z) : Radii s)‖ ≤ K * ‖z‖ ^ 2 := by
  let L := (Matrix.toLin' (componentwise d (gaugeMatrix s))).toContinuousLinearMap
  let K := 1 + (d : ℝ) * ‖L‖ ^ 2
  refine ⟨K, le_add_of_nonneg_right (by positivity), fun z => ?_⟩
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro x
  rw [Real.norm_of_nonneg (by unfold driftRadiusSq; positivity)]
  calc
    driftRadiusSq (gauge z) x ≤ ∑ _ : Fin d, (‖L‖ * ‖z‖) ^ 2 := by
      apply sum_le_sum
      intro a _
      have h₁ : ‖gauge z (x, a)‖ ≤ ‖L‖ * ‖z‖ :=
        (norm_le_pi_norm (L z) (x, a)).trans (L.le_opNorm z)
      simpa only [Real.norm_eq_abs, sq_abs] using pow_le_pow_left₀ (norm_nonneg _) h₁ 2
    _ ≤ K * ‖z‖ ^ 2 := by
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow, K]
      nlinarith [sq_nonneg ‖z‖]

private theorem keep_small {δ t : ℝ} (hδ : 0 < δ) (ht : 0 ≤ t) (z : Free s d)
    (h : keep δ t z) : ‖radii t z‖ ≤ δ := by
  rw [pi_norm_le_iff_of_nonneg hδ.le]
  intro x
  rw [Real.norm_of_nonneg (by unfold radii driftRadiusSq; positivity)]
  exact (h x).le

private theorem cutoff_inner {K δ t : ℝ} (hK : 1 ≤ K) (hδ : 0 < δ) (ht : 0 ≤ t)
    (hb : ∀ z : Free s d, ‖(driftRadiusSq (gauge z) : Radii s)‖ ≤ K * ‖z‖ ^ 2)
    (z : Free s d) (hz : t * ‖z‖ ^ 2 ≤ (Real.sqrt (δ / (2 * K))) ^ 2) :
    cutoff δ t z = 1 := by
  have hK' : 0 < K := zero_lt_one.trans_le hK
  have hr : ‖radii t z‖ ≤ δ / 2 := by
    rw [radii_norm t ht, Real.sq_sqrt (by positivity)] at *
    calc
      _ ≤ K * (t * ‖z‖ ^ 2) := by rw [mul_left_comm]; gcongr; exact hb z
      _ ≤ _ := by
        convert mul_le_mul_of_nonneg_left hz hK'.le using 1
        field_simp
  rw [cutoff, ite_eq_left]
  intro x
  exact (le_abs_self _).trans_lt ((norm_le_pi_norm (radii t z) x).trans hr |>.trans_lt
    (by linarith))

private theorem area_upper {t δ : ℝ} (hδ : δ ≤ 1 / 2) (ht : 0 ≤ t) (z : Free s d)
    (h : keep δ t z) : logArea d (radii t z) ≤ (s : ℝ) ^ 2 * ‖radii t z‖ := by
  let q := radii t z
  have hq (x : Site s s) : 0 ≤ q x := by dsimp [q, radii, driftRadiusSq]; positivity
  have h₁ (x : Site s s) : q x < 1 / 2 := (h x).trans_le hδ
  have hp (x : Site s s) : 0 < height (q x) := Real.sqrt_pos.2 (by linarith [h₁ x])
  have hv : 0 < (s : ℝ) ^ 2 := by
    have : 0 < (s : ℝ) := by exact_mod_cast NeZero.pos s
    positivity
  have hm : heightMean q ≤ 1 := by
    rw [heightMean, card_sites, inv_mul_eq_div, div_le_iff₀ hv, one_mul, ← card_sites]
    calc
      _ ≤ ∑ _ : Site s s, (1 : ℝ) := sum_le_sum fun x _ => by
        rw [height, Real.sqrt_le_left zero_le_one]
        nlinarith [hq x]
      _ = _ := by simp
  have hlog (x : Site s s) : -Real.log (1 - q x) / 2 ≤ ‖q‖ := by
    have hpos : 0 < 1 - q x := by linarith [h₁ x]
    have h' := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
    rw [Real.log_inv] at h'
    have hh : (1 - q x)⁻¹ - 1 ≤ 2 * q x := by
      rw [sub_le_iff_le_add, inv_eq_one_div, div_le_iff₀ hpos]
      nlinarith [mul_nonneg (hq x) (show 0 ≤ 1 - 2 * q x by linarith [h₁ x])]
    have hnorm := (le_abs_self (q x)).trans (norm_le_pi_norm q x)
    linarith [h'.trans hh]
  have hm0 : 0 < heightMean q := by
    rw [heightMean, card_sites]
    exact mul_pos (inv_pos.mpr hv) (sum_pos (fun x _ => hp x) univ_nonempty)
  rw [logArea, ← sum_neg_distrib]
  have hh := sum_le_sum (s := (univ : Finset (Site s s))) fun x _ => hlog x
  simp only [div_eq_mul_inv, ← sum_mul, sum_const, card_univ, nsmul_eq_mul, card_sites] at hh
  linarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg d) (Real.log_nonpos hm0.le hm)]

private theorem coefficient_expansion {K C δ t : ℝ} (hK : 1 ≤ K) (hC : 0 < C) (hδ : 0 < δ)
    (hrem : ∀ q : Radii s, ‖q‖ ≤ δ →
      |logArea d q - areaApprox d q| ≤ C * ‖q‖ ^ 3 ∧
      |heightEnergy q - heightApprox q| ≤ C * ‖q‖ ^ 4)
    (hb : ∀ z : Free s d, ‖(driftRadiusSq (gauge z) : Radii s)‖ ≤ K * ‖z‖ ^ 2)
    (z : Free s d) (ht : 0 < t) (hk : keep δ t z) :
    |correction t z - (t * driftMicroL₁ (gauge z) + t ^ 2 * driftMicroL₂ (gauge z))|
      ≤ t ^ 3 * ((C * K ^ 3 + C * K ^ 4) * (1 + ‖z‖) ^ 8) := by
  let q := radii t z
  let R := driftRadiusSq (gauge z)
  have he : t * longitudinal t z = heightEnergy q := by
    simp only [longitudinal, heightEnergy, q, radii, ← mul_sub, mul_pow, mul_assoc (t ^ 2),
      ← mul_sum]
    ring
  have ha : areaApprox d q - heightApprox q / t =
      t * driftMicroL₁ (gauge z) + t ^ 2 * driftMicroL₂ (gauge z) := by
    have h₃ (a b : ℝ) : (t * a - t * b) ^ 2 * (t * a + t * b) =
        t ^ 3 * ((a - b) ^ 2 * (a + b)) := by ring
    simp only [areaApprox, heightApprox, driftMicroL₁, driftMicroL₂, q, radii]
    simp only [h₃]
    simp only [← mul_sub, mul_pow, ← mul_sum]
    field_simp [ht.ne']
    ring
  obtain ⟨h₁, h₂⟩ := hrem q (keep_small hδ ht.le z hk)
  have hq : ‖q‖ ≤ t * (K * (1 + ‖z‖) ^ 2) := by
    change ‖radii t z‖ ≤ _
    rw [radii_norm t ht.le]
    gcongr
    exact (hb z).trans (by gcongr; linarith)
  have hn : 1 ≤ 1 + ‖z‖ := by linarith [norm_nonneg z]
  have hp₃ := pow_le_pow_left₀ (norm_nonneg q) hq 3
  have hp₄ := pow_le_pow_left₀ (norm_nonneg q) hq 4
  have hdiv : longitudinal t z = heightEnergy q / t := by
    rw [eq_div_iff ht.ne', mul_comm, he]
  rw [← ha, correction, hdiv, show ∀ a b c e : ℝ,
    a - b / t - (c - e / t) = (a - c) - (b - e) / t by intro a b c e; ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_div, abs_of_pos ht]
  calc
    _ ≤ C * ‖q‖ ^ 3 + C * ‖q‖ ^ 4 / t := by gcongr
    _ ≤ C * (t * (K * (1 + ‖z‖) ^ 2)) ^ 3 + C * (t * (K * (1 + ‖z‖) ^ 2)) ^ 4 / t := by
      gcongr
    _ = t ^ 3 * (C * K ^ 3 * (1 + ‖z‖) ^ 6 + C * K ^ 4 * (1 + ‖z‖) ^ 8) := by
      field_simp [ht.ne']
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg ht.le _)
      rw [add_mul]
      exact add_le_add_left (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hn (by decide : 6 ≤ 8)) (show 0 ≤ C * K ^ 3 by positivity)) _

private theorem coefficient_bounds {K : ℝ} (hK : 0 ≤ K)
    (hb : ∀ z : Free s d, ‖(driftRadiusSq (gauge z) : Radii s)‖ ≤ K * ‖z‖ ^ 2) :
    ∃ A : ℝ, 0 < A ∧ ∀ z : Free s d,
      |driftMicroL₁ (gauge z)| ≤ A * (1 + ‖z‖) ^ 8 ∧
      |driftMicroL₂ (gauge z)| ≤ A * (1 + ‖z‖) ^ 8 := by
  let N (z : Free s d) := 1 + ‖z‖
  let R (z : Free s d) := driftRadiusSq (gauge z)
  have hn (z : Free s d) : 1 ≤ N z := le_add_of_nonneg_right (norm_nonneg z)
  have hle {j : ℕ} (hj : j ≤ 8) :
      (fun z => N z ^ j) =O[⊤] (fun z => N z ^ 8) :=
    IsBigO.of_norm_le fun z => by
      rw [Real.norm_of_nonneg (pow_nonneg ((zero_le_one.trans (hn z))) _)]
      exact pow_le_pow_right₀ (hn z) hj
  have hR (x : Site s s) : (fun z => R z x) =O[⊤] (fun z => N z ^ 2) := by
    refine IsBigO.of_bound K (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (pow_nonneg (zero_le_one.trans (hn z)) _)]
    calc
      _ ≤ K * ‖z‖ ^ 2 := (norm_le_pi_norm (R z) x).trans (hb z)
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_left zero_le_one
  have hsum := IsBigO.fun_sum (s := (univ : Finset (Site s s))) fun x _ => hR x
  have hsq := IsBigO.fun_sum (s := (univ : Finset (Site s s))) fun x _ => (hR x).pow 2
  have hb₁ (x : Site s s) (i : Fin 2) := ((hR x).sub (hR (x + step s s i))).pow 2
  have hb₂ (x : Site s s) (i : Fin 2) := (hb₁ x i).mul ((hR x).add (hR (x + step s s i)))
  have hB₁ := IsBigO.fun_sum (s := (univ : Finset (Site s s))) fun x _ =>
    IsBigO.fun_sum (s := (univ : Finset (Fin 2))) fun i _ => hb₁ x i
  have hB₂ := IsBigO.fun_sum (s := (univ : Finset (Site s s))) fun x _ =>
    IsBigO.fun_sum (s := (univ : Finset (Fin 2))) fun i _ => hb₂ x i
  have h₁ : (fun z : Free s d => driftMicroL₁ (gauge z)) =O[⊤] (fun z => N z ^ 8) := by
    refine (((hsum.trans (hle (by decide : 2 ≤ 8))).const_mul_left
      ((1 - (d : ℝ) / (s : ℝ) ^ 2) / 2)).sub
      (((hB₁.congr_right (g₂ := fun z => N z ^ 4) (fun z => by ring)).trans
        (hle (by decide : 4 ≤ 8))).const_mul_left (1 / 8 : ℝ))).congr_left ?_
    intro z
    dsimp [R, driftMicroL₁]
    ring
  have h₂ : (fun z : Free s d => driftMicroL₂ (gauge z)) =O[⊤] (fun z => N z ^ 8) := by
    let v := (s : ℝ) ^ 2
    have h₄ : (fun z => ∑ x, R z x ^ 2) =O[⊤] (fun z => N z ^ 8) :=
      (hsq.congr_right (g₂ := fun z => N z ^ 4) (fun z => by ring)).trans
        (hle (by decide : 4 ≤ 8))
    have h₆ : (fun z => ∑ x, ∑ i : Fin 2, (R z x - R z (x + step s s i)) ^ 2 *
      (R z x + R z (x + step s s i))) =O[⊤] (fun z => N z ^ 8) :=
      (hB₂.congr_right (g₂ := fun z => N z ^ 6) (fun z => by ring)).trans
        (hle (by decide : 6 ≤ 8))
    have hsum₂ : (fun z => (∑ x, R z x) ^ 2) =O[⊤] (fun z => N z ^ 8) :=
      ((hsum.pow 2).congr_right (g₂ := fun z => N z ^ 4) (fun z => by ring)).trans
        (hle (by decide : 4 ≤ 8))
    refine (((h₄.const_mul_left (1 / 4 - d / (8 * v))).sub
      (hsum₂.const_mul_left (d / (8 * v ^ 2)))).sub
      (h₆.const_mul_left (1 / 16 : ℝ))).congr_left ?_
    intro z
    dsimp [R, v, driftMicroL₂]
    ring
  obtain ⟨A, hA, h₁⟩ := h₁.exists_pos
  obtain ⟨B, hB, h₂⟩ := h₂.exists_pos
  refine ⟨A + B, by positivity, fun z => ?_⟩
  have h₁ := Filter.eventually_top.mp h₁.bound z
  have h₂ := Filter.eventually_top.mp h₂.bound z
  simp only [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (zero_le_one.trans (hn z)) _)] at h₁ h₂
  exact ⟨h₁.trans (by gcongr; linarith), h₂.trans (by gcongr; linarith)⟩

@[expose] def fluctuation (δ t : ℝ) : ℝ :=
  ∫ z : Free s d, cutoff δ t z * Real.exp (-quadratic z + correction t z)

private theorem local_laplace
    {δ c r t₀ C : ℝ} (hc : 0 < c) (hr : 0 < r) (ht₀ : 0 < t₀) (hC : 0 ≤ C)
    (hH : ∀ z : Free s d, c * ‖z‖ ^ 2 ≤ quadratic z / 2)
    (hX : ∀ z : Free s d, |driftMicroL₁ (gauge z)| ≤ C * (1 + ‖z‖) ^ 8 ∧
      |driftMicroL₂ (gauge z)| ≤ C * (1 + ‖z‖) ^ 8)
    (hcut : ∀ t (z : Free s d), 0 < t → t * ‖z‖ ^ 2 ≤ r ^ 2 → cutoff δ t z = 1)
    (hexp : ∀ (t : ℝ) (z : Free s d), 0 < t → t < t₀ → keep δ t z →
      |correction t z - (t * driftMicroL₁ (gauge z) + t ^ 2 * driftMicroL₂ (gauge z))|
        ≤ t ^ 3 * (C * (1 + ‖z‖) ^ 8) ∧
      -quadratic z / 2 + correction t z ≤ -(c * ‖z‖ ^ 2)) :
    (fun t => fluctuation (s := s) (d := d) δ t - chartMass s d 1 *
      (1 + t * driftMicroA d s + t ^ 2 *
        (∫ z, (driftMicroL₂ z + (driftMicroL₁ z) ^ 2 / 2) ∂driftMicroscopicGaussian d s)))
      =O[𝓝[>] 0] fun t => t ^ 3 := by
  let μ := chartGaussian s d (1 / 2)
  let H (z : Free s d) := quadratic z / 2
  let X₁ (z : Free s d) := driftMicroL₁ (gauge z)
  let X₂ (z : Free s d) := driftMicroL₂ (gauge z)
  let Φ (t : ℝ) (z : Free s d) := -quadratic z / 2 + correction t z
  let ρ (t : ℝ) (z : Free s d) := (correction t z - (t * X₁ z + t ^ 2 * X₂ z)) / t ^ 3
  have hGaussian : Integrable (fun z : Free s d => (1 + ‖z‖) ^ (3 * 8 + 6) *
      Real.exp (-(c * ‖z‖ ^ 2))) μ := by
    have hp : Integrable (fun z : Free s d => (1 + ‖z‖) ^ (3 * 8 + 6)) μ := by
      dsimp only [μ, chartGaussian]
      exact Bg.GaussianInverse.integrable_norm_polynomial _ _
    exact hp.mul_bdd (by fun_prop) (ae_of_all _ fun z => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr (by linarith [mul_nonneg hc.le (sq_nonneg ‖z‖)]))
  have hX₁ : Continuous X₁ := by
    unfold X₁ driftMicroL₁ driftRadiusSq
    have hg := continuous_gauge (s := s) (d := d)
    fun_prop
  have hX₂ : Continuous X₂ := by
    unfold X₂ driftMicroL₂ driftRadiusSq
    have hg := continuous_gauge (s := s) (d := d)
    fun_prop
  have hΦ (t : ℝ) : Measurable (Φ t) :=
    ((continuous_quadratic.neg.div_const 2).measurable).add (measurable_correction t)
  obtain ⟨_, _, _, _, _, _, _, h⟩ := Bg.LaplaceTwo.proof μ norm H X₁ X₂
    (cutoff δ) Φ ρ c r t₀ C 8 hc hr ht₀ hC norm_nonneg hGaussian hH
    (continuous_quadratic.div_const 2).measurable.aestronglyMeasurable
    hX₁.measurable.aestronglyMeasurable hX₂.measurable.aestronglyMeasurable hX
    (fun t _ _ => ((measurable_cutoff δ t).mul (hΦ t).exp).aestronglyMeasurable)
    (by
      intro t z ht _
      refine ⟨?_, ?_, hcut t z ht⟩ <;> unfold cutoff <;> split <;> norm_num)
    (by
      intro t z ht ht' hn
      have hk : keep δ t z := by
        by_contra hk
        exact hn (ite_eq_right hk)
      obtain ⟨he, hΦ⟩ := hexp t z ht ht' hk
      refine ⟨?_, ?_, hΦ⟩
      · dsimp [Φ, H, ρ]; field_simp [ht.ne']; ring
      · dsimp only [ρ]
        rw [abs_div, abs_of_pos (pow_pos ht _), div_le_iff₀ (pow_pos ht _)]
        simpa only [mul_comm (t ^ 3)] using he)
  refine ((h.const_mul_left (chartMass s d (1 / 2))).congr_left fun t => ?_)
  dsimp only
  rw [mul_sub, mul_add, mul_add]
  have hfun : chartMass s d (1 / 2) * (∫ z, cutoff δ t z * Real.exp (Φ t z) ∂μ) =
      fluctuation (s := s) (d := d) δ t := by
    rw [← integral_chartGaussian (by norm_num : (0 : ℝ) < 1 / 2)]
    apply integral_congr_ae
    apply ae_of_all
    intro z
    change cutoff δ t z * Real.exp (Φ t z) * Real.exp (-(1 / 2) * quadratic z) =
      cutoff δ t z * Real.exp (-quadratic z + correction t z)
    dsimp only [Φ]
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [hfun, mul_left_comm (chartMass s d (1 / 2)) t,
    mul_left_comm (chartMass s d (1 / 2)) (t ^ 2)]
  simp only [H, μ]
  have hzero := integral_chart_half (s := s) (d := d) (fun _ => (1 : ℝ))
  have hone := integral_chart_half X₁
  have htwo := integral_chart_half (fun z => X₂ z + X₁ z ^ 2 / 2)
  have : IsProbabilityMeasure (chartGaussian s d 1) := chartGaussian_probability _
  simp only [one_mul, integral_const, probReal_univ, smul_eq_mul, mul_one] at hzero
  rw [hzero, hone, htwo]
  rw [integral_gauge_gaussian driftMicroL₁ (by unfold driftMicroL₁ driftRadiusSq; fun_prop),
    integral_gauge_gaussian (fun z => driftMicroL₂ z + (driftMicroL₁ z) ^ 2 / 2)
      (by unfold driftMicroL₁ driftMicroL₂ driftRadiusSq; fun_prop)]
  rw [driftMicroA]
  ring

theorem fluctuation_expansion :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧
      (fun t => fluctuation (s := s) (d := d) δ t - chartMass s d 1 *
        (1 + t * driftMicroA d s + t ^ 2 *
          (∫ z, (driftMicroL₂ z + (driftMicroL₁ z) ^ 2 / 2) ∂driftMicroscopicGaussian d s)))
        =O[𝓝[>] 0] fun t => t ^ 3 := by
  obtain ⟨δ, C, hδ, hδ', hC, hrem⟩ := local_remainders (s := s) d
  obtain ⟨K, hK, hb⟩ := radii_bound (s := s) (d := d)
  obtain ⟨A, hA, hX⟩ := coefficient_bounds (zero_le_one.trans hK) hb
  obtain ⟨c, hc, hH⟩ := quadratic_coercive (s := s) (d := d)
  have hK' : 0 < K := zero_lt_one.trans_le hK
  let B := A + (C * K ^ 3 + C * K ^ 4)
  let t₀ := (c / 4) / ((s : ℝ) ^ 2 * K + 1)
  refine ⟨δ, hδ, hδ', local_laplace (c := c / 4) (r := Real.sqrt (δ / (2 * K)))
    (t₀ := t₀) (C := B) (by positivity) (Real.sqrt_pos.2 (by positivity))
    (by dsimp [t₀]; positivity) (by dsimp [B]; positivity) ?_ ?_ ?_ ?_⟩
  · intro z
    have h := hH z
    nlinarith [mul_nonneg hc.le (sq_nonneg ‖z‖)]
  · intro z
    obtain ⟨h₁, h₂⟩ := hX z
    have hAB : A ≤ B := le_add_of_nonneg_right (by positivity)
    exact ⟨h₁.trans (by gcongr), h₂.trans (by gcongr)⟩
  · intro t z ht hz
    exact cutoff_inner hK hδ ht.le hb z hz
  · intro t z ht ht' hk
    refine ⟨(coefficient_expansion hK hC hδ hrem hb z ht hk).trans ?_, ?_⟩
    · exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA.le) (by positivity))
        (pow_nonneg ht.le _)
    · have hlong : 0 ≤ longitudinal t z := by unfold longitudinal; positivity
      have hu := area_upper hδ' ht.le z hk
      have hnorm := hb z
      rw [radii_norm t ht.le] at hu
      have ht'' : t * ((s : ℝ) ^ 2 * K) ≤ c / 4 := by
        have h := (lt_div_iff₀ (by positivity : 0 < (s : ℝ) ^ 2 * K + 1)).mp ht'
        nlinarith
      have hg : logArea d (radii t z) ≤ c / 4 * ‖z‖ ^ 2 := by
        refine hu.trans ?_
        calc
          _ ≤ (s : ℝ) ^ 2 * (t * (K * ‖z‖ ^ 2)) := by gcongr
          _ = t * ((s : ℝ) ^ 2 * K) * ‖z‖ ^ 2 := by ring
          _ ≤ _ := by gcongr
      unfold correction
      linarith [hH z]

end

end SigmaModel.DriftMicroDensity
