module

public import Phi44.Statements.S7.ConsecutiveLevels
public import Phi44.Statements.S7.GaussianReference
public import Phi44.Statements.Foundations.Fnd.Fourier
public import Phi44.Statements.Foundations.Fnd.Inequalities
import Phi44.Proofs.S7.Levels.Fourier
import Phi44.Proofs.S7.Levels.Geometry
import Phi44.Proofs.S7.Levels.ProfileComparison
import Phi44.Proofs.S7.Levels.ProfileDecay
import Phi44.Proofs.S7.Levels.ShortRange

/-!
# Proposition 7.2, consecutive levels

The finite-volume bounds are those in paper lines 733–742. Real-axis Fourier
estimates give the entrywise comparisons. We recover exponential decay by
interpolation with Proposition 7.1, and use the resolvent calculation of
line 763 and the weighted profile calculation of line 787.
-/

open scoped Matrix

namespace Phi44.Proofs

private theorem levels_entry_interpolation {v B s a d : ℝ} (hv : 0 ≤ v) (hB : 0 ≤ B)
    (hs : 0 < s) (hflat : v ≤ B / s ^ 2)
    (hdecay : v ≤ B * Real.exp (-(2 * a) * d)) :
    v ≤ (B / s) * Real.exp (-a * d) := by
  apply (sq_le_sq₀ hv (by positivity)).mp
  calc
    v ^ 2 ≤ (B / s ^ 2) * (B * Real.exp (-(2 * a) * d)) :=
      by rw [pow_two]; exact mul_le_mul hflat hdecay hv (by positivity)
    _ = _ := by
      rw [mul_pow, div_pow, pow_two (Real.exp _), ← Real.exp_add,
        show -a * d + -a * d = -(2 * a) * d by ring]
      ring

private theorem levels_exp_to_graph {N : ℕ} (a l : ℝ) (ha : 0 ≤ a) (hl : 0 < l)
    (x y : TorusSite N) :
    Real.exp (-a * torusDist x y / l) ≤ Real.exp (-(a / (2 * l)) * torusDist1 x y) := by
  apply Real.exp_le_exp.mpr
  rw [show -(a / (2 * l)) * torusDist1 x y = (-(a / 2) * torusDist1 x y) / l by ring]
  apply div_le_div_of_nonneg_right _ hl.le
  linarith only [mul_le_mul_of_nonneg_left (levels_dist1_le_two_dist x y) ha]

private theorem levels_graph_to_exp {N : ℕ} (a c l : ℝ) (hc : 0 ≤ c) (hl : 0 < l)
    (hca : c / l ≤ a) (x y : TorusSite N) :
    Real.exp (-a * torusDist1 x y) ≤ Real.exp (-c * torusDist x y / l) := by
  apply Real.exp_le_exp.mpr
  rw [show -c * torusDist x y / l = -(c / l * torusDist x y) by ring, neg_mul,
    neg_le_neg_iff]
  exact mul_le_mul hca (levels_dist_le_dist1 x y) (Real.sqrt_nonneg _) ((div_nonneg hc hl.le).trans hca)

private theorem levels_inv_power_le {s c : ℝ} (hs : 1 ≤ s) (hc : c ≤ 1) :
    s⁻¹ ≤ s ^ (-c) := by
  rw [← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le hs (by linarith)

private theorem levels_inv_sq_le_inv {s : ℝ} (hs : 1 ≤ s) : (s ^ 2)⁻¹ ≤ s⁻¹ := by
  apply inv_anti₀ (zero_lt_one.trans_le hs)
  exact le_self_pow₀ hs (by norm_num)

/-- Proposition 7.2 at finite volume, with the stated hypotheses. -/
public theorem consecutiveLevels_of (h1 : Phi44.GaussianReference.Stmt) (h2 : Phi44.TorusFourier.Stmt)
    (_h3 : Phi44.TorusPoissonSummation.Stmt) (_h4 : Phi44.ContourShift.periodic.Stmt)
    (_h5 : Phi44.ContourShift.euclidean.Stmt) (_h6 : Phi44.RiemannSum.Stmt)
    (_h7 : Phi44.LatticeGreen.asymptotics.Stmt) : Phi44.ConsecutiveLevels.Stmt := by
  have hReference := h1
  obtain ⟨c₀, hc₀, C, hC, hG⟩ := hReference
  obtain ⟨D, hD, hcov⟩ := levels_cov_entries h2
  let c := min (c₀ / 4) (1 / 2)
  let r := c₀ / 48
  have hc : 0 < c := lt_min (by positivity) (by norm_num)
  have hc₁ : c ≤ c₀ / 4 := min_le_left ..
  have hc₂ : c ≤ 1 / 2 := min_le_right ..
  have hr : 0 < r := by dsimp [r]; positivity
  refine ⟨c, hc, r, hr, ?_⟩
  intro ϱ' hϱ b _ hb₃ hb
  obtain ⟨Kp, hKp, hp⟩ := levels_profile_entries h1 h2 b hb₃ hb
  have hb₁ : (1 : ℝ) ≤ b := by exact_mod_cast NeZero.pos b
  have hb₀ : (0 : ℝ) < b := zero_lt_one.trans_le hb₁
  let a := c₀ / (4 * b)
  have ha : 0 < a := by dsimp [a]; positivity
  obtain ⟨KΓ, hKΓ, KJ, hKJ, hres⟩ := levels_resolvent_and_mean (b := b) a C ha hC.le
  let B := D * (b : ℝ) ^ 2 + 2 * C
  have hB : 0 < B := by dsimp [B]; positivity
  let Ks := (1 + KΓ + KJ) * B
  have hKs : 0 ≤ Ks := by dsimp [Ks]; positivity
  let P := C ^ 4 * (2 * (1 + (c₀ / 2 / 2)⁻¹)) ^ 4
  have hP : 0 ≤ P := by dsimp [P]; positivity
  let W := (2 * (1 - Real.exp (-r))⁻¹) ^ 4
  have hW : 0 ≤ W := by dsimp [W]; positivity
  let Q := 1 + 2 * P
  have hQ : 1 ≤ Q := le_add_of_nonneg_right (by positivity)
  have hQsq : 2 * P ≤ Q ^ 2 := (le_add_of_nonneg_left (by norm_num)).trans (le_self_pow₀ hQ (by norm_num))
  let Kn := Real.sqrt Kp * Q * W ^ 3
  have hKn : 0 ≤ Kn := by dsimp [Kn]; positivity
  let Cb := 1 + B + Ks + Kn
  have hCb : 0 < Cb := by dsimp [Cb]; positivity
  have hCbB : B ≤ Cb := by dsimp only [Cb]; linarith only [hKs, hKn]
  have hCbS : Ks ≤ Cb := by dsimp only [Cb]; linarith only [hB, hKn]
  have hCbN : Kn ≤ Cb := by dsimp only [Cb]; linarith only [hB, hKs]
  have hc₃ : c ≤ 1 := hc₂.trans (by norm_num)
  have hsa : c / b ≤ a := by
    dsimp [a]
    rw [← div_div]
    exact div_le_div_of_nonneg_right hc₁ hb₀.le
  have hscale (m : ℕ) (hm : 1 ≤ m) : (b : ℝ) ^ m = (b : ℝ) ^ (m - 1) * b := by
    conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ]
  refine ⟨Cb, hCb, ?_, ?_⟩
  · intro N' _ hN' m hm ν hν t ht
    let N := b * N'
    let s := (b : ℝ) ^ m
    let l := (b : ℝ) ^ (m - 1)
    have hN : Even N := hN'.mul_left _
    have hs₁ : 1 ≤ s := one_le_pow₀ hb₁
    have hs : 0 < s := zero_lt_one.trans_le hs₁
    have hl : 0 < l := pow_pos hb₀ _
    have hsrel : s = l * b := hscale m hm
    obtain ⟨hpos, _, _, _, _, hdecay, _⟩ := (hG b hb₃ hb).1 N hN m ν hν t ht
    obtain ⟨hpos', _, _, _, _, hdecay', _⟩ := (hG b hb₃ hb).1 N hN (m - 1) ν hν t ht
    have hfast (x y : TorusSite N) :
        Real.exp (-c₀ * torusDist x y) ≤ Real.exp (-(2 * a) * torusDist1 x y) := by
      have hbase : -c₀ * torusDist x y ≤ -c₀ * torusDist x y / b := by
        apply (le_div_iff₀ hb₀).mpr
        have hdist : -c₀ * torusDist x y ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc₀.le) (Real.sqrt_nonneg _)
        simpa only [mul_one] using mul_le_mul_of_nonpos_left hb₁ hdist
      refine (Real.exp_le_exp.mpr hbase).trans ?_
      rw [show 2 * a = c₀ / (2 * (b : ℝ)) by dsimp [a]; ring]
      exact levels_exp_to_graph c₀ b hc₀.le hb₀ x y
    have hΓ (j : ℕ) (x y : TorusSite N) :
        |refGamma b j N' ν t x y| ≤ C * Real.exp (-(2 * a) * torusDist1 x y) := by
      refine ((hG b hb₃ hb).2 N' hN' j ν hν t ht x y).trans ?_
      rw [show 2 * a = c₀ / (2 * (b : ℝ)) by dsimp [a]; ring]
      exact mul_le_mul_of_nonneg_left (levels_exp_to_graph c₀ b hc₀.le hb₀ x y) hC.le
    have hPrecision (x y : TorusSite N) :
        |(refCov b m N ν t)⁻¹ x y - (refCov b (m - 1) N ν t)⁻¹ x y| ≤
          B / s * Real.exp (-a * torusDist1 x y) := by
      apply levels_entry_interpolation (abs_nonneg _) hB.le hs
      · calc
          _ ≤ D / l ^ 2 := (hcov b hb₃ hb m hm N hN ν hν t ht x y).2
          _ = (D * (b : ℝ) ^ 2) / s ^ 2 := by rw [hsrel]; field_simp [hl.ne', hb₀.ne']
          _ ≤ _ := div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)
      · have hh j (hd : |(refCov b j N ν t)⁻¹ x y| ≤ C * Real.exp (-c₀ * torusDist x y)) :
            |(refCov b j N ν t)⁻¹ x y| ≤ C * Real.exp (-(2 * a) * torusDist1 x y) :=
          hd.trans (mul_le_mul_of_nonneg_left (hfast x y) hC.le)
        have h1x := hh m ((le_add_of_nonneg_right (abs_nonneg _) |>.trans
          (le_add_of_nonneg_right (abs_nonneg _))).trans (hdecay x y))
        have h2x := hh (m - 1) ((le_add_of_nonneg_right (abs_nonneg _) |>.trans
          (le_add_of_nonneg_right (abs_nonneg _))).trans (hdecay' x y))
        refine (abs_sub _ _).trans ((add_le_add h1x h2x).trans ?_)
        rw [← add_mul]
        exact mul_le_mul_of_nonneg_right (by dsimp only [B]; linarith only [mul_nonneg hD.le (sq_nonneg (b : ℝ))])
          (Real.exp_nonneg _)
    obtain ⟨hΓdiff, hJdiff⟩ := hres (B / s) (by positivity) N' m ν t hpos hpos' hPrecision (hΓ m) (hΓ (m - 1))
    intro x y y'
    let E₁ := Real.exp (-a * torusDist1 x y)
    let E₂ := Real.exp (-a * torusDist1 x (scaleSite b y'))
    have hE₁ : 0 ≤ E₁ := Real.exp_nonneg _
    have hE₂ : 0 ≤ E₂ := Real.exp_nonneg _
    have hK₁ : (1 + KΓ) * B / s ≤ Ks / s :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hKJ) hB.le) hs.le
    have hK₂ : KJ * B / s ≤ Ks / s :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hB.le) hs.le
    have hbound : Ks / s ≤ Cb * s ^ (-c) := by
      rw [div_eq_mul_inv]
      exact mul_le_mul hCbS (levels_inv_power_le hs₁ hc₃) (by positivity) hCb.le
    calc
      _ ≤ B / s * E₁ + KΓ * (B / s) * E₁ + KJ * (B / s) * E₂ :=
        add_le_add (add_le_add (hPrecision x y) (hΓdiff x y)) (hJdiff x y')
      _ = ((1 + KΓ) * B / s) * E₁ + (KJ * B / s) * E₂ := by ring
      _ ≤ (Ks / s) * (E₁ + E₂) := by
        rw [mul_add (Ks / s)]
        exact add_le_add (mul_le_mul_of_nonneg_right hK₁ hE₁) (mul_le_mul_of_nonneg_right hK₂ hE₂)
      _ ≤ _ := mul_le_mul hbound
        (add_le_add (levels_graph_to_exp a c b hc.le hb₀ hsa x y)
          (levels_graph_to_exp a c b hc.le hb₀ hsa x (scaleSite b y')))
        (add_nonneg hE₁ hE₂) (by positivity)
  · intro N _ hN m hm ν hν t ht
    let s := (b : ℝ) ^ m
    let l := (b : ℝ) ^ (m - 1)
    have hs₁ : 1 ≤ s := one_le_pow₀ hb₁
    have hs : 0 < s := zero_lt_one.trans_le hs₁
    have hl : 0 < l := pow_pos hb₀ _
    have hsrel : s = l * b := hscale m hm
    constructor
    · intro x y
      calc
        _ ≤ D / l ^ 2 := (hcov b hb₃ hb m hm N hN ν hν t ht x y).1
        _ = D * (b : ℝ) ^ 2 * (s ^ 2)⁻¹ := by rw [hsrel]; field_simp [hl.ne', hb₀.ne']
        _ ≤ _ := mul_le_mul ((le_add_of_nonneg_right (by positivity)).trans hCbB)
          ((levels_inv_sq_le_inv hs₁).trans (levels_inv_power_le hs₁ hc₃)) (by positivity) hCb.le
    have hPdecay (j : ℕ) (y₀ y₁ y₂ y₃ : TorusSite N) :
        |quarticProfile b j N ν t ![y₀, y₁, y₂, y₃]| ≤
          P * Real.exp (-(r * 4) * (torusDist1 y₀ y₁ + torusDist1 y₀ y₂ + torusDist1 y₀ y₃)) := by
      obtain ⟨_, _, _, _, _, _, hJ, _⟩ := (hG b hb₃ hb).1 N hN j ν hν t ht
      rw [show r * 4 = c₀ / 2 / 6 by dsimp [r]; ring]
      apply levels_quarticProfile_decay j ν t (c₀ / 2) C (by positivity)
      intro x y
      have hh := hJ 0 j.zero_le x y
      simp only [Nat.sub_zero] at hh
      refine ((le_add_of_nonneg_right (abs_nonneg _) |>.trans (le_add_of_nonneg_right (by positivity))).trans hh).trans ?_
      rw [div_eq_mul_inv]
      have he := levels_exp_to_graph c₀ ((b : ℝ) ^ j) hc₀.le (pow_pos hb₀ _) x (scaleSite (b ^ j) y)
      rw [show -(c₀ / (2 * (b : ℝ) ^ j)) * torusDist1 x (scaleSite (b ^ j) y) =
        -(c₀ / 2) * torusDist1 x (scaleSite (b ^ j) y) / (b : ℝ) ^ j by ring] at he
      exact mul_le_mul_of_nonneg_left (by simpa only [div_eq_mul_inv] using he) (by positivity)
    let δ := Real.sqrt (Kp / s)
    have hδ : 0 ≤ δ := Real.sqrt_nonneg _
    have hflat ys : |quarticProfile b m N ν t ys - quarticProfile b (m - 1) N ν t ys| ≤ δ ^ 2 := by
      rw [Real.sq_sqrt (by positivity : 0 ≤ Kp / s)]
      exact hp m hm N hN ν hν t ht ys
    have hdiff y₀ y₁ y₂ y₃ :
        |quarticProfile b m N ν t ![y₀, y₁, y₂, y₃] -
          quarticProfile b (m - 1) N ν t ![y₀, y₁, y₂, y₃]| ≤
          Q ^ 2 * Real.exp (-(r * 4) * (torusDist1 y₀ y₁ + torusDist1 y₀ y₂ + torusDist1 y₀ y₃)) := by
      refine (abs_sub _ _).trans ((add_le_add (hPdecay m y₀ y₁ y₂ y₃) (hPdecay (m - 1) y₀ y₁ y₂ y₃)).trans ?_)
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (by linarith only [hQsq]) (Real.exp_nonneg _)
    have hδscale : δ ≤ Real.sqrt Kp * s ^ (-c) := by
      rw [show δ = Real.sqrt Kp / Real.sqrt s from Real.sqrt_div hKp.le _, div_eq_mul_inv,
        Real.sqrt_eq_rpow s, ← Real.rpow_neg hs.le]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hs₁ (by linarith only [hc₂])) (by positivity)
    calc
      _ ≤ δ * Q * W ^ 3 :=
        levels_norm4_interpolate r ϱ' Q δ hr hϱ.1.le hϱ.2 (zero_le_one.trans hQ) hδ _ hflat hdiff
      _ ≤ (Real.sqrt Kp * s ^ (-c)) * Q * W ^ 3 := by gcongr
      _ = Kn * s ^ (-c) := by dsimp [Kn]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hCbN (by positivity)

end Phi44.Proofs
