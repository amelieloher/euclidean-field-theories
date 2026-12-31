module

public import Phi44Eps.Proofs.S9.Covariance.Quadratic
import Phi44Eps.Proofs.S9.Covariance.Cut
import Phi44Eps.Proofs.S9.Covariance.FirstTerm
import Phi44Eps.Proofs.S9.Covariance.Series
import Phi44Eps.Proofs.S9.Derivatives.Local

/-!
# The two bounds of Proposition 9.6 at one weak law

Paper `paper/phi44eps.tex`, lines 2905–2950. With `s = g_R^{-1/32}` and `a = |h|_{R,x}` the Taylor series serves for `s ≥ s₀` and `a ≤ s⁴`, after the source is restricted to the ball of radius `s R` around `x`. In the other
cases `1 ≤ L g_R (1+a)⁸`, and `0 ≤ G_R(h) ≤ G_R` suffices. The parts with `|x-y| > s R` are small, since `s^{-64} = g_R²`.
-/

public section

open Finset MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.SourceCov

open Derivatives

variable {c : ℝ}

/-- (e.src.cov) and (e.src.cov2) with the weight of degree `k`. -/
theorem exists_bounds (hc : 0 < c) (C : ℝ) (Cnk : ℕ → ℕ → ℝ) (k : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ {ε : ℝ} {g : ℝ≥0∞} {lam R : ℝ}, WeakData c C Cnk ε g lam R → ∀ h, IsSource h → ∀ x : Site,
    ((Summable fun y => wt R x y ^ k * |pairMoment (cutLaw ε g lam R 0) x y - fieldCov (cutLaw ε g lam R h) x y|) ∧
      ∑' y, wt R x y ^ k * |pairMoment (cutLaw ε g lam R 0) x y - fieldCov (cutLaw ε g lam R h) x y| ≤
        B * runningCoupling ε g lam R * R ^ alphaExp ε * (1 + sourceAmplitude ε R (siteToSpace x) h) ^ 8) ∧
    (Summable fun y => wt R x y ^ k * |pairMoment (cutLaw ε g lam R 0) x y - fieldCov (cutLaw ε g lam R h) x y - covarianceFirstTerm ε g lam R h x y|) ∧
      ∑' y, wt R x y ^ k * |pairMoment (cutLaw ε g lam R 0) x y - fieldCov (cutLaw ε g lam R h) x y - covarianceFirstTerm ε g lam R h x y| ≤
        B * runningCoupling ε g lam R ^ 2 * R ^ alphaExp ε * (1 + sourceAmplitude ε R (siteToSpace x) h) ^ 16 := by
  obtain ⟨P₀, hP₀, hrow₀⟩ := exists_row_sum hc C k
  obtain ⟨P₁, hP₁, hrow₁⟩ := exists_row_sum hc C (k + 64)
  obtain ⟨K, hK, hcut⟩ := exists_cov_cut hc C k
  obtain ⟨s₀, B₃, hs₀, hB₃, hseries⟩ := exists_near_series hc C Cnk k
  obtain ⟨qA, hqA⟩ : ∃ q, q = |Cnk 2 (k + 2)| := ⟨_, rfl⟩
  obtain ⟨qB, hqB⟩ : ∃ q, q = |Cnk 2 (k + 66)| := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = s₀ ^ 32 := ⟨_, rfl⟩
  have hqA0 : 0 ≤ qA := hqA ▸ abs_nonneg _
  have hqB0 : 0 ≤ qB := hqB ▸ abs_nonneg _
  have hL1 : 1 ≤ L := hL ▸ one_le_pow₀ (by linarith)
  obtain ⟨B₄, hB₄⟩ : ∃ B, B = P₁ + 2 * qB + K + B₃ := ⟨_, rfl⟩
  have hB₄0 : 0 ≤ B₄ := hB₄ ▸ by positivity
  refine ⟨P₀ * L ^ 2 + qA * L + 256 * B₄, by positivity, fun {ε g lam R} H h hh x => ?_⟩
  have hR := H.pos
  have hν := probeSize_pos (ε := ε) hR
  obtain ⟨a, haeq⟩ : ∃ a, a = sourceAmplitude ε R (siteToSpace x) h := ⟨_, rfl⟩
  have ha : 0 ≤ a := haeq ▸ amplitudeFrom_nonneg hR fun _ => norm_nonneg _
  have hha (z : Site) : |h z| ≤ a * probeSize ε R * wt R x z := by
    rw [haeq, wt_eq]
    exact abs_le_amplitudeFrom hR (fun _ => norm_nonneg _) (hh.bddAbove ε hR (siteToSpace x)) z
  rw [← haeq]
  have hG := H.coupling_pos
  have hG1 := H.coupling_le
  have hP : 0 < R ^ alphaExp ε := Real.rpow_pos_of_pos hR _
  obtain ⟨hr₀, hr₀'⟩ := hrow₀ H.toDecaying x
  obtain ⟨hr₁, hr₁'⟩ := hrow₁ H.toDecaying x
  obtain ⟨-, hQ₀, hQ₀'⟩ := quad_facts H x ha hha k
  obtain ⟨-, hQ₁, hQ₁'⟩ := quad_facts H x ha hha (k + 64)
  rw [← hqA] at hQ₀'
  rw [show k + 64 + 2 = k + 66 by omega, ← hqB] at hQ₁'
  have hdom := (H.toDecaying.facts hh).2.2.1
  have hnear := fun (s : ℝ) (hs1 : 1 ≤ s) (has : a ≤ s ^ 4) (F : Finset Site) (hF : ∀ y ∈ F, ‖siteToSpace y - siteToSpace x‖ ≤ s * R) => hcut H.toDecaying h hh x s a hs1 ha has hha F hF
  have hqcut := fun (s u : ℝ) (hu : 0 < u) (hsu : s * u = 1) (F : Finset Site) => quad_cut H x ha hha k (s := s) (u := u) hu hsu F
  have hser := fun (s : ℝ) (hs : s₀ ≤ s) (hsg : s ^ 32 * runningCoupling ε g lam R = 1) (has : a ≤ s ^ 4) (F : Finset Site) (hF : ∀ y ∈ F, ‖siteToSpace y - siteToSpace x‖ ≤ s * R) => hseries H s hs hsg a ha has x (nearPart x (s * R) h) (nearPart_finite hR x (by linarith) h) (fun z => (abs_nearPart_le _ _ _ _).trans (hha z))
    (fun z hz => nearPart_eq_zero h hz) F hF
  rw [← hqB] at hqcut
  have hpm := H.toDecaying.pairMoment_nonneg x
  have hw := wt_pos hR x
  generalize runningCoupling ε g lam R = G at *
  generalize R ^ alphaExp ε = Q at *
  set v : Site → ℝ := pairMoment (cutLaw ε g lam R 0) x with hv
  set w : Site → ℝ := fieldCov (cutLaw ε g lam R h) x with hwdef
  set q : Site → ℝ := covarianceFirstTerm ε g lam R h x with hqdef
  have hD (y : Site) : |v y - w y| ≤ v y := by
    obtain ⟨h1, h2⟩ := hdom x y
    rw [abs_of_nonneg (sub_nonneg.2 h2)]
    linarith
  have hDq (y : Site) : |v y - w y - q y| ≤ v y + |q y| := (abs_sub _ _).trans (add_le_add_left (hD y) _)
  have hS1 : Summable fun y => wt R x y ^ k * |v y - w y| :=
    .of_nonneg_of_le (fun y => mul_nonneg (pow_nonneg (hw y).le _) (abs_nonneg _)) (fun y => mul_le_mul_of_nonneg_left (hD y) (pow_nonneg (hw y).le _)) hr₀
  have hle (y : Site) : wt R x y ^ k * |v y - w y - q y| ≤ wt R x y ^ k * v y + wt R x y ^ k * |q y| :=
    (mul_le_mul_of_nonneg_left (hDq y) (pow_nonneg (hw y).le _)).trans_eq (mul_add _ _ _)
  have hS2 : Summable fun y => wt R x y ^ k * |v y - w y - q y| :=
    .of_nonneg_of_le (fun y => mul_nonneg (pow_nonneg (hw y).le _) (abs_nonneg _)) hle (hr₀.add hQ₀)
  have hT1 : ∑' y, wt R x y ^ k * |v y - w y| ≤ P₀ * Q := (hS1.tsum_le_tsum (fun y => mul_le_mul_of_nonneg_left (hD y) (pow_nonneg (hw y).le _)) hr₀).trans hr₀'
  have hT2 : ∑' y, wt R x y ^ k * |v y - w y - q y| ≤ P₀ * Q + qA * a ^ 2 * G * Q :=
    (hS2.tsum_le_tsum hle (hr₀.add hQ₀)).trans ((hr₀.tsum_add hQ₀).trans_le (add_le_add hr₀' hQ₀'))
  have ha2 : a ^ 2 ≤ (1 + a) ^ 8 := (pow_le_pow_left₀ ha (by linarith) 2).trans (pow_le_pow_right₀ (by linarith) (by norm_num))
  obtain ⟨Y, hY⟩ : ∃ Y, Y = G * (1 + a) ^ 8 := ⟨_, rfl⟩
  have hY0 : 0 < Y := hY ▸ by positivity
  have hY2 : G ^ 2 * (1 + a) ^ 16 = Y ^ 2 := by rw [hY]; ring
  have haY : a ^ 2 * G ≤ Y := by rw [hY, mul_comm]; exact mul_le_mul_of_nonneg_left ha2 hG.le
  -- the case of the Taylor series
  have hmain : ¬1 ≤ L * Y → Y ≤ 256 ∧ ∑' y, wt R x y ^ k * |v y - w y - q y| ≤ B₄ * Q * Y ^ 2 := fun hLY => by
    rw [not_le] at hLY
    have hGY : G ≤ Y := hY ▸ le_mul_of_one_le_right hG.le (one_le_pow₀ (by linarith))
    obtain ⟨s, hs1, hsG⟩ : ∃ s : ℝ, 1 ≤ s ∧ s ^ 32 * G = 1 := by
      refine ⟨G ^ (-(1 / 32) : ℝ), Real.one_le_rpow_of_pos_of_le_one_of_nonpos hG hG1 (by norm_num), ?_⟩
      rw [← Real.rpow_natCast, ← Real.rpow_mul hG.le]
      norm_num
      rw [Real.rpow_neg_one, inv_mul_cancel₀ hG.ne']
    have hs0 : 0 < s := by linarith
    have hss : s₀ ≤ s := by
      by_contra hs
      have h1 : s ^ 32 * G ≤ L * Y := hL ▸ mul_le_mul (pow_le_pow_left₀ hs0.le (not_le.1 hs).le 32) hGY hG.le (by positivity)
      linarith
    have has : a ≤ s ^ 4 := by
      by_contra has
      have h1 : s ^ 32 * G ≤ Y := by
        calc _ = G * (s ^ 4) ^ 8 := by ring
          _ ≤ G * (1 + a) ^ 8 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) 8) hG.le
          _ = Y := hY.symm
      have h2 : Y ≤ L * Y := le_mul_of_one_le_left hY0.le hL1
      linarith
    obtain ⟨u, hu⟩ : ∃ u, u = s⁻¹ := ⟨_, rfl⟩
    have hu0 : 0 < u := hu ▸ inv_pos.2 hs0
    have hsu : s * u = 1 := hu ▸ mul_inv_cancel₀ hs0.ne'
    have hG2 : u ^ 64 = G ^ 2 := by
      calc u ^ 64 = u ^ 64 * (s ^ 32 * G) ^ 2 := by rw [hsG, one_pow, mul_one]
        _ = (s * u) ^ 64 * G ^ 2 := by ring
        _ = _ := by rw [hsu, one_pow, one_mul]
    have hGY2 : G ^ 2 ≤ Y ^ 2 := pow_le_pow_left₀ hG.le hGY 2
    have hGaY : qB * a ^ 2 * G * Q * G ^ 2 ≤ qB * Q * Y ^ 2 := by
      calc _ = qB * Q * (G * (a ^ 2 * G ^ 2)) := by ring
        _ ≤ qB * Q * (1 * ((1 + a) ^ 16 * G ^ 2)) := by
            have : a ^ 2 ≤ (1 + a) ^ 16 := (pow_le_pow_left₀ ha (by linarith) 2).trans (pow_le_pow_right₀ (by linarith) (by norm_num))
            gcongr
        _ = _ := by rw [← hY2]; ring
    refine ⟨?_, Real.tsum_le_of_sum_le (fun y => mul_nonneg (pow_nonneg (hw y).le _) (abs_nonneg _)) fun F => ?_⟩
    · have h1 : 1 + a ≤ 2 * s ^ 4 := by linarith [one_le_pow₀ (n := 4) hs1]
      calc Y = G * (1 + a) ^ 8 := hY
        _ ≤ G * (2 * s ^ 4) ^ 8 := by gcongr
        _ = 256 * (s ^ 32 * G) := by ring
        _ = 256 := by rw [hsG, mul_one]
    rw [← sum_filter_add_sum_filter_not F fun y => ‖siteToSpace y - siteToSpace x‖ ≤ s * R]
    have hF₁ : ∀ y ∈ F.filter fun y => ‖siteToSpace y - siteToSpace x‖ ≤ s * R, ‖siteToSpace y - siteToSpace x‖ ≤ s * R := fun y hy => (mem_filter.1 hy).2
    -- the sites far from `x`
    have hfar : ∑ y ∈ F with ¬‖siteToSpace y - siteToSpace x‖ ≤ s * R, wt R x y ^ k * |v y - w y - q y| ≤ (P₁ + qB) * Q * Y ^ 2 := by
      have h1 (y : Site) (hy : y ∈ F.filter fun y => ¬‖siteToSpace y - siteToSpace x‖ ≤ s * R) :
          wt R x y ^ k * |v y - w y - q y| ≤ G ^ 2 * (wt R x y ^ (k + 64) * v y + wt R x y ^ (k + 64) * |q y|) := by
        have h2 : s ≤ wt R x y := by
          rw [wt_eq]
          linarith [(lt_div_iff₀ hR).2 (not_le.1 (mem_filter.1 hy).2)]
        have h3 : 1 ≤ (wt R x y * u) ^ 64 := one_le_pow₀ (hsu.symm.trans_le (mul_le_mul_of_nonneg_right h2 hu0.le))
        have h4 : 0 ≤ wt R x y ^ k * |v y - w y - q y| := mul_nonneg (pow_nonneg (hw y).le _) (abs_nonneg _)
        calc _ ≤ wt R x y ^ k * |v y - w y - q y| * (wt R x y * u) ^ 64 := le_mul_of_one_le_right h4 h3
          _ = u ^ 64 * (wt R x y ^ (k + 64) * |v y - w y - q y|) := by rw [mul_pow, pow_add]; ring
          _ ≤ u ^ 64 * (wt R x y ^ (k + 64) * (v y + |q y|)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hDq y) (pow_nonneg (hw y).le _)) (by positivity)
          _ = _ := by rw [hG2, mul_add]
      have h5 := (hr₁.add hQ₁).sum_le_tsum (F.filter fun y => ¬‖siteToSpace y - siteToSpace x‖ ≤ s * R) fun y _ =>
        add_nonneg (mul_nonneg (pow_nonneg (hw y).le _) (hpm y)) (mul_nonneg (pow_nonneg (hw y).le _) (abs_nonneg _))
      rw [hr₁.tsum_add hQ₁] at h5
      calc _ ≤ G ^ 2 * (P₁ * Q + qB * a ^ 2 * G * Q) := by
            refine (sum_le_sum h1).trans ?_
            rw [← mul_sum]
            exact mul_le_mul_of_nonneg_left (h5.trans (add_le_add hr₁' hQ₁')) (by positivity)
        _ = P₁ * Q * G ^ 2 + qB * a ^ 2 * G * Q * G ^ 2 := by ring
        _ ≤ P₁ * Q * Y ^ 2 + qB * Q * Y ^ 2 := add_le_add (mul_le_mul_of_nonneg_left hGY2 (by positivity)) hGaY
        _ = _ := by ring
    -- the sites near `x`
    have h1 := hnear s hs1 has _ hF₁
    have h2 := hqcut s u hu0 hsu (F.filter fun y => ‖siteToSpace y - siteToSpace x‖ ≤ s * R)
    have h3 := hser s hss hsG has _ hF₁
    rw [hY2] at h3
    rw [hG2] at h2
    have h1' : ∑ y ∈ F with ‖siteToSpace y - siteToSpace x‖ ≤ s * R, wt R x y ^ k * |w y - fieldCov (cutLaw ε g lam R (nearPart x (s * R) h)) x y| ≤ K * Q * Y ^ 2 := by
      calc _ = (∑ y ∈ F with ‖siteToSpace y - siteToSpace x‖ ≤ s * R, wt R x y ^ k * |w y - fieldCov (cutLaw ε g lam R (nearPart x (s * R) h)) x y|) * (s * u) ^ 64 := by
            rw [hsu, one_pow, mul_one]
        _ = (∑ y ∈ F with ‖siteToSpace y - siteToSpace x‖ ≤ s * R, wt R x y ^ k * |w y - fieldCov (cutLaw ε g lam R (nearPart x (s * R) h)) x y|) * s ^ 64 * u ^ 64 := by
            rw [mul_pow, mul_assoc]
        _ ≤ K * Q * u ^ 64 := mul_le_mul_of_nonneg_right h1 (by positivity)
        _ ≤ _ := by rw [hG2]; exact mul_le_mul_of_nonneg_left hGY2 (by positivity)
    have hnr : ∑ y ∈ F with ‖siteToSpace y - siteToSpace x‖ ≤ s * R, wt R x y ^ k * |v y - w y - q y| ≤ (K + qB + B₃) * Q * Y ^ 2 := by
      refine (sum_le_sum fun y _ => ?_).trans ((sum_add_distrib.trans (congrArg (· + _) sum_add_distrib)).trans_le
        ((add_le_add (add_le_add h1' (h2.trans hGaY)) h3).trans_eq (by ring)))
      rw [← mul_add, ← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (hw y).le _)
      have h4 := abs_add_three (fieldCov (cutLaw ε g lam R (nearPart x (s * R) h)) x y - w y) (covarianceFirstTerm ε g lam R (nearPart x (s * R) h) x y - q y)
        (v y - fieldCov (cutLaw ε g lam R (nearPart x (s * R) h)) x y - covarianceFirstTerm ε g lam R (nearPart x (s * R) h) x y)
      rw [abs_sub_comm (fieldCov _ x y) (w y)] at h4
      refine le_trans (le_of_eq (congrArg abs ?_)) h4
      ring
    calc _ ≤ (K + qB + B₃) * Q * Y ^ 2 + (P₁ + qB) * Q * Y ^ 2 := add_le_add hnr hfar
      _ = _ := by rw [hB₄]; ring
  have hgoal1 : (P₀ * L ^ 2 + qA * L + 256 * B₄) * G * Q * (1 + a) ^ 8 = (P₀ * L ^ 2 + qA * L + 256 * B₄) * Q * Y := by rw [hY]; ring
  have hgoal2 : (P₀ * L ^ 2 + qA * L + 256 * B₄) * G ^ 2 * Q * (1 + a) ^ 16 = (P₀ * L ^ 2 + qA * L + 256 * B₄) * Q * Y ^ 2 := by rw [hY]; ring
  have hbig0 : 0 ≤ P₀ * L ^ 2 + qA * L := by positivity
  have hQ₀2 : qA * a ^ 2 * G * Q ≤ qA * Y * Q := by
    calc _ = qA * (a ^ 2 * G) * Q := by ring
      _ ≤ _ := by gcongr
  refine ⟨⟨hS1, ?_⟩, hS2, ?_⟩ <;> [rw [hgoal1]; rw [hgoal2]] <;> by_cases hLY : 1 ≤ L * Y
  · -- large sources or a coupling that is not small
    calc _ ≤ P₀ * Q := hT1
      _ ≤ P₀ * Q * (L * Y) := le_mul_of_one_le_right (by positivity) hLY
      _ ≤ P₀ * Q * (L ^ 2 * Y) := by gcongr; exact le_self_pow₀ hL1 two_ne_zero
      _ = P₀ * L ^ 2 * Q * Y := by ring
      _ ≤ _ := by gcongr; linarith [mul_nonneg hqA0 (zero_le_one.trans hL1)]
  · obtain ⟨h1, h2⟩ := hmain hLY
    have hle1 (y : Site) : wt R x y ^ k * |v y - w y| ≤ wt R x y ^ k * |v y - w y - q y| + wt R x y ^ k * |q y| := by
      rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (hw y).le _)
      have := abs_add_le (v y - w y - q y) (q y)
      rwa [sub_add_cancel] at this
    calc _ ≤ B₄ * Q * Y ^ 2 + qA * Y * Q :=
          (hS1.tsum_le_tsum hle1 (hS2.add hQ₀)).trans ((hS2.tsum_add hQ₀).trans_le (add_le_add h2 (hQ₀'.trans hQ₀2)))
      _ ≤ B₄ * Q * (256 * Y) + qA * L * Y * Q := by
          have h3 : Y ^ 2 ≤ 256 * Y := by rw [sq]; exact mul_le_mul_of_nonneg_right h1 hY0.le
          have h4 : qA ≤ qA * L := le_mul_of_one_le_right hqA0 hL1
          gcongr
      _ = (0 + qA * L + 256 * B₄) * Q * Y := by ring
      _ ≤ _ := by gcongr; positivity
  · calc _ ≤ P₀ * Q + qA * Y * Q := hT2.trans (add_le_add_right hQ₀2 _)
      _ ≤ P₀ * Q * (L * Y) ^ 2 + qA * Y * Q * (L * Y) :=
          add_le_add (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hLY)) (le_mul_of_one_le_right (by positivity) hLY)
      _ = (P₀ * L ^ 2 + qA * L) * Q * Y ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hP.le) (by positivity)
  · calc _ ≤ B₄ * Q * Y ^ 2 := (hmain hLY).2
      _ ≤ _ := by gcongr; linarith

end Phi44Eps.Proofs.SourceCov
