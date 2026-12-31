module

public import Phi44Eps.Proofs.S9.Covariance.Cut
import Phi44Eps.Proofs.S9.Derivatives.Terms

/-!
# The quadratic term of the expansion of the covariance

Paper `paper/phi44eps.tex`, lines 2906–2918. `Q_h(x,y) = ½ ∑_{z,w} V₂(x,y,z,w) h(z) h(w)`, with `|h(z)| ≤ a R^{-(3+α)/2} (1+|z-x|/R)`.

* `quad_facts`: the sum over `y` with a polynomial weight is at most `C a² g_R R^α`, (e.src.covtail).
* `quad_cut`: the change if `h` is restricted to the ball of radius `s R` around `x`.
-/

public section

open Finset MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.SourceCov

open Derivatives

variable {c C ε : ℝ} {Cnk : ℕ → ℕ → ℝ} {g : ℝ≥0∞} {lam R : ℝ}

private theorem size_quad (hR : 0 < R) (A B : ℝ) : A * probeSize ε R ^ 2 * (B * R ^ (alphaExp ε + (3 + alphaExp ε))) = A * B * R ^ alphaExp ε := by
  have h1 : R ^ (alphaExp ε + (3 + alphaExp ε)) = R ^ alphaExp ε * (R ^ 3 * R ^ alphaExp ε) := by
    rw [Real.rpow_add hR, Real.rpow_add hR]
    norm_num
  calc _ = A * B * R ^ alphaExp ε * (probeSize ε R ^ 2 * (R ^ 3 * R ^ alphaExp ε)) := by rw [h1]; ring
    _ = _ := by rw [probeSize_sq hR, mul_one]

private theorem pair_le (hR : 0 < R) {x : Site} {h : Field} {a : ℝ} (ha : 0 ≤ a) (hh : ∀ z, |h z| ≤ a * probeSize ε R * wt R x z) (y : Site) (p : Site × Site) :
    |h p.1 * h p.2| ≤ a ^ 2 * probeSize ε R ^ 2 * (1 + siteDiam ![x, y, p.1, p.2] / R) ^ 2 := by
  have hν := probeSize_pos (ε := ε) hR
  obtain ⟨h1, h2⟩ := dist_le_diam hR x y p
  have hd : 0 ≤ siteDiam ![x, y, p.1, p.2] / R := div_nonneg Metric.diam_nonneg hR.le
  have h3 := (hh p.1).trans (mul_le_mul_of_nonneg_left ((wt_eq R x p.1).trans_le h1) (by positivity))
  have h4 := (hh p.2).trans (mul_le_mul_of_nonneg_left ((wt_eq R x p.2).trans_le h2) (by positivity))
  rw [abs_mul]
  exact (mul_le_mul h3 h4 (abs_nonneg _) (by positivity)).trans_eq (by ring)

private theorem firstTerm_eq (h : Field) (x y : Site) :
    covarianceFirstTerm ε g lam R h x y = (∑' p : Site × Site, signedCumulant (cutLaw ε g lam R 0) ![x, y, p.1, p.2] * (h p.1 * h p.2)) / 2 := by
  simp only [covarianceFirstTerm, mul_assoc]

/-- The second bound in (e.src.covtail). -/
theorem quad_facts (H : WeakData c C Cnk ε g lam R) (x : Site) {h : Field} {a : ℝ} (ha : 0 ≤ a) (hh : ∀ z, |h z| ≤ a * probeSize ε R * wt R x z) (j : ℕ) :
    (∀ y, Summable fun p : Site × Site => signedCumulant (cutLaw ε g lam R 0) ![x, y, p.1, p.2] * (h p.1 * h p.2)) ∧
      (Summable fun y => wt R x y ^ j * |covarianceFirstTerm ε g lam R h x y|) ∧
      ∑' y, wt R x y ^ j * |covarianceFirstTerm ε g lam R h x y| ≤ |Cnk 2 (j + 2)| * a ^ 2 * runningCoupling ε g lam R * R ^ alphaExp ε := by
  have hR := H.pos
  obtain ⟨h1, h2, h3⟩ := WeakData.quadratic_sum H x (K := fun p => h p.1 * h p.2) (A := a ^ 2 * probeSize ε R ^ 2) (k := j) (j := j + 2) fun y p => by
    have hw := wt_le_diam hR x y p.1 p.2
    have hw0 := (wt_pos hR x y).le
    calc _ ≤ (1 + siteDiam ![x, y, p.1, p.2] / R) ^ j * (a ^ 2 * probeSize ε R ^ 2 * (1 + siteDiam ![x, y, p.1, p.2] / R) ^ 2) :=
          mul_le_mul (pow_le_pow_left₀ hw0 hw j) (pair_le hR ha hh y p) (abs_nonneg _) (pow_nonneg (hw0.trans hw) j)
      _ = _ := by ring
  have e (y : Site) : wt R x y ^ j * |covarianceFirstTerm ε g lam R h x y| =
      2⁻¹ * (wt R x y ^ j * |∑' p : Site × Site, signedCumulant (cutLaw ε g lam R 0) ![x, y, p.1, p.2] * (h p.1 * h p.2)|) := by
    rw [firstTerm_eq, abs_div, abs_two]
    ring
  refine ⟨h1, (h2.mul_left 2⁻¹).congr fun y => (e y).symm, ?_⟩
  rw [tsum_congr e, tsum_mul_left, size_quad hR] at *
  have h4 : 0 ≤ ∑' y, wt R x y ^ j * |∑' p : Site × Site, signedCumulant (cutLaw ε g lam R 0) ![x, y, p.1, p.2] * (h p.1 * h p.2)| :=
    tsum_nonneg fun y => mul_nonneg (pow_nonneg (wt_pos hR x y).le j) (abs_nonneg _)
  linarith

/-- The quadratic term changes little if the source is restricted to the ball of radius `s R` (line 2918). -/
theorem quad_cut (H : WeakData c C Cnk ε g lam R) (x : Site) {h : Field} {a : ℝ} (ha : 0 ≤ a) (hh : ∀ z, |h z| ≤ a * probeSize ε R * wt R x z) (j : ℕ) {s u : ℝ}
    (hu : 0 < u) (hsu : s * u = 1) (F : Finset Site) :
    ∑ y ∈ F, wt R x y ^ j * |covarianceFirstTerm ε g lam R (nearPart x (s * R) h) x y - covarianceFirstTerm ε g lam R h x y| ≤
      |Cnk 2 (j + 66)| * a ^ 2 * runningCoupling ε g lam R * R ^ alphaExp ε * u ^ 64 := by
  have hR := H.pos
  have hh' (z : Site) : |nearPart x (s * R) h z| ≤ a * probeSize ε R * wt R x z := (abs_nearPart_le _ _ _ _).trans (hh z)
  have key (y : Site) (p : Site × Site) : |nearPart x (s * R) h p.1 * nearPart x (s * R) h p.2 - h p.1 * h p.2| ≤
      a ^ 2 * u ^ 64 * probeSize ε R ^ 2 * (1 + siteDiam ![x, y, p.1, p.2] / R) ^ 66 := by
    obtain ⟨h1, h2⟩ := dist_le_diam hR x y p
    have hd : 0 ≤ siteDiam ![x, y, p.1, p.2] / R := div_nonneg Metric.diam_nonneg hR.le
    by_cases hz : ‖siteToSpace p.1 - siteToSpace x‖ ≤ s * R ∧ ‖siteToSpace p.2 - siteToSpace x‖ ≤ s * R
    · rw [nearPart_eq h hz.1, nearPart_eq h hz.2, sub_self, abs_zero]
      positivity
    have h3 : nearPart x (s * R) h p.1 * nearPart x (s * R) h p.2 = 0 := by
      rw [not_and_or, not_le, not_le] at hz
      rcases hz with hz | hz
      · rw [nearPart_eq_zero h hz, zero_mul]
      · rw [nearPart_eq_zero h hz, mul_zero]
    have h4 : s ≤ 1 + siteDiam ![x, y, p.1, p.2] / R := by
      rw [not_and_or, not_le, not_le] at hz
      rcases hz with hz | hz
      · linarith [(lt_div_iff₀ hR).2 hz]
      · linarith [(lt_div_iff₀ hR).2 hz]
    have h5 : 1 ≤ (u * (1 + siteDiam ![x, y, p.1, p.2] / R)) ^ 64 := one_le_pow₀ (by
      rw [mul_comm u]
      exact hsu.symm.trans_le (mul_le_mul_of_nonneg_right h4 hu.le))
    rw [h3, zero_sub, abs_neg]
    calc _ ≤ a ^ 2 * probeSize ε R ^ 2 * (1 + siteDiam ![x, y, p.1, p.2] / R) ^ 2 := pair_le hR ha hh y p
      _ ≤ a ^ 2 * probeSize ε R ^ 2 * (1 + siteDiam ![x, y, p.1, p.2] / R) ^ 2 * (u * (1 + siteDiam ![x, y, p.1, p.2] / R)) ^ 64 := le_mul_of_one_le_right (by positivity) h5
      _ = _ := by ring
  obtain ⟨-, h2, h3⟩ := WeakData.quadratic_sum H x (K := fun p => nearPart x (s * R) h p.1 * nearPart x (s * R) h p.2 - h p.1 * h p.2) (A := a ^ 2 * u ^ 64 * probeSize ε R ^ 2)
    (k := j) (j := j + 66) fun y p => by
      have hw := wt_le_diam hR x y p.1 p.2
      have hw0 := (wt_pos hR x y).le
      calc _ ≤ (1 + siteDiam ![x, y, p.1, p.2] / R) ^ j * (a ^ 2 * u ^ 64 * probeSize ε R ^ 2 * (1 + siteDiam ![x, y, p.1, p.2] / R) ^ 66) :=
            mul_le_mul (pow_le_pow_left₀ hw0 hw j) (key y p) (abs_nonneg _) (pow_nonneg (hw0.trans hw) j)
        _ = _ := by ring
  have hs1 := (quad_facts H x ha hh' 0).1
  have hs2 := (quad_facts H x ha hh 0).1
  have e (y : Site) : covarianceFirstTerm ε g lam R (nearPart x (s * R) h) x y - covarianceFirstTerm ε g lam R h x y =
      (∑' p : Site × Site, signedCumulant (cutLaw ε g lam R 0) ![x, y, p.1, p.2] * (nearPart x (s * R) h p.1 * nearPart x (s * R) h p.2 - h p.1 * h p.2)) / 2 := by
    simp only [firstTerm_eq, mul_sub]
    rw [(hs1 y).tsum_sub (hs2 y)]
    ring
  rw [size_quad hR] at h3
  have h0 (y : Site) : 0 ≤ wt R x y ^ j * |∑' p : Site × Site, signedCumulant (cutLaw ε g lam R 0) ![x, y, p.1, p.2] *
      (nearPart x (s * R) h p.1 * nearPart x (s * R) h p.2 - h p.1 * h p.2)| := mul_nonneg (pow_nonneg (wt_pos hR x y).le j) (abs_nonneg _)
  refine ((sum_le_sum fun y _ => ?_).trans (h2.sum_le_tsum F fun y _ => h0 y)).trans (h3.trans_eq (by ring))
  rw [e, abs_div, abs_two]
  exact mul_le_mul_of_nonneg_left (half_le_self (abs_nonneg _)) (pow_nonneg (wt_pos hR x y).le j)

/-- The restriction to a ball has finite support. -/
theorem nearPart_finite (hR : 0 < R) (x : Site) {s : ℝ} (hs : 1 ≤ s) (h : Field) : (nearPart x (s * R) h).support.Finite := by
  refine (ballSource_finite (ε := 0) hR (siteToSpace x) hs 1).subset fun z hz => ?_
  have h1 : ‖siteToSpace z - siteToSpace x‖ ≤ s * R := by
    by_contra h1
    exact hz (nearPart_eq_zero h (not_le.1 h1))
  rw [Function.mem_support, ballSource_eq h1, one_mul]
  exact (probeSize_pos hR).ne'

end Phi44Eps.Proofs.SourceCov
