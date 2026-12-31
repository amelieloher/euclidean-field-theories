module

public import Phi44Eps.Proofs.S9.Derivatives.Setup
import Phi44Eps.Proofs.S9.Derivatives.Finite
import Phi44Eps.Proofs.S9.Derivatives.Pinned

/-!
# The pair function and the quadratic term, with polynomial weights

Paper `paper/phi44eps.tex`, lines 2906–2912, (e.src.covtail), from Proposition 9.1. The paper has exponential weights; polynomial weights of every degree serve as well, since `s = g_R^{-1/32}` is a power of `g_R`.

* `exists_row_sum`: `∑_y (1+|x-y|/R)^N G_R(x,y) ≤ P R^α`.
* `WeakData.quartic_sum`: `∑_{y,z,w} (1+diam(x,y,z,w)/R)^N V₂(x,y,z,w) ≤ C g_R R^{3+2α}`.
* `WeakData.quadratic_sum`: the sum over `y` of `∑_{z,w} V₂(x,y,z,w) K(z,w)` for a function `K` that grows at most like a power of the diameter.
-/

public section

open Finset MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.SourceCov

open Derivatives Present

/-- The weight `1 + |x-y|/R`. -/
@[expose] noncomputable def wt (R : ℝ) (x y : Site) : ℝ := 1 + siteNorm (x - y) / R

theorem one_le_wt {R : ℝ} (hR : 0 < R) (x y : Site) : 1 ≤ wt R x y := le_add_of_nonneg_right (div_nonneg (norm_nonneg _) hR.le)

theorem wt_pos {R : ℝ} (hR : 0 < R) (x y : Site) : 0 < wt R x y := one_pos.trans_le (one_le_wt hR x y)

theorem wt_eq (R : ℝ) (x y : Site) : wt R x y = 1 + ‖siteToSpace y - siteToSpace x‖ / R := by rw [wt, siteNorm_sub, norm_sub_rev]

variable {c C ε : ℝ} {Cnk : ℕ → ℕ → ℝ} {g : ℝ≥0∞} {lam R : ℝ}

/-- The sum of a row of `G_R` with a polynomial weight. -/
theorem exists_row_sum (hc : 0 < c) (C : ℝ) (N : ℕ) : ∃ P : ℝ, 0 ≤ P ∧ ∀ {ε : ℝ} {g : ℝ≥0∞} {lam R : ℝ}, Decaying c C ε g lam R → ∀ x : Site,
    (Summable fun y => wt R x y ^ N * pairMoment (cutLaw ε g lam R 0) x y) ∧ ∑' y, wt R x y ^ N * pairMoment (cutLaw ε g lam R 0) x y ≤ P * R ^ alphaExp ε := by
  obtain ⟨P, hP, h⟩ := exists_pow_mul_exp_le hc N
  refine ⟨P * |C|, by positivity, fun {ε g lam R} H x => ?_⟩
  have hR := H.pos
  have key (y : Site) : wt R x y ^ N * pairMoment (cutLaw ε g lam R 0) x y ≤ P * (Real.exp (c * siteNorm (y - x) / R) * pairMoment (cutLaw ε g lam R 0) x y) := by
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (H.pairMoment_nonneg x y)
    have h1 := h (siteNorm (y - x) / R) (div_nonneg (norm_nonneg _) hR.le)
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (c * (siteNorm (y - x) / R))).le
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at h2
    rwa [wt_eq, ← siteNorm_sub, mul_div_assoc]
  have h0 (y : Site) : 0 ≤ wt R x y ^ N * pairMoment (cutLaw ε g lam R 0) x y := mul_nonneg (pow_nonneg (wt_pos hR x y).le _) (H.pairMoment_nonneg x y)
  have h1 := (H.summable_shift x).mul_left P
  have h2 : Summable fun y => wt R x y ^ N * pairMoment (cutLaw ε g lam R 0) x y := .of_nonneg_of_le h0 key h1
  refine ⟨h2, (h2.tsum_le_tsum key h1).trans ?_⟩
  rw [tsum_mul_left, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((H.tsum_shift_le x).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.rpow_nonneg hR.le _))) hP

/-- `(1+diam(x,y,z,w)/R)^N V₂(x,y,z,w)`. -/
noncomputable def quarticWeight (ε : ℝ) (g : ℝ≥0∞) (lam R : ℝ) (x : Site) (N : ℕ) (t : Site × Site × Site) : ℝ :=
  (1 + siteDiam ![x, t.1, t.2.1, t.2.2] / R) ^ N * signedCumulant (cutLaw ε g lam R 0) ![x, t.1, t.2.1, t.2.2]

/-- The configurations of four points with the first at the origin, as three points. -/
private def pinEquiv (x : Site) : Site × Site × Site ≃ PinnedFamily Site 4 where
  toFun t := ⟨![0, t.1 - x, t.2.1 - x, t.2.2 - x], fun i hi => by rw [show i = 0 from Fin.ext hi]; rfl⟩
  invFun y := (y.1 1 + x, y.1 2 + x, y.1 3 + x)
  left_inv t := by simp
  right_inv y := by
    refine Subtype.ext (funext fun i => ?_)
    have h0 := y.2 0 rfl
    fin_cases i <;> simp [h0]

theorem WeakData.quartic_sum (H : WeakData c C Cnk ε g lam R) (x : Site) (N : ℕ) : Summable (quarticWeight ε g lam R x N) ∧
    ∑' t, quarticWeight ε g lam R x N t ≤ |Cnk 2 N| * runningCoupling ε g lam R * R ^ (alphaExp ε + (3 + alphaExp ε)) := by
  obtain ⟨h1, h2⟩ := H.moments 2 N (by norm_num)
  have hF (t : Site × Site × Site) : (1 + siteDiam (pinEquiv x t).1 / R) ^ N * signedCumulant (cutLaw ε g lam R 0) (pinEquiv x t).1 = quarticWeight ε g lam R x N t := by
    have e : (pinEquiv x t).1 = fun i => ![x, t.1, t.2.1, t.2.2] i - x := by
      funext i
      fin_cases i <;> simp [pinEquiv]
    have h3 := (siteDiam_shift (ι := Fin 4)).sub ![x, t.1, t.2.1, t.2.2] x
    have h4 := (H.toDecaying.cumulant_shift (ι := Fin 4)).sub ![x, t.1, t.2.1, t.2.2] x
    rw [e, h3, h4, quarticWeight]
  have h5 := (pinEquiv x).summable_iff.2 h1
  have h6 := (pinEquiv x).tsum_eq fun y => (1 + siteDiam y.1 / R) ^ N * signedCumulant (cutLaw ε g lam R 0) y.1
  simp only [Function.comp_def, hF] at h5 h6
  refine ⟨h5, (h6.trans_le h2).trans ?_⟩
  have e2 : (((2 : ℕ) : ℝ) - 1) * (3 + alphaExp ε) = 3 + alphaExp ε := by norm_num
  rw [e2, pow_one]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) H.coupling_pos.le) (Real.rpow_nonneg H.pos.le _)

theorem wt_le_diam (hR : 0 < R) (x y z w : Site) : wt R x y ≤ 1 + siteDiam ![x, y, z, w] / R := by
  rw [wt, siteNorm_sub]
  exact add_le_add_right (div_le_div_of_nonneg_right (norm_sub_le_configDiam (fun i => siteToSpace (![x, y, z, w] i)) 0 1) hR.le) 1

theorem dist_le_diam (hR : 0 < R) (x y : Site) (p : Site × Site) :
    1 + ‖siteToSpace p.1 - siteToSpace x‖ / R ≤ 1 + siteDiam ![x, y, p.1, p.2] / R ∧ 1 + ‖siteToSpace p.2 - siteToSpace x‖ / R ≤ 1 + siteDiam ![x, y, p.1, p.2] / R :=
  ⟨add_le_add_right (div_le_div_of_nonneg_right (norm_sub_le_configDiam (fun i => siteToSpace (![x, y, p.1, p.2] i)) 2 0) hR.le) 1,
    add_le_add_right (div_le_div_of_nonneg_right (norm_sub_le_configDiam (fun i => siteToSpace (![x, y, p.1, p.2] i)) 3 0) hR.le) 1⟩

/-- The sum over `y` of a quadratic term. -/
theorem WeakData.quadratic_sum (H : WeakData c C Cnk ε g lam R) (x : Site) {K : Site × Site → ℝ} {A : ℝ} {k j : ℕ}
    (hK : ∀ y p, wt R x y ^ k * |K p| ≤ A * (1 + siteDiam ![x, y, p.1, p.2] / R) ^ j) :
    (∀ y, Summable fun p : Site × Site => signedCumulant (cutLaw ε g lam R 0) ![x, y, p.1, p.2] * K p) ∧
      (Summable fun y => wt R x y ^ k * |∑' p : Site × Site, signedCumulant (cutLaw ε g lam R 0) ![x, y, p.1, p.2] * K p|) ∧
      ∑' y, wt R x y ^ k * |∑' p : Site × Site, signedCumulant (cutLaw ε g lam R 0) ![x, y, p.1, p.2] * K p| ≤
        A * (|Cnk 2 j| * runningCoupling ε g lam R * R ^ (alphaExp ε + (3 + alphaExp ε))) := by
  have hR := H.pos
  obtain ⟨h1, h2⟩ := WeakData.quartic_sum H x j
  have hV (y : Site) (p : Site × Site) : 0 ≤ signedCumulant (cutLaw ε g lam R 0) ![x, y, p.1, p.2] := H.toDecaying.cumulant_nonneg (by decide) (by decide) _
  have hd (y : Site) (p : Site × Site) : 0 ≤ siteDiam ![x, y, p.1, p.2] / R := div_nonneg Metric.diam_nonneg hR.le
  have hA : 0 ≤ A := by
    have h3 := (mul_nonneg (pow_nonneg (wt_pos hR x x).le k) (abs_nonneg (K (x, x)))).trans (hK x (x, x))
    exact nonneg_of_mul_nonneg_left h3 (pow_pos (by linarith [hd x (x, x)]) j)
  have hw (y : Site) : 0 < wt R x y ^ k := pow_pos (wt_pos hR x y) k
  have h3 (y : Site) (p : Site × Site) : wt R x y ^ k * |signedCumulant (cutLaw ε g lam R 0) ![x, y, p.1, p.2] * K p| ≤ A * quarticWeight ε g lam R x j (y, p) := by
    rw [abs_mul, abs_of_nonneg (hV y p), quarticWeight]
    calc _ = wt R x y ^ k * |K p| * signedCumulant (cutLaw ε g lam R 0) ![x, y, p.1, p.2] := by ring
      _ ≤ A * (1 + siteDiam ![x, y, p.1, p.2] / R) ^ j * signedCumulant (cutLaw ε g lam R 0) ![x, y, p.1, p.2] := mul_le_mul_of_nonneg_right (hK y p) (hV y p)
      _ = _ := by ring
  have h4 (y : Site) : Summable fun p => A * quarticWeight ε g lam R x j (y, p) := (h1.prod_factor y).mul_left A
  have h5 (y : Site) : Summable fun p : Site × Site => |signedCumulant (cutLaw ε g lam R 0) ![x, y, p.1, p.2] * K p| :=
    .of_nonneg_of_le (fun _ => abs_nonneg _) (fun p => (le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ (one_le_wt hR x y))).trans (h3 y p)) (h4 y)
  have h6 (y : Site) : wt R x y ^ k * |∑' p : Site × Site, signedCumulant (cutLaw ε g lam R 0) ![x, y, p.1, p.2] * K p| ≤ ∑' p, A * quarticWeight ε g lam R x j (y, p) := by
    refine (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm (f := fun p : Site × Site => signedCumulant (cutLaw ε g lam R 0) ![x, y, p.1, p.2] * K p) (h5 y)) (hw y).le).trans ?_
    rw [← tsum_mul_left]
    exact ((h5 y).mul_left _).tsum_le_tsum (h3 y) (h4 y)
  have h7 : Summable fun y => ∑' p, A * quarticWeight ε g lam R x j (y, p) := (h1.mul_left A).prod
  have h8 := Summable.of_nonneg_of_le (fun y => mul_nonneg (hw y).le (abs_nonneg _)) h6 h7
  refine ⟨fun y => (h5 y).of_abs, h8, (h8.tsum_le_tsum h6 h7).trans ?_⟩
  rw [← (h1.mul_left A).tsum_prod, tsum_mul_left]
  exact mul_le_mul_of_nonneg_left h2 hA

end Phi44Eps.Proofs.SourceCov
