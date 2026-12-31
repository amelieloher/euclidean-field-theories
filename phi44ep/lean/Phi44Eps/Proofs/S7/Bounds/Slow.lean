module

public import Phi44Eps.Statements.S7.WeakStatements
import Phi44Eps.Proofs.S6.Bubble.Proof
import Phi44Eps.Proofs.S7.Bounds.KernelMoments
import Phi44Eps.Proofs.S7.Bounds.Numbers
import Phi44Eps.Proofs.S7.Running.Proof
import Phi44Eps.Proofs.S7.Running.Sums
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The coupling changes slowly

Paper `paper/phi44eps.tex`, lines 2162–2179, Step 1 of the proof of Lemma 7.11. By (e.flow.G) the bubble `B_R` increases at most like `R^ε log R`, and Proposition 6.1 bounds the coupling by
the bubble on both sides. The differential inequality is integrated for the finite partial sums of the bubble.
-/

public section

open Finset
open scoped ENNReal

namespace Phi44Eps.Proofs.Present

variable {ε : ℝ} {g : ℝ≥0∞} {lam R : ℝ}

/-- The hypotheses of Lemma 7.11 on the lengths `[r₀, R₁]`. -/
structure InRange (θ r₀ ε : ℝ) (g : ℝ≥0∞) (lam R₁ : ℝ) : Prop where
  param : IsFlowParam ε g lam
  strip : InStrip (1 / 10) ε g lam (Set.Icc r₀ R₁)
  small : ∀ R ∈ Set.Icc r₀ R₁, runningCoupling ε g lam R ≤ θ

theorem hasSum_twoPoint (hs : ShapeSeriesConverge ε g lam R) : HasSum (twoPoint (cutLaw ε g lam R 0)) (cutChi ε g lam R) := by
  have h := hs.profile.2.mul_right (cutChi ε g lam R)
  simpa only [profileWeight, div_mul_cancel₀ _ hs.chi_pos.ne', one_mul] using h

private theorem siteConv_le {f h : Site → ℝ} {A B : ℝ} (hf : ∀ x, 0 ≤ f x) (hh : ∀ x, 0 ≤ h x) (hB : ∀ x, h x ≤ B) (hA : HasSum f A) (x : Site) : siteConv f h x ≤ A * B := by
  have h1 := hA.mul_right B
  have h2 (y : Site) : f y * h (x - y) ≤ f y * B := mul_le_mul_of_nonneg_left (hB _) (hf y)
  exact (Summable.tsum_le_tsum h2 (h1.summable.of_nonneg_of_le (fun y => mul_nonneg (hf y) (hh _)) h2) h1.summable).trans_eq h1.tsum_eq

private theorem siteConv_le' {f h : Site → ℝ} {A B : ℝ} (hf : ∀ x, 0 ≤ f x) (hh : ∀ x, 0 ≤ h x) (hB : ∀ x, f x ≤ B) (hA : HasSum h A) (x : Site) : siteConv f h x ≤ B * A := by
  have h1 := ((Equiv.subLeft x).hasSum_iff.2 hA).mul_left B
  have h2 (y : Site) : f y * h (x - y) ≤ B * h (x - y) := mul_le_mul_of_nonneg_right (hB _) (hh _)
  exact (Summable.tsum_le_tsum h2 (h1.summable.of_nonneg_of_le (fun y => mul_nonneg (hf y) (hh _)) h2) h1.summable).trans_eq h1.tsum_eq

/-- The growth of the partial sums of the bubble at one length (line 2166). -/
private theorem exists_partial_growth : ∃ A : ℝ, 0 < A ∧ ∀ (ε : ℝ) (g : ℝ≥0∞) (lam R : ℝ), IsFlowParam ε g lam → 1 ≤ R → cutSusceptibility ε g lam R < ⊤ →
    |runningMass ε g lam R - 1| ≤ 1 / 10 → ∀ S : Finset Site, ∃ d : ℝ, HasDerivAt (fun r => ∑ x ∈ S, twoPoint (cutLaw ε g lam r 0) x ^ 2) d R ∧ d ≤ R⁻¹ * (A * R ^ ε) := by
  obtain ⟨D, hD, hK⟩ := exists_scaledKernel_bound
  obtain ⟨c, hc, C, hC, hstrip⟩ := exists_strip_bounds
  refine ⟨4 * D * C ^ 2, by positivity, fun ε g lam R hp hR1 hχ hy S => ?_⟩
  have hR : 0 < R := one_pos.trans_le hR1
  obtain ⟨hs, hd⟩ := twoPointFlow ε g lam R hp hR hχ
  obtain ⟨hc1, hC1, -, -⟩ := hstrip ε g lam R hp hy
  set G := twoPoint (cutLaw ε g lam R 0) with hG
  set χ := cutChi ε g lam R with hχdef
  have hG0 : ∀ x, 0 ≤ G x := FlowRunning.twoPoint_nonneg hp hR
  have hK0 : ∀ x, 0 ≤ smoothingKernel R x := FlowRunning.smoothingKernel_nonneg R
  have hsum : HasSum G χ := hasSum_twoPoint hs
  have hR3 : 0 < R ^ 3 := by positivity
  have hK1 (x : Site) : smoothingKernel R x ≤ D / R ^ 3 := by rw [le_div_iff₀ hR3, mul_comm]; exact hK R hR1 x
  have hconv (x : Site) : siteConv (siteConv G (smoothingKernel R)) G x ≤ χ * (D / R ^ 3) * χ :=
    siteConv_le' (fun y => tsum_nonneg fun z => mul_nonneg (hG0 z) (hK0 _)) hG0 (siteConv_le hG0 hK0 hK1 hsum) hsum x
  have hα := alphaExp_bounds hp
  have hy' := abs_le.1 hy
  have hdpos : 0 < cutMass ε R := by
    by_contra! h
    have : runningMass ε g lam R ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h hs.chi_pos.le
    linarith
  have hκ : 0 ≤ alphaExp ε * cutMass ε R := mul_nonneg (by linarith) hdpos.le
  have hloop (x : Site) : 0 ≤ ∑' p : Site × Site, smoothingKernel R (p.1 - p.2) * signedCumulant (cutLaw ε g lam R 0) ![0, x, p.1, p.2] :=
    tsum_nonneg fun p => mul_nonneg (hK0 _) (FlowRunning.cumulant_nonneg hp hR (Fin 4) (by decide) (by decide) _)
  refine ⟨_, HasDerivAt.fun_sum fun x _ => ((hd x).2.pow 2), ?_⟩
  set b := R⁻¹ * (alphaExp ε * cutMass ε R * (χ * (D / R ^ 3) * χ)) with hb
  have hb0 : 0 ≤ b := by have := hs.chi_pos; positivity
  have h1 (x : Site) (_ : x ∈ S) : ((2 : ℕ) : ℝ) * G x ^ (2 - 1) *
      (R⁻¹ * (alphaExp ε * cutMass ε R * (siteConv (siteConv G (smoothingKernel R)) G x -
        1 / 2 * ∑' p : Site × Site, smoothingKernel R (p.1 - p.2) * signedCumulant (cutLaw ε g lam R 0) ![0, x, p.1, p.2]))) ≤ G x * (2 * b) := by
    have h2 : R⁻¹ * (alphaExp ε * cutMass ε R * (siteConv (siteConv G (smoothingKernel R)) G x -
        1 / 2 * ∑' p : Site × Site, smoothingKernel R (p.1 - p.2) * signedCumulant (cutLaw ε g lam R 0) ![0, x, p.1, p.2])) ≤ b := by
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hκ) (inv_nonneg.2 hR.le)
      linarith [hconv x, hloop x]
    calc _ = G x * (2 * (R⁻¹ * (alphaExp ε * cutMass ε R * (siteConv (siteConv G (smoothingKernel R)) G x -
        1 / 2 * ∑' p : Site × Site, smoothingKernel R (p.1 - p.2) * signedCumulant (cutLaw ε g lam R 0) ![0, x, p.1, p.2])))) := by push_cast; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 zero_le_two) (hG0 x)
  refine (sum_le_sum h1).trans ?_
  rw [← sum_mul]
  have h3 : ∑ x ∈ S, G x ≤ χ := sum_le_hasSum S (fun x _ => hG0 x) hsum
  refine (mul_le_mul_of_nonneg_right h3 (by positivity)).trans ?_
  have hscale : χ ^ 2 = scaledChi ε g lam R ^ 2 * (R ^ ε * R ^ 3) := by
    have h4 : R ^ ε * R ^ (3 : ℕ) = (R ^ alphaExp ε) ^ 2 := by
      rw [← Real.rpow_natCast R 3, ← Real.rpow_add hR, ← Real.rpow_natCast, ← Real.rpow_mul hR.le]
      congr 1
      unfold alphaExp
      push_cast
      ring
    rw [h4, scaledChi, mul_pow, mul_right_comm, ← mul_pow, ← Real.rpow_add hR, neg_add_cancel, Real.rpow_zero, one_pow, one_mul]
  have hprod : alphaExp ε * runningMass ε g lam R ≤ 2 := by nlinarith [hy'.1, hy'.2, hα.1, hα.2]
  have hX : scaledChi ε g lam R ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ (hc.le.trans hc1) hC1 2
  have hRε : 0 < R ^ ε := Real.rpow_pos_of_pos hR ε
  calc χ * (2 * b) = R⁻¹ * (2 * (alphaExp ε * runningMass ε g lam R) * D * (χ ^ 2 / R ^ 3)) := by
        rw [hb, runningMass]; ring
    _ = R⁻¹ * (2 * (alphaExp ε * runningMass ε g lam R) * D * (scaledChi ε g lam R ^ 2 * R ^ ε)) := by
        rw [hscale]; field_simp
    _ ≤ R⁻¹ * (2 * 2 * D * (C ^ 2 * R ^ ε)) := by gcongr
    _ = _ := by ring

/-- The bubble increases at most like `R^ε log R` (line 2169). -/
private theorem exists_bubble_growth : ∃ A : ℝ, 0 < A ∧ ∀ {θ r₀ ε : ℝ} {g : ℝ≥0∞} {lam R₁ : ℝ}, 1 ≤ r₀ → InRange θ r₀ ε g lam R₁ → ∀ r R : ℝ, r₀ ≤ r → r ≤ R → R ≤ R₁ →
    bubble ε g lam R ≤ bubble ε g lam r + A * R ^ ε * Real.log (R / r) := by
  obtain ⟨A, hA, hgrow⟩ := exists_partial_growth
  refine ⟨A, hA, fun {θ r₀ ε g lam R₁} h1 hh r R hr hrR hR => ?_⟩
  have hp := hh.param
  have hr0 : 0 < r := one_pos.trans_le (h1.trans hr)
  have hR0 : 0 < R := hr0.trans_le hrR
  have hmem {t : ℝ} (ht : t ∈ Set.Icc r R) : t ∈ Set.Icc r₀ R₁ := ⟨hr.trans ht.1, ht.2.trans hR⟩
  have hsum {t : ℝ} (ht : t ∈ Set.Icc r R) : Summable fun x : Site => twoPoint (cutLaw ε g lam t 0) x ^ 2 :=
    (couplingBubble ε hp.1 (hp.2.1.trans (by norm_num)) g hp.2.2.1 lam (fun hg => neg_pos.1 (hp.2.2.2 hg)) t (hr0.trans_le ht.1) (hh.strip t (hmem ht)).1).2.1
  have hS (S : Finset Site) : ∑ x ∈ S, twoPoint (cutLaw ε g lam R 0) x ^ 2 ≤ bubbleSum ε g lam r + A * R ^ ε * Real.log (R / r) := by
    set φ : ℝ → ℝ := fun t => ∑ x ∈ S, twoPoint (cutLaw ε g lam t 0) x ^ 2
    have hd (t : ℝ) (ht : t ∈ Set.Icc r R) : ∃ d, HasDerivAt φ d t ∧ d ≤ t⁻¹ * (A * R ^ ε) := by
      obtain ⟨d, h2, h3⟩ := hgrow ε g lam t hp (h1.trans (hr.trans ht.1)) (hh.strip t (hmem ht)).1 (hh.strip t (hmem ht)).2 S
      have ht0 : 0 < t := hr0.trans_le ht.1
      exact ⟨d, h2, h3.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht0.le ht.2 hp.1) hA.le) (inv_nonneg.2 ht0.le))⟩
    have hd2 (t : ℝ) (ht : t ∈ Set.Icc r R) : ∃ d ≤ 0, HasDerivAt (fun t => φ t - A * R ^ ε * Real.log t) d t := by
      obtain ⟨d, h2, h3⟩ := hd t ht
      exact ⟨_, by linarith [mul_comm (A * R ^ ε) t⁻¹], h2.sub ((Real.hasDerivAt_log (hr0.trans_le ht.1).ne').const_mul (A * R ^ ε))⟩
    have hanti : AntitoneOn (fun t => φ t - A * R ^ ε * Real.log t) (Set.Icc r R) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc r R) (fun t ht => ?_) (fun t ht => ?_) fun t ht => ?_
      · obtain ⟨d, -, h⟩ := hd2 t ht
        exact h.continuousAt.continuousWithinAt
      · obtain ⟨d, -, h⟩ := hd2 t (interior_subset ht)
        exact h.differentiableAt.differentiableWithinAt
      · obtain ⟨d, h0, h⟩ := hd2 t (interior_subset ht)
        rwa [h.deriv]
    have h4 := hanti ⟨le_rfl, hrR⟩ ⟨hrR, le_rfl⟩ hrR
    have h5 : φ r ≤ bubbleSum ε g lam r := (hsum ⟨le_rfl, hrR⟩).sum_le_tsum S fun x _ => sq_nonneg _
    have h6 : φ R - A * R ^ ε * Real.log R ≤ φ r - A * R ^ ε * Real.log r := h4
    rw [Real.log_div hR0.ne' hr0.ne', mul_sub]
    change φ R ≤ _
    linarith
  have h7 : bubbleSum ε g lam R ≤ bubbleSum ε g lam r + A * R ^ ε * Real.log (R / r) := (hsum ⟨hrR, le_rfl⟩).tsum_le_of_sum_le hS
  unfold bubble
  linarith

/-- (e.flow.slow), line 2176. -/
theorem exists_slow (j : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ {θ r₀ ε : ℝ} {g : ℝ≥0∞} {lam R₁ : ℝ}, θ ≤ 1 → 1 ≤ r₀ → InRange θ r₀ ε g lam R₁ → ∀ r R : ℝ, r₀ ≤ r → r ≤ R → R ≤ R₁ →
    runningCoupling ε g lam r ^ j ≤ C * (R / r) ^ (1 / 8 : ℝ) * runningCoupling ε g lam R ^ j := by
  obtain ⟨A, hA, hgrow⟩ := exists_bubble_growth
  obtain ⟨C, hC, hlog⟩ := exists_log_pow_le (show (0 : ℝ) ≤ 48 by norm_num) (show 0 ≤ 24 * A by positivity) j
  refine ⟨C, hC, fun {θ r₀ ε g lam R₁} hθ h1 hh r R hr hrR hR => ?_⟩
  have hp := hh.param
  have hr0 : 0 < r := one_pos.trans_le (h1.trans hr)
  have hR0 : 0 < R := hr0.trans_le hrR
  have hB {t : ℝ} (ht : 0 < t) (hm : t ∈ Set.Icc r₀ R₁) :=
    (couplingBubble ε hp.1 (hp.2.1.trans (by norm_num)) g hp.2.2.1 lam (fun hg => neg_pos.1 (hp.2.2.2 hg)) t ht (hh.strip t hm).1).2.2.2
  have hmr : r ∈ Set.Icc r₀ R₁ := ⟨hr, hrR.trans hR⟩
  have hmR : R ∈ Set.Icc r₀ R₁ := ⟨hr.trans hrR, hR⟩
  have hgr : 0 < runningCoupling ε g lam r := (runningEquations ε g lam r hp hr0 (hh.strip r hmr).1).1.coupling_pos
  have hgR : 0 < runningCoupling ε g lam R := (runningEquations ε g lam R hp hR0 (hh.strip R hmR).1).1.coupling_pos
  have hgr1 : runningCoupling ε g lam r ≤ 1 := (hh.small r hmr).trans hθ
  have h2 := (hB hr0 hmr).2
  have h3 := (hB hR0 hmR).1
  have h4 := hgrow h1 hh r R hr hrR hR
  set a := runningCoupling ε g lam r
  set b := runningCoupling ε g lam R
  set L := Real.log (R / r)
  have hx : 1 ≤ R / r := (one_le_div hr0).2 hrR
  have hL : 0 ≤ L := Real.log_nonneg hx
  have hu : 0 < R ^ (-ε) := Real.rpow_pos_of_pos hR0 _
  have hur : R ^ (-ε) ≤ r ^ (-ε) := Real.rpow_le_rpow_of_nonpos hr0 hrR (neg_nonpos.2 hp.1)
  have huu : R ^ (-ε) * R ^ ε = 1 := by rw [← Real.rpow_add hR0, neg_add_cancel, Real.rpow_zero]
  have hBr : 0 ≤ bubble ε g lam r := by
    by_contra! h
    have h5 := (hB hr0 hmr).1
    have h6 : r ^ (-ε) * a * bubble ε g lam r ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (Real.rpow_nonneg hr0.le _) hgr.le) h.le
    linarith
  have h7 : R ^ (-ε) * b * bubble ε g lam R ≤ b * (R ^ (-ε) * bubble ε g lam r + A * L) := by
    calc _ ≤ R ^ (-ε) * b * (bubble ε g lam r + A * R ^ ε * L) := mul_le_mul_of_nonneg_left h4 (mul_pos hu hgR).le
      _ = b * (R ^ (-ε) * bubble ε g lam r + A * (R ^ (-ε) * R ^ ε) * L) := by ring
      _ = _ := by rw [huu, mul_one]
  have h8 : a * (R ^ (-ε) * bubble ε g lam r) ≤ 2 := by
    calc _ ≤ a * (r ^ (-ε) * bubble ε g lam r) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hur hBr) hgr.le
      _ = r ^ (-ε) * a * bubble ε g lam r := by ring
      _ ≤ 2 := h2
  have h9 : a ≤ (48 + 24 * A * L) * b := by
    have h10 : 1 / 24 ≤ b * (R ^ (-ε) * bubble ε g lam r + A * L) := h3.trans h7
    have h11 := mul_le_mul_of_nonneg_left h10 hgr.le
    have h12 : a * (A * L) ≤ A * L := mul_le_of_le_one_left (mul_nonneg hA.le hL) hgr1
    have h13 : a * (b * (R ^ (-ε) * bubble ε g lam r + A * L)) ≤ b * (2 + A * L) := by
      calc _ = b * (a * (R ^ (-ε) * bubble ε g lam r) + a * (A * L)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add h8 h12) hgR.le
    linarith
  calc a ^ j ≤ ((48 + 24 * A * L) * b) ^ j := pow_le_pow_left₀ hgr.le h9 j
    _ = (48 + 24 * A * L) ^ j * b ^ j := mul_pow _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right (hlog _ hx) (pow_nonneg hgR.le j)

end Phi44Eps.Proofs.Present
