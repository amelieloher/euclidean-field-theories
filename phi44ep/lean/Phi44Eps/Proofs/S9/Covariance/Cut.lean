module

public import Phi44Eps.Proofs.S9.Covariance.Quadratic
import Phi44Eps.Proofs.S5.GrowingSource.LocalFunctions
import Phi44Eps.Proofs.S5.GrowingSource.Main
import Phi44Eps.Proofs.S9.Derivatives.Local
import Phi44Eps.Proofs.S9.LogZ.Cumulants
import Phi44Eps.Proofs.S9.LogZ.Jet
import Mathlib.Analysis.Calculus.MeanValue

/-!
# The covariance when the distant part of the source is removed

Paper `paper/phi44eps.tex`, lines 2919–2936, (e.src.covcut). Let `h'` be the restriction of `h` to the ball of radius `s R` around `x`. For a set `S` of sites in this ball and `q = β 1_S` the function
`u(t) = m_R(h+tq)(x) - m_R(h'+tq)(x)` is small, since the source changes only far from `x`, and `u''` is bounded by Lemma 5.6. So `u'(0) = β ∑_{y ∈ S} (G_R(h) - G_R(h'))(x,y)` is small. The sets on which the difference
is positive or negative are treated separately, so `q ≥ 0`. The bound is a negative power of `s`, of any degree.
-/

public section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.SourceCov

open Derivatives

variable {c C ε : ℝ} {g : ℝ≥0∞} {lam R : ℝ}

/-- The restriction of `h` to the ball of radius `ρ` around the site `x`. -/
noncomputable def nearPart (x : Site) (ρ : ℝ) (h : Field) : Field := fun z => if ‖siteToSpace z - siteToSpace x‖ ≤ ρ then h z else 0

theorem nearPart_eq {x : Site} {ρ : ℝ} (h : Field) {z : Site} (hz : ‖siteToSpace z - siteToSpace x‖ ≤ ρ) : nearPart x ρ h z = h z := ite_eq_left hz

theorem nearPart_eq_zero {x : Site} {ρ : ℝ} (h : Field) {z : Site} (hz : ρ < ‖siteToSpace z - siteToSpace x‖) : nearPart x ρ h z = 0 := ite_eq_right (not_le.2 hz)

theorem abs_nearPart_le (x : Site) (ρ : ℝ) (h : Field) (z : Site) : |nearPart x ρ h z| ≤ |h z| := by
  unfold nearPart
  split_ifs
  · rfl
  · rw [abs_zero]
    exact abs_nonneg _

theorem isSource_nearPart {h : Field} (hh : IsSource h) (x : Site) (ρ : ℝ) : IsSource (nearPart x ρ h) := by
  obtain ⟨a, ha⟩ := hh
  exact ⟨a, fun z => (abs_nearPart_le x ρ h z).trans (ha z)⟩

/-- The sum of a part of a row of `G_R`. -/
theorem row_le (H : Decaying c C ε g lam R) (hc : 0 < c) (x : Site) (F : Finset Site) : ∑ y ∈ F, pairMoment (cutLaw ε g lam R 0) x y ≤ C * R ^ alphaExp ε :=
  (sum_le_sum fun y _ => le_mul_of_one_le_left (H.pairMoment_nonneg x y)
    (Real.one_le_exp (div_nonneg (mul_nonneg hc.le (norm_nonneg _)) H.pos.le))).trans (H.sum_shift_le x F)

/-- If `|f| ≤ M₀` and `|f''| ≤ M₂` on the line, then `|f'(0)| ≤ 2 M₀/s + M₂ s` for every `s > 0`. -/
private theorem abs_deriv_le {f f' f'' : ℝ → ℝ} (h1 : ∀ t, HasDerivAt f (f' t) t) (h2 : ∀ t, HasDerivAt f' (f'' t) t) {M₀ M₂ s : ℝ} (hs : 0 < s)
    (hM₀ : ∀ t, |f t| ≤ M₀) (hM₂ : ∀ t, |f'' t| ≤ M₂) : |f' 0| ≤ 2 * M₀ / s + M₂ * s := by
  obtain ⟨t, ht, h3⟩ := exists_hasDerivAt_eq_slope f f' hs (fun t _ => (h1 t).continuousAt.continuousWithinAt) fun t _ => h1 t
  have h4 : |f' t| ≤ 2 * M₀ / s := by
    rw [h3, sub_zero, abs_div, abs_of_pos hs]
    refine div_le_div_of_nonneg_right ?_ hs.le
    have := abs_sub (f s) (f 0)
    linarith [hM₀ s, hM₀ 0]
  have h5 : |f' t - f' 0| ≤ M₂ * |t - 0| := by
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := f') (f' := f'') (s := Set.univ) (C := M₂) (fun x _ => (h2 x).hasDerivWithinAt) (fun x _ => hM₂ x)
      convex_univ (Set.mem_univ 0) (Set.mem_univ t)
    simpa only [Real.norm_eq_abs] using this
  have h6 : M₂ * |t - 0| ≤ M₂ * s := by
    refine mul_le_mul_of_nonneg_left ?_ ((abs_nonneg _).trans (hM₂ 0))
    rw [sub_zero, abs_of_pos ht.1]
    exact ht.2.le
  have h7 : |f' 0| ≤ |f' t| + |f' t - f' 0| := by
    have := abs_sub_abs_le_abs_sub (f' 0) (f' t)
    rw [abs_sub_comm (f' 0)] at this
    linarith
  linarith

/-- Lemma 5.6 for the law `E_{R,h}`. -/
private theorem thirdBound (H : Decaying c C ε g lam R) {h : Field} (hh : IsSource h) : ThirdCumulantBound (cutLaw ε g lam R h) (cutLaw ε g lam R 0) := by
  have key := arbitraryFieldLattice ε H.eps5 g lam (ENNReal.ofReal R) h H.param (ENNReal.ofReal_pos.2 H.pos) (LogZ.admissible_of_isSource hh H.chi H.pos)
  simp only [cutLawTop_ofReal ε g lam H.pos] at key
  exact key.2.2.2.2.2.2.2

/-- The multiple `β 1_S` of the indicator function of a finite set. -/
private noncomputable def flat (S : Finset Site) (β : ℝ) : Field := fun y => if y ∈ S then β else 0

private theorem flat_finite (S : Finset Site) (β : ℝ) : (flat S β).support.Finite := S.finite_toSet.subset fun y hy => by
  by_contra h
  exact hy (ite_eq_right h)

private theorem single_finite (x : Site) : (Pi.single x 1 : Field).support.Finite := (Set.finite_singleton x).subset Pi.support_single_subset

private theorem flat_sum {S T : Finset Site} (hST : S ⊆ T) (β : ℝ) (F : Site → ℝ) : ∑ y ∈ T, flat S β y * F y = β * ∑ y ∈ S, F y := by
  rw [mul_sum, ← sum_subset hST fun y _ hy => by rw [flat, ite_eq_right hy, zero_mul]]
  exact sum_congr rfl fun y hy => by rw [flat, ite_eq_left hy]

private theorem flat_zero {S : Finset Site} (β : ℝ) {y : Site} (hy : y ∉ S) : flat S β y = 0 := ite_eq_right hy

private theorem flat_nonneg (S : Finset Site) {β : ℝ} (hβ : 0 ≤ β) (y : Site) : 0 ≤ flat S β y := by
  unfold flat
  split_ifs
  · exact hβ
  · rfl

private theorem single_nonneg (x y : Site) : 0 ≤ (Pi.single x 1 : Field) y := by
  rcases eq_or_ne y x with rfl | hy
  · rw [Pi.single_eq_same]
    exact zero_le_one
  · rw [Pi.single_eq_of_ne hy]

/-- The third cumulant of `φ(x)`, `⟨q,φ⟩`, `⟨q,φ⟩` at every source, for `q = β 1_S`. -/
private theorem third_le (H : Decaying c C ε g lam R) (hc : 0 < c) {h : Field} (hh : IsSource h) (x : Site) {β A : ℝ} (hβ : 0 ≤ β) {S : Finset Site}
    (hS : β ^ 2 * (#S * (C * R ^ alphaExp ε)) ≤ A) :
    |logZDeriv (cutLaw ε g lam R h) ![Pi.single x 1, flat S β, flat S β]| ≤ 4 * Real.exp (2 * A) * β * (C * R ^ alphaExp ε) := by
  classical
  have hP : 0 ≤ C * R ^ alphaExp ε := mul_nonneg H.const_nonneg (Real.rpow_nonneg H.pos.le _)
  generalize hB : C * R ^ alphaExp ε = B at hS hP ⊢
  have hrow (w : Site) : ∑ y ∈ S, pairMoment (cutLaw ε g lam R 0) w y ≤ B := (row_le H hc w S).trans_eq hB
  have hq0 := flat_nonneg S hβ
  have hq1 (y : Site) (hy : y ∉ insert x S) : flat S β y = 0 := flat_zero β fun h => hy (mem_insert_of_mem h)
  have hx1 (y : Site) (hy : y ∉ insert x S) : (Pi.single x 1 : Field) y = 0 := Pi.single_eq_of_ne (fun h => hy (mem_insert.2 (Or.inl h))) _
  have hsum (F : Site → ℝ) := flat_sum (subset_insert x S) β F
  have hfin := flat_finite S β
  generalize flat S β = q at *
  have hG := H.pairMoment_nonneg
  have key := thirdBound H hh (insert x S) q q (Pi.single x 1) hq0 hq0 (single_nonneg x)
  have e1 : logZDeriv (cutLaw ε g lam R h) ![Pi.single x 1, q, q] =
      jointCumulant (cutLaw ε g lam R h) ![linearSum (insert x S) q, linearSum (insert x S) q, linearSum (insert x S) (Pi.single x 1)] := by
    have h1 := H.symm (l := 3) (by norm_num) hh (q := ![Pi.single x 1, q, q]) (fun i => by
      fin_cases i
      · exact single_finite x
      · exact hfin
      · exact hfin) (Equiv.swap 0 2)
    rw [← h1, logZDeriv]
    refine congrArg (jointCumulant _) (funext fun i => funext fun φ => ?_)
    have h2 := LogZ.fieldPairing_eq_linearSum hq1 φ
    have h3 := LogZ.fieldPairing_eq_linearSum hx1 φ
    fin_cases i
    · exact h2
    · exact h2
    · exact h3
  generalize pairMoment (cutLaw ε g lam R 0) = G at *
  have e2 (w : Site) : ∑ y ∈ insert x S, (q w + q w) * G w y * (q y + q y) = 4 * β * (q w * ∑ y ∈ S, G w y) := by
    calc _ = 4 * q w * ∑ y ∈ insert x S, q y * G w y := by rw [mul_sum]; exact sum_congr rfl fun y _ => by ring
      _ = _ := by rw [hsum]; ring
  have h2 : ∑ w ∈ insert x S, ∑ y ∈ insert x S, (q w + q w) * G w y * (q y + q y) ≤ 4 * A := by
    simp only [e2]
    rw [← mul_sum, hsum]
    have h3 : ∑ w ∈ S, ∑ y ∈ S, G w y ≤ #S * B := (sum_le_sum fun w _ => hrow w).trans_eq (by rw [sum_const, nsmul_eq_mul])
    calc _ ≤ 4 * β * (β * (#S * B)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hβ) (mul_nonneg four_pos.le hβ)
      _ = 4 * (β ^ 2 * (#S * B)) := by ring
      _ ≤ _ := by linarith
  have h4 : ∑ w ∈ insert x S, ∑ y ∈ insert x S, (Pi.single x 1 : Field) w * G w y * (q y + q y) ≤ 2 * β * B := by
    rw [sum_eq_single x (fun w _ hw => sum_eq_zero fun y _ => by simp [hw]) fun h => absurd (mem_insert_self x S) h]
    calc _ = 2 * ∑ y ∈ insert x S, q y * G x y := by rw [mul_sum]; exact sum_congr rfl fun y _ => by rw [Pi.single_eq_same]; ring
      _ = 2 * β * ∑ y ∈ S, G x y := by rw [hsum]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hrow x) (mul_nonneg two_pos.le hβ)
  have h5 : 0 ≤ ∑ w ∈ insert x S, ∑ y ∈ insert x S, (Pi.single x 1 : Field) w * G w y * (q y + q y) :=
    sum_nonneg fun w _ => sum_nonneg fun y _ => mul_nonneg (mul_nonneg (single_nonneg x w) (hG w y)) (add_nonneg (hq0 y) (hq0 y))
  rw [e1]
  refine key.trans ?_
  calc _ ≤ 2 * Real.exp (2 * A) * (2 * β * B) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) two_pos.le) h4 h5 (by positivity)
    _ = _ := by ring

/-- The derivative of the mean of `φ(x)` in the direction `β 1_S`. -/
private theorem second_eq {μ : Measure Field} (hμ : HasExpMoments μ) (x : Site) (S : Finset Site) (β : ℝ) :
    logZDeriv μ ![Pi.single x 1, flat S β] = β * ∑ y ∈ S, fieldCov μ x y := by
  classical
  have := hμ.1
  have hx := (GrowingSource.isLocal_apply x).memLp hμ
  have e : (fun φ : Field => fieldPairing (flat S β) φ) = fun φ => ∑ y ∈ S, β * φ y := by
    funext φ
    rw [LogZ.fieldPairing_eq_linearSum (s := S) fun y hy => flat_zero β hy, linearSum, flat_sum subset_rfl, mul_sum]
  have h1 : MemLp (fun φ : Field => ∑ y ∈ S, β * φ y) 2 μ := memLp_finsetSum S fun y _ => ((GrowingSource.isLocal_apply y).memLp hμ).const_mul β
  have h2 : logZDeriv μ ![Pi.single x 1, flat S β] = cov[fun φ : Field => φ x, fun φ => ∑ y ∈ S, β * φ y; μ] := by
    rw [logZDeriv, jointCumulant_fin_two, covariance_eq_sub hx h1]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, LogZ.fieldPairing_single]
    simp only [congrFun e]
    rfl
  rw [h2, covariance_fun_sum_right' (fun y _ => ((GrowingSource.isLocal_apply y).memLp hμ).const_mul β) hx, mul_sum]
  exact sum_congr rfl fun y _ => covariance_const_mul_right β

/-- The mean of `φ(x)` changes little if the source is changed far from `x`. -/
private theorem mean_diff_le (H : Decaying c C ε g lam R) {m : ℕ} {P : ℝ} (hP : 0 ≤ P) (x : Site)
    (hrow : (Summable fun y => wt R x y ^ (m + 1) * pairMoment (cutLaw ε g lam R 0) x y) ∧ ∑' y, wt R x y ^ (m + 1) * pairMoment (cutLaw ε g lam R 0) x y ≤ P * R ^ alphaExp ε)
    {h h' : Field} (hh : IsSource h) (hh' : IsSource h') {a : ℝ} (ha : 0 ≤ a) (hdiff : ∀ z, |h z - h' z| ≤ a * wt R x z ^ (m + 1)) :
    |logZDeriv (cutLaw ε g lam R h) ![Pi.single x 1] - logZDeriv (cutLaw ε g lam R h') ![Pi.single x 1]| ≤ a * (P * R ^ alphaExp ε) := by
  have hR := H.pos
  have e (μ : Measure Field) : logZDeriv μ ![Pi.single x 1] = ∫ φ, φ x ∂μ := by
    rw [logZDeriv, jointCumulant_fin_one]
    simp only [Matrix.cons_val_zero, LogZ.fieldPairing_single]
  have key := (sourceInfluence.2 ε H.eps5 g lam (ENNReal.ofReal R) h h' H.param (ENNReal.ofReal_pos.2 H.pos) (LogZ.admissible_of_isSource hh H.chi H.pos)
    (LogZ.admissible_of_isSource hh' H.chi H.pos) {x} (fun φ => φ x) (fun _ => 1) fun φ φ' => by simp).2.2
  simp only [cutLawTop_ofReal ε g lam H.pos, sum_singleton, ENNReal.ofReal_one, one_mul] at key
  rw [e, e]
  refine (ENNReal.ofReal_le_ofReal_iff (mul_nonneg ha (mul_nonneg hP (Real.rpow_nonneg hR.le _)))).1 (key.trans ?_)
  have h0 (y : Site) : 0 ≤ a * (wt R x y ^ (m + 1) * pairMoment (cutLaw ε g lam R 0) x y) :=
    mul_nonneg ha (mul_nonneg (pow_nonneg (wt_pos hR x y).le _) (H.pairMoment_nonneg x y))
  calc _ ≤ ∑' z, ENNReal.ofReal (a * (wt R x z ^ (m + 1) * pairMoment (cutLaw ε g lam R 0) x z)) := ENNReal.tsum_le_tsum fun z => by
        rw [← ENNReal.ofReal_mul (H.pairMoment_nonneg x z)]
        refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left (hdiff z) (H.pairMoment_nonneg x z)).trans_eq (by ring))
    _ = ENNReal.ofReal (∑' z, a * (wt R x z ^ (m + 1) * pairMoment (cutLaw ε g lam R 0) x z)) := (ENNReal.ofReal_tsum_of_nonneg h0 (hrow.1.mul_left a)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left hrow.2 ha)

private theorem snoc_one (p q : Field) : Fin.snoc (α := fun _ => Field) ![p] q = ![p, q] := by
  funext i
  fin_cases i <;> rfl

private theorem snoc_two (p q r : Field) : Fin.snoc (α := fun _ => Field) ![p, q] r = ![p, q, r] := by
  funext i
  fin_cases i <;> rfl

/-- The change of a sum of covariances over a set of sites. -/
private theorem exists_signed (hc : 0 < c) (C : ℝ) (p : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ {ε : ℝ} {g : ℝ≥0∞} {lam R : ℝ}, Decaying c C ε g lam R → ∀ h, IsSource h →
    ∀ (x : Site) (s a : ℝ), 1 ≤ s → 0 ≤ a → a ≤ s ^ 4 → (∀ z, |h z| ≤ a * probeSize ε R * wt R x z) → ∀ S : Finset Site, (∀ y ∈ S, ‖siteToSpace y - siteToSpace x‖ ≤ s * R) →
      |∑ y ∈ S, (fieldCov (cutLaw ε g lam R h) x y - fieldCov (cutLaw ε g lam R (nearPart x (s * R) h)) x y)| * s ^ p ≤ K * R ^ alphaExp ε := by
  obtain ⟨P, hP, hrow⟩ := exists_row_sum hc C (2 * p + 6 + 1)
  refine ⟨2 * P + 8 * Real.exp (54 * C) * |C|, by positivity, fun {ε g lam R} H h hh x s a hs ha has hha S hS => ?_⟩
  have hR := H.pos
  have hν := probeSize_pos (ε := ε) hR
  have hC := H.const_nonneg
  rw [abs_of_nonneg hC]
  have hs0 : 0 < s := by linarith
  have hP0 : 0 < R ^ alphaExp ε := Real.rpow_pos_of_pos hR _
  have hν2 := probeSize_sq (ε := ε) hR
  obtain ⟨u, hu⟩ : ∃ u, u = s⁻¹ := ⟨_, rfl⟩
  have hu0 : 0 < u := hu ▸ inv_pos.2 hs0
  have hu1 : u ≤ 1 := hu ▸ inv_le_one_of_one_le₀ hs
  have hsu : s * u = 1 := hu ▸ mul_inv_cancel₀ hs0.ne'
  set h' := nearPart x (s * R) h with hh'
  have hhs' : IsSource h' := isSource_nearPart hh _ _
  have hcard := card_le_of_ball (one_le_mul_of_one_le_of_one_le hs H.one_le) (siteToSpace x) S hS
  -- the sources differ only far from `x`
  have hdiff (z : Site) : |h z - h' z| ≤ a * probeSize ε R * u ^ (2 * p + 6) * wt R x z ^ (2 * p + 6 + 1) := by
    have hw := wt_pos hR x z
    by_cases hz : ‖siteToSpace z - siteToSpace x‖ ≤ s * R
    · rw [hh', nearPart_eq h hz, sub_self, abs_zero]
      positivity
    · rw [hh', nearPart_eq_zero h (not_le.1 hz), sub_zero]
      have h1 : s ≤ wt R x z := by
        rw [wt_eq]
        have := (le_div_iff₀ hR).2 (not_le.1 hz).le
        linarith
      have h2 : 1 ≤ (u * wt R x z) ^ (2 * p + 6) := one_le_pow₀ (by rw [← hsu, mul_comm s]; exact mul_le_mul_of_nonneg_left h1 hu0.le)
      calc _ ≤ a * probeSize ε R * wt R x z := hha z
        _ ≤ a * probeSize ε R * wt R x z * (u * wt R x z) ^ (2 * p + 6) := le_mul_of_one_le_right (by positivity) h2
        _ = _ := by rw [mul_pow]; ring
  have hβ0 : 0 < probeSize ε R * u ^ 2 := by positivity
  have hβS : (probeSize ε R * u ^ 2) ^ 2 * (#S * (C * R ^ alphaExp ε)) ≤ 27 * C := by
    calc _ ≤ (probeSize ε R * u ^ 2) ^ 2 * (27 * (s * R) ^ 3 * (C * R ^ alphaExp ε)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard (by positivity)) (by positivity)
      _ = 27 * C * (probeSize ε R ^ 2 * (R ^ 3 * R ^ alphaExp ε)) * (s * u) ^ 3 * u := by ring
      _ = 27 * C * u := by rw [hν2, hsu]; ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hu1
  obtain ⟨β, hβ⟩ : ∃ β, β = probeSize ε R * u ^ 2 := ⟨_, rfl⟩
  rw [← hβ] at hβ0 hβS
  have hq := flat_finite S β
  have hδ (i : Fin 1) : ((![Pi.single x 1] : Fin 1 → Field) i).support.Finite := by
    fin_cases i
    exact single_finite x
  have hδ2 (i : Fin 2) : ((![Pi.single x 1, flat S β] : Fin 2 → Field) i).support.Finite := by
    fin_cases i
    · exact single_finite x
    · exact hq
  have d1 {k : Field} (hk : IsSource k) (t : ℝ) := H.hasDerivAt_line le_rfl hk hδ hq t
  have d2 {k : Field} (hk : IsSource k) (t : ℝ) := H.hasDerivAt_line one_le_two hk hδ2 hq t
  simp only [snoc_one] at d1
  simp only [snoc_two] at d2
  have hτ : 0 < u ^ p := pow_pos hu0 p
  have key := abs_deriv_le (fun t => (d1 hh t).sub (d1 hhs' t)) (fun t => (d2 hh t).sub (d2 hhs' t)) hτ
    (M₀ := a * probeSize ε R * u ^ (2 * p + 6) * (P * R ^ alphaExp ε)) (M₂ := 8 * Real.exp (2 * (27 * C)) * β * (C * R ^ alphaExp ε))
    (fun t => mean_diff_le H hP x (hrow H x) (isSource_line hh hq t) (isSource_line hhs' hq t) (by positivity) fun z => by
      simp only [Pi.add_apply, add_sub_add_right_eq_sub]
      exact hdiff z)
    fun t => by
      have h1 := third_le H hc (isSource_line hh hq t) x hβ0.le hβS
      have h2 := third_le H hc (isSource_line hhs' hq t) x hβ0.le hβS
      refine (abs_sub _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
  simp only [zero_smul, add_zero, second_eq (H.facts hh).2.1, second_eq (H.facts hhs').2.1] at key
  rw [← mul_sub, ← sum_sub_distrib, abs_mul, abs_of_pos hβ0] at key
  generalize |∑ y ∈ S, (fieldCov (cutLaw ε g lam R h) x y - fieldCov (cutLaw ε g lam R h') x y)| = Y at key ⊢
  -- division by `β`
  have h54 : 2 * (27 * C) = 54 * C := by ring
  rw [h54] at key
  generalize Real.exp (54 * C) = E at key ⊢
  generalize R ^ alphaExp ε = Q at *
  generalize probeSize ε R = ν at *
  have hdiv : 2 * (a * ν * u ^ (2 * p + 6) * (P * Q)) / u ^ p = 2 * (a * ν * u ^ (p + 6) * (P * Q)) := by
    rw [div_eq_iff hτ.ne']
    ring
  rw [hdiv, hβ] at key
  have h1 : a * u ^ 4 ≤ 1 := by
    calc _ ≤ s ^ 4 * u ^ 4 := mul_le_mul_of_nonneg_right has (by positivity)
      _ = 1 := by rw [← mul_pow, hsu, one_pow]
  refine le_of_mul_le_mul_left ?_ hν
  have h2 := mul_le_mul_of_nonneg_right key (show 0 ≤ s ^ (p + 2) by positivity)
  calc ν * (Y * s ^ p) = ν * (Y * s ^ p) * (s * u) ^ 2 := by rw [hsu, one_pow, mul_one]
    _ = ν * u ^ 2 * Y * s ^ (p + 2) := by ring
    _ ≤ (2 * (a * ν * u ^ (p + 6) * (P * Q)) + 8 * E * (ν * u ^ 2) * (C * Q) * u ^ p) * s ^ (p + 2) := h2
    _ = 2 * P * Q * ν * (a * u ^ 4) * (s * u) ^ (p + 2) + 8 * E * C * Q * ν * (s * u) ^ (p + 2) := by ring
    _ ≤ 2 * P * Q * ν * 1 * 1 + 8 * E * C * Q * ν * 1 := by
        rw [hsu, one_pow]
        gcongr
    _ = _ := by ring

/-- **(e.src.covcut)** with a polynomial weight (lines 2919–2936). -/
theorem exists_cov_cut (hc : 0 < c) (C : ℝ) (k : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ {ε : ℝ} {g : ℝ≥0∞} {lam R : ℝ}, Decaying c C ε g lam R → ∀ h, IsSource h →
    ∀ (x : Site) (s a : ℝ), 1 ≤ s → 0 ≤ a → a ≤ s ^ 4 → (∀ z, |h z| ≤ a * probeSize ε R * wt R x z) → ∀ F : Finset Site, (∀ y ∈ F, ‖siteToSpace y - siteToSpace x‖ ≤ s * R) →
      (∑ y ∈ F, wt R x y ^ k * |fieldCov (cutLaw ε g lam R h) x y - fieldCov (cutLaw ε g lam R (nearPart x (s * R) h)) x y|) * s ^ 64 ≤ K * R ^ alphaExp ε := by
  classical
  obtain ⟨K, hK, key⟩ := exists_signed hc C (k + 64)
  refine ⟨2 ^ k * (2 * K), by positivity, fun {ε g lam R} H h hh x s a hs ha has hha F hF => ?_⟩
  have hR := H.pos
  have hs0 : 0 < s := by linarith
  have hsig (S : Finset Site) (hS : S ⊆ F) := key H h hh x s a hs ha has hha S fun y hy => hF y (hS hy)
  generalize fieldCov (cutLaw ε g lam R (nearPart x (s * R) h)) x = v at *
  generalize fieldCov (cutLaw ε g lam R h) x = w at *
  have h1 : ∑ y ∈ F, |w y - v y| ≤ |∑ y ∈ F with 0 ≤ w y - v y, (w y - v y)| + |∑ y ∈ F with ¬0 ≤ w y - v y, (w y - v y)| := by
    rw [← sum_filter_add_sum_filter_not F fun y => 0 ≤ w y - v y]
    refine add_le_add ((sum_congr rfl fun y hy => abs_of_nonneg (mem_filter.1 hy).2).trans_le (le_abs_self _)) ?_
    rw [sum_congr rfl fun y hy => abs_of_neg (not_le.1 (mem_filter.1 hy).2), sum_neg_distrib]
    exact neg_le_abs _
  have h2 (y : Site) (hy : y ∈ F) : wt R x y ^ k ≤ (2 * s) ^ k := by
    refine pow_le_pow_left₀ (wt_pos hR x y).le ?_ k
    rw [wt_eq]
    have := (div_le_iff₀ hR).2 (hF y hy)
    linarith
  calc _ ≤ (∑ y ∈ F, (2 * s) ^ k * |w y - v y|) * s ^ 64 :=
        mul_le_mul_of_nonneg_right (sum_le_sum fun y hy => mul_le_mul_of_nonneg_right (h2 y hy) (abs_nonneg _)) (by positivity)
    _ = 2 ^ k * ((∑ y ∈ F, |w y - v y|) * s ^ (k + 64)) := by rw [← mul_sum, mul_pow, pow_add]; ring
    _ ≤ 2 ^ k * ((|∑ y ∈ F with 0 ≤ w y - v y, (w y - v y)| + |∑ y ∈ F with ¬0 ≤ w y - v y, (w y - v y)|) * s ^ (k + 64)) := by gcongr
    _ ≤ 2 ^ k * (K * R ^ alphaExp ε + K * R ^ alphaExp ε) := by
        rw [add_mul]
        exact mul_le_mul_of_nonneg_left (add_le_add (hsig _ (filter_subset _ _)) (hsig _ (filter_subset _ _))) (by positivity)
    _ = _ := by ring

end Phi44Eps.Proofs.SourceCov
