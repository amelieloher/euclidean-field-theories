module

public import Phi44Eps.Statements.S1112.ScalingFacts
import Phi44Eps.Proofs.S10.LocalLimit.Green
import Phi44Eps.Proofs.S10.LocalLimit.Positive
import Phi44Eps.Proofs.S1112.Point.Continuum
import Phi44Eps.Proofs.S1112.Point.Late
import Phi44Eps.Proofs.S1112.Point.LatticeSum
import Phi44Eps.Proofs.S1112.Point.Symmetry

/-!
# The rate at one point

Paper `paper/phi44eps.tex`, (e.thm.Dpoint), lines 316 and 4163; proof, lines 4161–4209. With the reproducing test functions `q` and `q' = q(· - x̂)`, `x̂ = x/R`, `R = |x|`:

* `E[Φ_R(q)Φ_R(q')]` is `R^{3-α} G_∞(x)` up to `averageBound` (`LatticeSum`, `Lattice`);
* `E[Φ(q)Φ(q')]` is `𝒜(ε)𝒢(x̂)` up to `averageBound` (`Continuum`, with Lemma 11.3);
* the two differ by at most `C (1+n)¹⁰ 𝓔_R`, by the second part of Proposition 11.5 (`point_near`).
-/

public section

open MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs

namespace PointRate

private theorem isCc_of_cube {f : Space → ℝ} (hf : Continuous f) (h : SupportedInCube 2 f) : IsCc f := by
  refine ⟨hf, HasCompactSupport.intro (isCompact_closedBall (0 : Space) 4) fun y hy => h y ?_⟩
  by_contra hc
  have h1 (k : Fin 3) : ‖y k‖ ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (not_lt.1 fun hk => hc ⟨k, hk⟩) 2
  have h2 : 4 < ‖y‖ := by simpa using hy
  have h3 : ‖y‖ ^ 2 ≤ 12 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    linarith [h1 0, h1 1, h1 2]
  nlinarith

private theorem supported_test {C : ℝ} {n : ℕ} (hw : IsWeight C n) : SupportedInCube 2 (test n) := fun _ ⟨k, hk⟩ => test_eq_zero hw ⟨k, by linarith⟩

private theorem supported_shift {C : ℝ} {n : ℕ} (hw : IsWeight C n) {e : Space} (he : ‖e‖ = 1) : SupportedInCube 2 fun y => test n (y - e) := fun y ⟨k, hk⟩ => by
  refine test_eq_zero hw ⟨k, ?_⟩
  have h1 : |e k| ≤ 1 := he ▸ PiLp.norm_apply_le e k
  have h2 := abs_sub_abs_le_abs_sub (y k) (e k)
  rw [PiLp.sub_apply]
  linarith

/-- The constant in front of `(1+n)¹⁰ 𝓔_R`. -/
private noncomputable def pointConst (C M M' K : ℝ) : ℝ := 6 * 165 * 4 ^ 6 * C ^ 7 * (M + M') + |K| * (11664 * C ^ 3) ^ 2

private theorem averageBound_le {C M δ : ℝ} {n : ℕ} (hC : 1 ≤ C) (hM : 0 ≤ M) (hδ : 0 ≤ δ) : averageBound C n M δ ≤ 6 * 165 * 4 ^ 6 * C ^ 7 * M * ((1 + n) ^ 10 * δ) := by
  have h : (1 + n : ℝ) ^ 8 ≤ (1 + n) ^ 10 := pow_le_pow_right₀ (by linarith [n.cast_nonneg (α := ℝ)]) (by norm_num)
  calc averageBound C n M δ = 6 * 165 * 4 ^ 6 * C ^ 7 * M * ((1 + n) ^ 8 * δ) := by unfold averageBound; push_cast; ring
    _ ≤ _ := by gcongr

/-- The three bounds together (lines 4170–4206), for a site with `0 ≤ x_k ≤ x_1`. -/
private theorem point_near {ε A δ R C M M' K : ℝ} {g : ℝ≥0∞} {n : ℕ} {x : Site} (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hg : 0 < g) (hw : IsWeight C n) (hR : 1 ≤ R) (hM : 0 ≤ M) (hM' : 0 ≤ M')
    (hA0 : 0 ≤ A) (hA1 : A ≤ 1) (hn : (1 / 2) ^ n ≤ δ) (hRδ : R⁻¹ ≤ δ) (hx : siteNorm x = R) (h0 : ∀ k, 0 ≤ x k) (h1 : ∀ k, x k ≤ x 0)
    (hL : ∀ u : Site, Good R u → ∀ i, ∃ F : ℂ → ℂ, IsDisc M F ∧ ∀ j : ℤ, |(j : ℝ) / R| < 1 / 20 → (F ((j / R : ℝ) : ℂ)).re = R ^ (3 - alphaExp ε) * twoPoint (criticalLaw ε g) (u + j • dir i))
    (hS : ∀ u : Space, 9 / 10 ≤ ‖u‖ → ∀ i, ∃ F : ℂ → ℂ, IsDisc M' F ∧ ∀ t : ℝ, |t| < 1 / 20 → (F t).re = rieszKernel ε (u + t • siteToSpace (dir i)))
    (hcov : ∀ f q : Space → ℝ, IsCc f → IsCc q → Integrable (fun z : Space × Space => f z.1 * rieszKernel ε (z.1 - z.2) * q z.2) ∧ ∫ y, y 0 * y 1 ∂scalingLaw ε ![f, q] = A * rieszForm ε f q)
    (hrate : ∀ (B : ℝ) (f q : Space → ℝ), ContDiff ℝ 2 f → ContDiff ℝ 2 q → SupportedInCube 2 f → SupportedInCube 2 q →
      (∀ i : ℕ, i ≤ 2 → ∀ x, ‖iteratedFDeriv ℝ i f x‖ ≤ B) → (∀ i : ℕ, i ≤ 2 → ∀ x, ‖iteratedFDeriv ℝ i q x‖ ≤ B) →
        |∫ φ, rescaledField ε R f φ * rescaledField ε R q φ ∂criticalLaw ε g - ∫ y, y 0 * y 1 ∂scalingLaw ε ![f, q]| ≤ K * B * B * δ) :
    |R ^ (3 - alphaExp ε) * twoPoint (criticalLaw ε g) x - A * LimitCov.rieszConst ε| ≤ pointConst C M M' K * ((1 + n) ^ 10 * δ) := by
  have hR0 : 0 < R := by linarith
  have hC := hw.one_le
  have hδ : 0 ≤ δ := (inv_pos.2 hR0).le.trans hRδ
  set e := scaledSite R x with hedef
  have he : ‖e‖ = 1 := by
    rw [hedef, scaledSite, norm_smul, norm_inv, Real.norm_of_nonneg hR0.le, ← siteNorm, hx, inv_mul_cancel₀ hR0.ne']
  have c1 := contDiff_test hw
  have c2 : ContDiff ℝ 2 fun y => test n (y - e) := c1.comp (contDiff_id.sub contDiff_const)
  have s1 := supported_test hw
  have s2 := supported_shift hw he
  have i1 := isCc_of_cube c1.continuous s1
  have i2 := isCc_of_cube c2.continuous s2
  obtain ⟨hint, hform⟩ := hcov _ _ i1 i2
  have a1 := lattice_average_sub_le hR hw hL hx h0 h1 hn hRδ
  rw [← integral_test_mul hε hg hR x i1 i2] at a1
  have a2 := continuum_average_sub_le hw hS he hn
  rw [← rieszForm_test hint] at a2
  have hκ : rieszKernel ε e = LimitCov.rieszConst ε := by rw [LimitCov.rieszKernel_eq, he, Real.one_rpow, mul_one]
  rw [hκ] at a2
  have a3 := hrate (11664 * C ^ 3 * (1 + n) ^ 5) _ _ c1 c2 s1 s2 (norm_iteratedFDeriv_test_le hw) fun i hi y => by
    rw [iteratedFDeriv_comp_sub]
    exact norm_iteratedFDeriv_test_le hw i hi _
  rw [hform] at a3
  have a4 : |A * rieszForm ε (test n) (fun y => test n (y - e)) - A * LimitCov.rieszConst ε| ≤ averageBound C n M' δ := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hA0]
    exact (mul_le_of_le_one_left (abs_nonneg _) hA1).trans a2
  have b1 := averageBound_le (n := n) hC hM hδ
  have b2 := averageBound_le (n := n) hC hM' hδ
  have b3 : K * (11664 * C ^ 3 * (1 + n) ^ 5) * (11664 * C ^ 3 * (1 + n) ^ 5) * δ ≤ |K| * (11664 * C ^ 3) ^ 2 * ((1 + n) ^ 10 * δ) := by
    calc _ = K * ((11664 * C ^ 3) ^ 2 * ((1 + n) ^ 10 * δ)) := by ring
      _ ≤ |K| * ((11664 * C ^ 3) ^ 2 * ((1 + n) ^ 10 * δ)) := by gcongr; exact le_abs_self K
      _ = _ := by ring
  have t1 := abs_sub_le (R ^ (3 - alphaExp ε) * twoPoint (criticalLaw ε g) x) (∫ φ, rescaledField ε R (test n) φ * rescaledField ε R (fun y => test n (y - e)) φ ∂criticalLaw ε g)
    (A * LimitCov.rieszConst ε)
  have t2 := abs_sub_le (∫ φ, rescaledField ε R (test n) φ * rescaledField ε R (fun y => test n (y - e)) φ ∂criticalLaw ε g) (A * rieszForm ε (test n) (fun y => test n (y - e)))
    (A * LimitCov.rieszConst ε)
  rw [abs_sub_comm] at a1
  have e1 : pointConst C M M' K * ((1 + n) ^ 10 * δ) = 6 * 165 * 4 ^ 6 * C ^ 7 * M * ((1 + n) ^ 10 * δ) + 6 * 165 * 4 ^ 6 * C ^ 7 * M' * ((1 + n) ^ 10 * δ) +
      |K| * (11664 * C ^ 3) ^ 2 * ((1 + n) ^ 10 * δ) := by unfold pointConst; ring
  rw [e1]
  linarith

end PointRate

open PointRate

/-- **The rate at one point** (e.thm.Dpoint, lines 316 and 4163). -/
theorem scalingPointRate_of (h1 : Phi44Eps.AverageRate.partCovariance.Stmt) (h2 : Phi44Eps.LimitCovariance.Stmt) : Phi44Eps.ScalingPointRate.Stmt := by
  obtain ⟨Cr, c₀, R₀, hc₀, hR₀, H1⟩ := h1
  obtain ⟨CA, εA, hεA, H2⟩ := h2
  obtain ⟨M, εM, hM, hεM, H3⟩ := exists_disc
  obtain ⟨M', hM', H4⟩ := exists_riesz_disc
  obtain ⟨Cw, H5⟩ := exists_isWeight
  obtain ⟨CG, H6⟩ := greenKernelAsymptotics
  obtain ⟨c, hc, H7⟩ := LimitCov.exists_rieszConst_ge
  have hCw : 1 ≤ Cw := (H5 1 le_rfl).one_le
  set D : ℝ := pointConst Cw M M' (Cr 2) * 3 ^ 10 + |CG| with hD
  have hP : 0 ≤ pointConst Cw M M' (Cr 2) := by unfold pointConst; positivity
  refine ⟨4 / c * D, c₀, max R₀ 1, hc₀, by positivity, fun c₁ hc₁ Rstar hRs => ?_⟩
  obtain ⟨εr, hεr, H1⟩ := H1 c₁ hc₁ Rstar ((le_max_left _ _).trans hRs)
  have hc₁0 : 0 < c₁ := hc₀.trans_le hc₁
  -- the thresholds
  obtain ⟨T, g1, g2, g3, g4, g5⟩ : ∃ T : ℝ, M ≤ T ∧ 2 * |CG| ≤ T * c ∧ c₁ ≤ T ∧ |CA| ≤ T ∧ 5 ≤ T := by
    refine ⟨max M (max (2 * |CG| / c) (max c₁ (max |CA| 5))), le_max_left _ _, (div_le_iff₀ hc).1 ?_, ?_, ?_, ?_⟩
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    · exact (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    · exact (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hT0 : 0 < T := hM.trans_le g1
  refine ⟨min (min εr εA) (min εM T⁻¹), by positivity, fun ε h0 hlt g hg x hx => ?_⟩
  have hr : ε < εr := hlt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hA : ε < εA := hlt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hMε : ε < εM := hlt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hTε : ε < T⁻¹ := hlt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hTinv : T ≤ ε⁻¹ := (le_inv_comm₀ hT0 h0).2 hTε.le
  have hTε' : T * ε ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hTε.le hT0.le
    rwa [mul_inv_cancel₀ hT0.ne'] at this
  have hε5 : ε ≤ 1 / 5 := by nlinarith
  have hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5) := ⟨h0.le, hε5⟩
  obtain ⟨-, A1, A2, hcov, -⟩ := H2 ε h0 hA
  have hA0 : 0 ≤ amplitude ε := by
    have : CA * ε ≤ T * ε := mul_le_mul_of_nonneg_right ((le_abs_self CA).trans g4) h0.le
    linarith
  set R := siteNorm x with hRdef
  obtain ⟨L1, L2, L3, L4⟩ := late_bounds (g := g) h0 (by linarith) hc₁0 ((mul_le_mul_of_nonneg_right g3 h0.le).trans hTε') ((le_max_right _ _).trans hRs) hx
  set E := lateError c₁ Rstar ε g R with hE
  have hTR : T ≤ R := hTinv.trans L1
  have hR1 : 1 ≤ R := by linarith
  have hR0 : 0 < R := by linarith
  obtain ⟨n, hn1, hn2, hn3⟩ := exists_degree L2 L3
  set L := 1 + Real.log (1 / E) with hL
  have hL1 : 1 ≤ L := by
    have : 0 ≤ Real.log (1 / E) := Real.log_nonneg ((one_le_div L2).2 L3)
    linarith
  obtain ⟨x', X1, X2, X3, X4⟩ := exists_sorted hε hg x
  have near := point_near (K := Cr 2) hε hg (H5 n hn1) hR1 hM.le hM'.le hA0 A2 hn2 L4 X1 X3 X4 (H3 ε h0 hMε g hg R (g1.trans hTR)) (H4 ε hε) hcov
    fun B f q f1 f2 f3 f4 f5 f6 => (H1 ε h0 hr g hg 2 B B f q (by norm_num) f1 f2 f3 f4 f5 f6 R hx).2.2
  rw [X2] at near
  -- the Green function
  have hx0 : x ≠ 0 := by
    rintro rfl
    have : siteNorm (0 : Site) = 0 := by
      rw [siteNorm, show siteToSpace 0 = 0 by ext k; simp [siteToSpace], norm_zero]
    rw [hRdef, this] at hR0
    exact lt_irrefl _ hR0
  have hp : 0 < R ^ (3 - alphaExp ε) := Real.rpow_pos_of_pos hR0 _
  have hG : |R ^ (3 - alphaExp ε) * greenKernel ε x - LimitCov.rieszConst ε| ≤ |CG| * R⁻¹ := by
    have h3 := H6 ε h0.le (by linarith) x hx0
    have e1 : R ^ (3 - alphaExp ε) * rieszKernel ε (siteToSpace x) = LimitCov.rieszConst ε := by
      rw [LimitCov.rieszKernel_eq, ← siteNorm, ← hRdef, mul_left_comm, ← Real.rpow_add hR0, show 3 - alphaExp ε + (alphaExp ε - 3) = 0 by ring, Real.rpow_zero, mul_one]
    rw [← e1, ← mul_sub, abs_mul, abs_of_pos hp]
    calc _ ≤ R ^ (3 - alphaExp ε) * (|CG| * R ^ (alphaExp ε - 5)) := by
          refine mul_le_mul_of_nonneg_left (h3.trans ?_) hp.le
          exact mul_le_mul_of_nonneg_right (le_abs_self CG) (Real.rpow_nonneg hR0.le _)
      _ = |CG| * R ^ (-2 : ℝ) := by
          rw [mul_left_comm, ← Real.rpow_add hR0]
          congr 2
          ring
      _ ≤ |CG| * R ^ (-1 : ℝ) := by
          refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hR1 (by norm_num)) (abs_nonneg _)
      _ = _ := by rw [Real.rpow_neg_one]
  have hnL : (1 + n : ℝ) ^ 10 ≤ 3 ^ 10 * L ^ 10 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hn3 10
  have hEL : E ≤ E * L ^ 10 := le_mul_of_one_le_right L2.le (one_le_pow₀ hL1)
  have fin := abs_div_sub_le (δ := E * L ^ 10) (D := D) hc (H7 ε hε) hA0 A2 (near.trans ?_) hG ?_ ?_
  · refine ⟨greenKernelPositive ε h0.le (by linarith) x, ?_⟩
    have h3 := fin.2
    rw [mul_div_mul_left _ _ hp.ne'] at h3
    exact h3
  · calc pointConst Cw M M' (Cr 2) * ((1 + n) ^ 10 * E) ≤ pointConst Cw M M' (Cr 2) * (3 ^ 10 * L ^ 10 * E) := by gcongr
      _ = pointConst Cw M M' (Cr 2) * 3 ^ 10 * (E * L ^ 10) := by ring
      _ ≤ D * (E * L ^ 10) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [hD]
          linarith [abs_nonneg CG]
  · have h3 : 2 * |CG| ≤ R * c := g2.trans (mul_le_mul_of_nonneg_right hTR hc.le)
    rw [mul_inv_le_iff₀ hR0]
    linarith
  · calc |CG| * R⁻¹ ≤ |CG| * (E * L ^ 10) := by gcongr; exact L4.trans hEL
      _ ≤ D * (E * L ^ 10) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [hD]
          have : 0 ≤ pointConst Cw M M' (Cr 2) * 3 ^ 10 := by positivity
          linarith
      _ = _ := mul_comm _ _

end Phi44Eps.Proofs
