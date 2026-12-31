module

public import Phi44Eps.Statements.S15.GoodStatements
import Phi44Eps.Proofs.S5.FiniteSet.Torus
import Phi44Eps.Proofs.S15.Fluctuations.Average
import Phi44Eps.Proofs.S15.Fluctuations.Size
import Phi44Eps.Proofs.S15.GoodBounds.Main
import Phi44Eps.Proofs.S16.Laws.Joint

/-!
# Fluctuations of the observation (Lemma 15.4)

Paper `paper/phi44eps.tex`, `l.vol.source` (line 5608) with its proof (5617–5627). For `r = s` the observation is `h`, and `w_r = 0`. Otherwise Lemma 9.9 gives `h_r - E'[h_r]` the law of `K_{r/2} f`, and both bounds follow from the
convexity of the exponential function (`exp_fluctuation_le`), with the sums `1` and `C/r` of the kernels.
-/

public section

open MeasureTheory Filter
open scoped ENNReal

namespace Phi44Eps.Proofs

namespace Fluctuations

variable {N : ℕ} [NeZero N] {ε r : ℝ}

/-- The two bounds from e.src.fluct. -/
private theorem bounds_of_fluctuation {μ : Measure (TorusField N)} {C B : ℝ} (hr : 0 < r)
    (hd : ∀ (x : TorusSite N) (i : Fin 3), ∑ z, |torusSmoothingKernel N (r / 2) (x - z) - torusSmoothingKernel N (r / 2) (x + Pi.single i 1 - z)| ≤ B / r)
    (hF : HasSmoothFluctuation ε C r (fun x z => torusSmoothingKernel N (r / 2) (x - z)) (fun k : TorusField N => k) μ) :
    let w : TorusField N → TorusField N := fun k x => r ^ ((3 + alphaExp ε) / 2) * (k x - ∫ k', k' x ∂μ)
    (∀ x, Integrable (fun k => k x) μ) ∧
    (∀ (t : ℝ) (x : TorusSite N), Integrable (fun k => Real.exp (t * w k x)) μ ∧ ∫ k, Real.exp (t * w k x) ∂μ ≤ Real.exp ((|C| * (1 + B ^ 2) + 1) * t ^ 2)) ∧
    ∀ (t : ℝ) (x : TorusSite N) (i : Fin 3), Integrable (fun k => Real.exp (t * (w k x - w k (x + Pi.single i 1)))) μ ∧
      ∫ k, Real.exp (t * (w k x - w k (x + Pi.single i 1))) ∂μ ≤ Real.exp ((|C| * (1 + B ^ 2) + 1) * t ^ 2 / r ^ 2) := by
  classical
  intro w
  set q : ℝ := r ^ ((3 + alphaExp ε) / 2) with hq
  have hq0 : 0 < q := Real.rpow_pos_of_pos hr _
  have hqq : r ^ (-3 - alphaExp ε) * q ^ 2 = 1 := by
    rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul hr.le, ← Real.rpow_add hr, show -3 - alphaExp ε + (3 + alphaExp ε) / 2 * ((2 : ℕ) : ℝ) = 0 by push_cast; ring, Real.rpow_zero]
  have hC := abs_nonneg C
  refine ⟨hF.1, fun t x => ?_, fun t x i => ?_⟩
  · have hb : ∑ z, |∑ y, (Pi.single x q : TorusField N) y * torusSmoothingKernel N (r / 2) (y - z)| ≤ q := by
      simp only [Pi.single_apply, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, abs_mul, ← Finset.mul_sum, sum_abs_smoothing, mul_one, abs_of_pos hq0, le_refl]
    have h := exp_fluctuation_le hr hF hb t
    simp only [Pi.single_apply, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
    refine ⟨h.1, h.2.trans (Real.exp_le_exp.2 ?_)⟩
    calc _ = |C| * t ^ 2 * (r ^ (-3 - alphaExp ε) * q ^ 2) := by ring
      _ = |C| * t ^ 2 := by rw [hqq, mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg hC (sq_nonneg B)]) (sq_nonneg t)
  · have hb : ∑ z, |∑ y, ((Pi.single x q : TorusField N) y - (Pi.single (x + Pi.single i 1) q : TorusField N) y) * torusSmoothingKernel N (r / 2) (y - z)| ≤ q * (B / r) := by
      simp only [sub_mul, Finset.sum_sub_distrib, Pi.single_apply, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← mul_sub, abs_mul, ← Finset.mul_sum, abs_of_pos hq0]
      exact mul_le_mul_of_nonneg_left (hd x i) hq0.le
    have h := exp_fluctuation_le hr hF hb t
    simp only [sub_mul, Finset.sum_sub_distrib, Pi.single_apply, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
    refine ⟨h.1, h.2.trans (Real.exp_le_exp.2 ?_)⟩
    calc _ = |C| * B ^ 2 * (t ^ 2 / r ^ 2) * (r ^ (-3 - alphaExp ε) * q ^ 2) := by ring
      _ = |C| * B ^ 2 * (t ^ 2 / r ^ 2) := by rw [hqq, mul_one]
      _ ≤ (|C| * (1 + B ^ 2) + 1) * (t ^ 2 / r ^ 2) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by ring

end Fluctuations

open Fluctuations

/-- **Lemma 15.4, Fluctuations of the observation** (`Phi44Eps.ObservationFluctuations.Stmt`, `l.vol.source`, line 5608). -/
theorem observationFluctuations : Phi44Eps.ObservationFluctuations.Stmt := by
  obtain ⟨B, hB, hdiff⟩ := exists_sum_abs_diff
  filter_upwards [goodTorusBounds] with Cw hCw K
  obtain ⟨c, C, hc, hC, hbd⟩ := hCw K
  obtain ⟨C₀, Cm, hsize⟩ := exists_size (K.C + (1 + c⁻¹) * C)
  have hci := inv_pos.2 hc
  refine ⟨|C₀| * (1 + B ^ 2) + 1, by positivity, ?_⟩
  refine (hbd.and (forStaticConstants_bounds Cw one_pos (G := fun _ => 1) (fun _ _ => one_pos) fun _ _ => 1)).mono ?_
  rintro S - ⟨⟨ε₁, hε₁, h1⟩, -, -, hS⟩
  refine ⟨min ε₁ (1 / 5), lt_min hε₁ (by norm_num), fun ε h0 hε g hg lam N _ R hG r s h hr hrR hs => ?_⟩
  have hε5 : ε ∈ Set.Icc (0 : ℝ) (1 / 5) := ⟨h0.le, (hε.trans_le (min_le_right _ _)).le⟩
  have hr1 : 1 ≤ r := hS.trans hr
  have hr0 : 0 < r := by linarith
  have hrN : r ≤ N := hrR.trans hG.le_side
  have hball := hasBallMass_of_good hε5 hG (C₁ := K.C + (1 + c⁻¹) * C) (le_add_of_nonneg_right (by positivity))
  obtain ⟨hcut, htop⟩ := hsize N ε g lam hε5.1 hε5.2 hG.ferroParam hG.criticalMass_lt hball
  have key (μ : Measure (TorusField N)) := bounds_of_fluctuation (N := N) (ε := ε) (μ := μ) (C := C₀) hr0 fun x i => hdiff N r hr1 hrN x i
  rcases hs with ⟨hrs, hsR⟩ | ⟨rfl, rfl⟩
  · obtain ⟨u, hu, rfl⟩ : ∃ u : ℝ, 0 ≤ u ∧ s = ENNReal.ofReal u := ⟨s.toReal, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal (hsR.trans_lt ENNReal.ofReal_lt_top).ne).symm⟩
    have hru : r ≤ u := (ENNReal.ofReal_le_ofReal_iff hu).1 hrs
    have huR : u ≤ R := (ENNReal.ofReal_le_ofReal_iff (hr0.le.trans hrR)).1 hsR
    have hu0 : 0 < u := hr0.trans_le hru
    rcases hru.eq_or_lt with rfl | hlt
    · have hC₀ : 0 ≤ |C₀| * (1 + B ^ 2) + 1 := by positivity
      simp only [ObsLaws.obsLaw_self hg hr0, integral_dirac, sub_self, mul_zero, Real.exp_zero]
      exact ⟨fun x => integrable_dirac (by simp), fun t x => ⟨integrable_dirac (by simp), Real.one_le_exp (by positivity)⟩, fun t x i => ⟨integrable_dirac (by simp), Real.one_le_exp (by positivity)⟩⟩
    · refine key _ (hcut r u h hr1 hlt (huR.trans hG.le_side) ?_)
      refine hasWeightedMass_of_row hc hu0 (le_add_of_nonneg_left K.C_pos.le) (fun x => ?_) ((h1 ε h0 (hε.trans_le (min_le_left _ _)) g hg lam N R hG).1 u ⟨hr.trans hru, huR⟩).2.2.1
      rw [← ObsLaws.cutLawTop_ofReal hu0]
      exact FiniteSet.torus_pairMoment_nonneg hε5 hG.ferroParam (ENNReal.ofReal_pos.2 hu0) 0 x
  · exact key _ (htop r hr1 hrN).1

end Phi44Eps.Proofs
