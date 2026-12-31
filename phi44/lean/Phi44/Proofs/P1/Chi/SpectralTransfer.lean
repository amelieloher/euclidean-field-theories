module

public import Phi44.Proofs.P1.Chi.LevelDensity
public import Phi44.Proofs.P1.Chi.Spectrum
import all Phi44.Proofs.P1.Chi.Spectrum
import Phi44.Proofs.Foundations.Fnd.Riemann
import Mathlib.Tactic.Ring

/-!
# Weak convergence of the stopped observation spectra

The finite grid alias identity transfers every continuous coarse test to
the spin spectrum and the Gaussian-noise grid. The limit has the continuous
density of the observed field (paper lines 2985–2989).
-/

open Filter MeasureTheory UnitAddTorus
open scoped Topology ENNReal

namespace Phi44.Proofs

private abbrev MomentumTorus := UnitAddTorus (Fin 4)

private theorem chi_momentumHaar_eq_volume :
    (chi_momentumHaar : Measure MomentumTorus) = volume := by
  change Measure.pi (fun _ : Fin 4 => AddCircle.haarAddCircle) =
    Measure.pi (fun _ : Fin 4 => (volume : Measure UnitAddCircle))
  congr 1
  funext i
  rw [AddCircle.volume_eq_smul_haarAddCircle (T := 1), ENNReal.ofReal_one, one_smul]

private theorem chi_density_formula (D F : C(MomentumTorus, ℝ)) (hD : ∀ q, 0 ≤ D q) :
    (∫ q, F q ∂(chi_density_measure D : Measure _)) = ∫ q, D q * F q := by
  have he : (chi_density_measure D : Measure _) =
      volume.withDensity fun q => ENNReal.ofReal (D q) := by
    change (chi_momentumHaar : Measure MomentumTorus).withDensity _ = _
    rw [chi_momentumHaar_eq_volume]
  rw [he, integral_withDensity_eq_integral_toReal_smul₀ D.continuous.measurable.ennreal_ofReal.aemeasurable
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hD _), smul_eq_mul]

/-- Atomic measure formed from the normalized nonnegative wave variances
on a fixed momentum grid. -/
public noncomputable def chi_gridSpectrum (N : ℕ) [NeZero N] (V : TorusSite N → ℝ) :
    FiniteMeasure (UnitAddTorus (Fin 4)) :=
  ⟨∑ j : TorusSite N, ENNReal.ofReal ((N : ℝ)⁻¹ ^ 4 * V j) •
      Measure.dirac (covariance_momentumQuotient (torusMomentum j)),
    ⟨by
      simp only [Measure.finsetSum_apply _ _ Set.univ, Measure.smul_apply,
        Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
      exact ENNReal.sum_lt_top.mpr fun _ _ => ENNReal.ofReal_lt_top⟩⟩

private theorem chi_gridSpectrum_integral {N : ℕ} [NeZero N] {V : TorusSite N → ℝ} (hV : ∀ j, 0 ≤ V j)
    (F : MomentumTorus → ℝ) :
    ∫ p, F p ∂(chi_gridSpectrum N V : Measure _) =
      (N : ℝ)⁻¹ ^ 4 * ∑ j : TorusSite N,
        F (covariance_momentumQuotient (torusMomentum j)) * V j := by
  classical
  change (∫ p, F p ∂(∑ j : TorusSite N, ENNReal.ofReal ((N : ℝ)⁻¹ ^ 4 * V j) •
      Measure.dirac (covariance_momentumQuotient (torusMomentum j)))) = _
  rw [integral_finsetSum_measure, Finset.mul_sum]
  · apply Finset.sum_congr rfl
    intro j _
    have hn : 0 ≤ (N : ℝ)⁻¹ ^ 4 * V j := mul_nonneg (by positivity) (hV j)
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal hn, smul_eq_mul]
    ring
  · intro j _
    exact (integrable_dirac (a := covariance_momentumQuotient (torusMomentum j)) (by simp)).smul_measure
      ENNReal.ofReal_ne_top

private noncomputable def chi_noise_test (s : ℕ) (F : C(MomentumTorus, ℝ)) : C(MomentumTorus, ℝ) :=
  ⟨fun p => F (s • p) * covariance_torusBlockWeight s p * (covariance_torusSmoothing p / 64),
    ((F.continuous.comp (continuous_nsmul s)).mul
      (covariance_torusBlockWeight s).continuous).mul (covariance_torusSmoothing.continuous.div_const 64)⟩

private theorem chi_grid_observation_test {s N : ℕ} [NeZero s] [NeZero N] (hs : Odd s)
    (mass g τ : ℝ) (V : TorusSite N → ℝ) (hV : ∀ j, 0 ≤ V j) (F : C(MomentumTorus, ℝ))
    (hform : ∀ j, V j = τ + (s : ℝ)⁻¹ ^ 2 *
      ∑ k : Fin 4 → Fin s, aliasF s (torusMomentum j) k ^ 2 *
        ((covariance_torusSmoothing (covariance_momentumQuotient (torusMomentum (covariance_aliasIndex j k)))) ^ 2 *
          (∫ φ, ‖wave (covariance_aliasIndex j k) φ‖ ^ 2 ∂torusGibbs (s * N) mass g) +
        covariance_torusSmoothing (covariance_momentumQuotient (torusMomentum (covariance_aliasIndex j k))) / 64)) :
    ∫ q, F q ∂(chi_gridSpectrum N V : Measure _) =
      τ * ((N : ℝ)⁻¹ ^ 4 * ∑ j : TorusSite N, F (covariance_momentumQuotient (torusMomentum j))) +
        (s : ℝ) ^ 2 * (
          (∫ p, covariance_spinTest s F p ∂(covariance_spinSpectrum (s * N) mass g : Measure _)) +
          ((↑(s * N) : ℝ)⁻¹) ^ 4 * ∑ l : TorusSite (s * N),
            chi_noise_test s F (covariance_momentumQuotient (torusMomentum l))) := by
  rw [chi_gridSpectrum_integral hV, covariance_spinSpectrum_integral]
  rw [← covariance_sum_aliasGrid, ← covariance_sum_aliasGrid, ← mul_add]
  have hs₀ : (s : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne s
  have hscale : (s : ℝ) ^ 2 * ((↑(s * N) : ℝ)⁻¹) ^ 4 = (N : ℝ)⁻¹ ^ 4 * (s : ℝ)⁻¹ ^ 2 := by
    rw [Nat.cast_mul, mul_inv, mul_pow]
    field_simp
  rw [← mul_assoc ((s : ℝ) ^ 2), hscale, mul_assoc]
  simp_rw [hform, mul_add, Finset.sum_add_distrib]
  have hτ : (N : ℝ)⁻¹ ^ 4 * (∑ j : TorusSite N, F (covariance_momentumQuotient (torusMomentum j)) * τ) =
      τ * ((N : ℝ)⁻¹ ^ 4 * ∑ j : TorusSite N, F (covariance_momentumQuotient (torusMomentum j))) := by
    rw [← Finset.sum_mul]
    ring
  rw [mul_add, hτ]
  congr 1
  rw [← mul_add, ← mul_add]
  congr 1
  simp only [← Finset.sum_add_distrib]
  simp_rw [mul_left_comm (F _) ((s : ℝ)⁻¹ ^ 2), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  let p := covariance_momentumQuotient (torusMomentum (covariance_aliasIndex j k))
  let q := covariance_momentumQuotient (torusMomentum j)
  have hpq : s • p = q := covariance_momentum_folding j k
  have hf : covariance_torusBlockWeight s p = aliasF s (torusMomentum j) k ^ 2 := by
    dsimp only [p]
    rw [covariance_aliasIndex_momentum, covariance_torusBlockWeight_eval s hs]
  simp only [covariance_spinTest, chi_noise_test, ContinuousMap.coe_mk]
  change _ = (s : ℝ)⁻¹ ^ 2 * (F (s • p) * covariance_torusBlockWeight s p *
    covariance_torusSmoothing p ^ 2 * _ + F (s • p) * covariance_torusBlockWeight s p *
    (covariance_torusSmoothing p / 64))
  rw [hpq, hf]
  ring

private theorem chi_level_density_nonneg (s : ℕ) [NeZero s] {τ : ℝ} (hτ : 0 ≤ τ)
    (S : C(MomentumTorus, ℝ)) (hS : ∀ p, 0 ≤ S p) (q : MomentumTorus) :
    0 ≤ chi_level_density s τ S q := by
  have hB (p : MomentumTorus) := (by norm_num : (0 : ℝ) ≤ 3 / 4).trans
    (covariance_torusSmoothing_bounds p).1
  unfold chi_level_density covariance_aliasAverage
  exact add_nonneg hτ (mul_nonneg (sq_nonneg _) (mul_nonneg (by positivity)
    (Finset.sum_nonneg fun k _ => mul_nonneg (sq_nonneg _)
      (add_nonneg (mul_nonneg (sq_nonneg _) (hS _)) (div_nonneg (hB _) (by norm_num))))))

/-- The level grid spectrum converges weakly to the continuous alias density.
The finite-volume variances in the premise are those from the stopped
observation chain. -/
public theorem chi_observation_spectrum_tendsto {s : ℕ} [NeZero s] (hs : Odd s)
    {N : ℕ → ℕ} [∀ n, NeZero (N n)] (hN : Tendsto N atTop atTop)
    {mass : ℕ → ℝ} {g τ : ℝ} (hτ : 0 ≤ τ)
    {V : (n : ℕ) → TorusSite (N n) → ℝ} (hV : ∀ᶠ n in atTop, ∀ j, 0 ≤ V n j)
    (S : C(UnitAddTorus (Fin 4), ℝ)) (hS : ∀ p, 0 ≤ S p)
    (hweak : Tendsto (fun n => covariance_spinSpectrum (s * N n) (mass n) g) atTop
      (𝓝 (chi_density_measure S)))
    (hform : ∀ᶠ n in atTop, ∀ j, V n j = τ + (s : ℝ)⁻¹ ^ 2 *
      ∑ k : Fin 4 → Fin s, aliasF s (torusMomentum j) k ^ 2 *
        ((covariance_torusSmoothing (covariance_momentumQuotient (torusMomentum (covariance_aliasIndex j k)))) ^ 2 *
          (∫ φ, ‖wave (covariance_aliasIndex j k) φ‖ ^ 2 ∂torusGibbs (s * N n) (mass n) g) +
        covariance_torusSmoothing (covariance_momentumQuotient (torusMomentum (covariance_aliasIndex j k))) / 64)) :
    Tendsto (fun n => chi_gridSpectrum (N n) (V n)) atTop (𝓝 (chi_density_measure (chi_level_density s τ S))) := by
  refine FiniteMeasure.tendsto_iff_forall_integral_tendsto.2 fun f => ?_
  let F : C(MomentumTorus, ℝ) := f.toContinuousMap
  have hfine : Tendsto (fun n => s * N n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left _ (NeZero.pos s)) hN
  have hF := (covariance_grid_average_tendsto riemannSumOfCellOscillation hN F).const_mul τ
  have hnoise := covariance_grid_average_tendsto riemannSumOfCellOscillation hfine (chi_noise_test s F)
  have hspin := FiniteMeasure.tendsto_iff_forall_integral_tendsto.1 hweak
    (BoundedContinuousFunction.mkOfCompact (covariance_spinTest s F))
  have hl := hF.add ((hspin.add hnoise).const_mul ((s : ℝ) ^ 2))
  change Tendsto _ _ (𝓝 (∫ q, F q ∂(chi_density_measure (chi_level_density s τ S) : Measure _)))
  rw [chi_density_formula _ _ (chi_level_density_nonneg s hτ S hS)]
  have heq : τ * (∫ p, F p) + (s : ℝ) ^ 2 * (
        (∫ p, covariance_spinTest s F p ∂(chi_density_measure S : Measure _)) +
        ∫ p, chi_noise_test s F p) = ∫ q, chi_level_density s τ S q * F q := by
    let B := covariance_torusSmoothing
    let W := covariance_torusBlockWeight s
    let G (p : MomentumTorus) := W p * (B p ^ 2 * S p + B p / 64)
    have hG : Continuous G := W.continuous.mul (((B.continuous.pow 2).mul S.continuous).add (B.continuous.div_const _))
    have hcomp (H : C(MomentumTorus, ℝ)) : Integrable H :=
      H.continuous.integrable_of_hasCompactSupport
        (isCompact_univ.of_isClosed_subset isClosed_closure (Set.subset_univ _))
    rw [chi_density_formula _ _ hS]
    change τ * (∫ p, F p) + (s : ℝ) ^ 2 * (
        (∫ p, S p * (covariance_spinTest s F) p) +
        ∫ p, chi_noise_test s F p) = ∫ q, (τ + (s : ℝ) ^ 2 * covariance_aliasAverage s G q) * F q
    simp_rw [add_mul, mul_assoc ((s : ℝ) ^ 2), mul_comm (covariance_aliasAverage s G _) (F _)]
    let A : C(MomentumTorus, ℝ) :=
      ⟨fun q => F q * covariance_aliasAverage s G q,
        F.continuous.mul (chi_aliasAverage_continuous s hG)⟩
    change _ = ∫ q, τ * F q + (s : ℝ) ^ 2 * A q
    rw [integral_add ((hcomp F).const_mul τ) ((hcomp A).const_mul ((s : ℝ) ^ 2)),
      integral_const_mul, integral_const_mul]
    change _ = τ * (∫ q, F q) + (s : ℝ) ^ 2 * ∫ q, F q * covariance_aliasAverage s G q
    rw [← covariance_aliasAverage_integral s hG.measurable (hcomp ⟨G, hG⟩) F]
    have hprod : Integrable (fun p => S p * (covariance_spinTest s F) p) :=
      hcomp (S * covariance_spinTest s F)
    rw [← integral_add hprod (hcomp (chi_noise_test s F))]
    congr 2
    exact integral_congr_ae (Eventually.of_forall fun p => by
      change S p * (F (s • p) * W p * B p ^ 2) + F (s • p) * W p * (B p / 64) = F (s • p) * G p
      dsimp only [G]; ring)
  rw [← heq]
  refine hl.congr' ?_
  filter_upwards [hV, hform] with n hnV hnform
  exact (chi_grid_observation_test hs (mass n) g τ (V n) hnV F hnform).symm

private noncomputable def chi_fine_reference_test (s : ℕ) {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t)
    (F : C(MomentumTorus, ℝ)) : C(MomentumTorus, ℝ) :=
  ⟨fun p => F (s • p) * chi_reference_fine s hν ht p,
    (F.continuous.comp (continuous_nsmul s)).mul (chi_reference_fine s hν ht).continuous⟩

private theorem chi_fine_reference_test_continuous (s : ℕ) {t : ℝ} (ht : 0 < t)
    (F : C(MomentumTorus, ℝ)) :
    Continuous (fun ν : Set.Ioi (0 : ℝ) => chi_fine_reference_test s ν.2 ht F) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  let X := Set.Ioi (0 : ℝ) × MomentumTorus
  have hB : Continuous (fun p : X => covariance_torusSmoothing p.2) :=
    covariance_torusSmoothing.continuous.comp continuous_snd
  have hω : Continuous (fun p : X => covariance_torusDispersion p.2) :=
    covariance_torusDispersion.continuous.comp continuous_snd
  have hν : Continuous (fun p : X => p.1.val) := continuous_subtype_val.comp continuous_fst
  change Continuous (fun p : X => F (s • p.2) * (covariance_torusBlockWeight s p.2 *
    ((s : ℝ) ^ 2 * covariance_torusSmoothing p.2) /
      (p.1.val * (s : ℝ) ^ 2 * covariance_torusDispersion p.2 + t * covariance_torusSmoothing p.2)))
  apply (F.continuous.comp ((continuous_nsmul s).comp continuous_snd)).mul
  refine (((covariance_torusBlockWeight s).continuous.comp continuous_snd).mul
    (continuous_const.mul hB)).div (((hν.mul continuous_const).mul hω).add (continuous_const.mul hB)) fun p => ?_
  have hB₀ : 0 < covariance_torusSmoothing p.2 :=
    (by norm_num : (0 : ℝ) < 3 / 4).trans_le (covariance_torusSmoothing_bounds p.2).1
  have hω₀ : 0 ≤ covariance_torusDispersion p.2 := by
    obtain ⟨q, hq⟩ := covariance_momentumQuotient_surjective p.2
    rw [← hq, covariance_torusDispersion_eval, omegaSymbol]
    exact Finset.sum_nonneg fun _ _ => mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.cos_le_one _))
  exact (add_pos_of_nonneg_of_pos (mul_nonneg (mul_nonneg p.1.2.le (sq_nonneg _)) hω₀)
    (mul_pos ht hB₀)).ne'

private theorem chi_grid_ref_test {s N : ℕ} [NeZero s] [NeZero N] (hs : Odd s) (τ : ℝ)
    {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t) (F : C(MomentumTorus, ℝ)) :
    (N : ℝ)⁻¹ ^ 4 * (∑ j : TorusSite N, F (covariance_momentumQuotient (torusMomentum j)) *
      (τ + ∑ k : Fin 4 → Fin s, aliasF s (torusMomentum j) k ^ 2 / aliasA s ν t (torusMomentum j) k)) =
      τ * ((N : ℝ)⁻¹ ^ 4 * ∑ j : TorusSite N, F (covariance_momentumQuotient (torusMomentum j))) +
        (s : ℝ) ^ 2 * (((s * N : ℕ) : ℝ)⁻¹ ^ 4 * ∑ l : TorusSite (s * N),
          chi_fine_reference_test s hν ht F (covariance_momentumQuotient (torusMomentum l))) := by
  have hs₀ : (s : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne s
  have hscale : (s : ℝ) ^ 2 * ((↑(s * N) : ℝ)⁻¹) ^ 4 = (N : ℝ)⁻¹ ^ 4 * (s : ℝ)⁻¹ ^ 2 := by
    rw [Nat.cast_mul, mul_inv, mul_pow]
    field_simp
  rw [← covariance_sum_aliasGrid, ← mul_assoc ((s : ℝ) ^ 2), hscale, mul_assoc]
  simp_rw [mul_add, Finset.sum_add_distrib]
  have hτ : (N : ℝ)⁻¹ ^ 4 * (∑ j : TorusSite N, F (covariance_momentumQuotient (torusMomentum j)) * τ) =
      τ * ((N : ℝ)⁻¹ ^ 4 * ∑ j : TorusSite N, F (covariance_momentumQuotient (torusMomentum j))) := by
    rw [← Finset.sum_mul]
    ring
  rw [mul_add, hτ]
  congr 1
  congr 1
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  let p := covariance_momentumQuotient (torusMomentum (covariance_aliasIndex j k))
  let q := covariance_momentumQuotient (torusMomentum j)
  let B := covariance_torusSmoothing p
  let w := covariance_torusDispersion p
  have hpq : s • p = q := covariance_momentum_folding j k
  have hf : covariance_torusBlockWeight s p = aliasF s (torusMomentum j) k ^ 2 := by
    dsimp only [p]
    rw [covariance_aliasIndex_momentum, covariance_torusBlockWeight_eval s hs]
  have hB : B = 1 - omegaSymbol (aliasMomentum s (torusMomentum j) k) / 64 := by
    dsimp only [B, p]
    rw [covariance_aliasIndex_momentum, covariance_torusSmoothing_eval]
  have hw : w = omegaSymbol (aliasMomentum s (torusMomentum j) k) := by
    dsimp only [w, p]
    rw [covariance_aliasIndex_momentum, covariance_torusDispersion_eval]
  change F q * (aliasF s (torusMomentum j) k ^ 2 / aliasA s ν t (torusMomentum j) k) =
    (s : ℝ)⁻¹ ^ 2 * (F (s • p) * (covariance_torusBlockWeight s p * ((s : ℝ) ^ 2 * B) /
      (ν * (s : ℝ) ^ 2 * w + t * B)))
  rw [hpq, hf, aliasA, ← hB, ← hw]
  have hB₀ : B ≠ 0 := ((by norm_num : (0 : ℝ) < 3 / 4).trans_le (covariance_torusSmoothing_bounds p).1).ne'
  rw [show ν * (s : ℝ) ^ 2 * w / B + t = (ν * (s : ℝ) ^ 2 * w + t * B) / B by field_simp [hB₀],
    div_div_eq_mul_div]
  field_simp [hs₀]

/-- At fixed positive stop mass the tested reference symbols converge to the
reference alias density as the stiffness and grid converge. -/
public theorem chi_reference_grid_tendsto {s : ℕ} [NeZero s] (hs : Odd s)
    {N : ℕ → ℕ} [∀ n, NeZero (N n)] (hN : Tendsto N atTop atTop)
    {ν : ℕ → ℝ} {ν₀ t τ : ℝ} (ht : 0 < t) (hν : ∀ n, 0 < ν n) (hν₀ : 0 < ν₀)
    (hνlim : Tendsto ν atTop (𝓝 ν₀)) (F : C(UnitAddTorus (Fin 4), ℝ)) :
    Tendsto (fun n => (N n : ℝ)⁻¹ ^ 4 * ∑ j : TorusSite (N n),
      F (covariance_momentumQuotient (torusMomentum j)) *
        (τ + ∑ k : Fin 4 → Fin s, aliasF s (torusMomentum j) k ^ 2 / aliasA s (ν n) t (torusMomentum j) k))
      atTop (𝓝 (∫ q, chi_reference_density s τ hν₀ ht q * F q)) := by
  have hfine : Tendsto (fun n => s * N n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left _ (NeZero.pos s)) hN
  have hsub : Tendsto (fun n => (⟨ν n, hν n⟩ : Set.Ioi (0 : ℝ))) atTop
      (𝓝 (⟨ν₀, hν₀⟩ : Set.Ioi (0 : ℝ))) := tendsto_subtype_rng.mpr hνlim
  have hFn : Tendsto (fun n => chi_fine_reference_test s (hν n) ht F) atTop
      (𝓝 (chi_fine_reference_test s hν₀ ht F)) :=
    (chi_fine_reference_test_continuous s ht F).continuousAt.tendsto.comp hsub
  have hl := ((covariance_grid_average_tendsto riemannSumOfCellOscillation hN F).const_mul τ).add
    ((covariance_grid_average_tendsto_of_test_tendsto riemannSumOfCellOscillation hfine hFn).const_mul ((s : ℝ) ^ 2))
  have heq : τ * (∫ p, F p) + (s : ℝ) ^ 2 * (∫ p, chi_fine_reference_test s hν₀ ht F p) =
      ∫ q, chi_reference_density s τ hν₀ ht q * F q := by
    let G := chi_reference_fine s hν₀ ht
    let A : C(MomentumTorus, ℝ) :=
      ⟨fun q => F q * covariance_aliasAverage s G q,
        F.continuous.mul (chi_aliasAverage_continuous s G.continuous)⟩
    have hcomp (H : C(MomentumTorus, ℝ)) : Integrable H :=
      H.continuous.integrable_of_hasCompactSupport
        (isCompact_univ.of_isClosed_subset isClosed_closure (Set.subset_univ _))
    change _ = ∫ q, (τ + (s : ℝ) ^ 2 * covariance_aliasAverage s G q) * F q
    simp_rw [add_mul, mul_assoc ((s : ℝ) ^ 2), mul_comm (covariance_aliasAverage s G _) (F _)]
    change _ = ∫ q, τ * F q + (s : ℝ) ^ 2 * A q
    rw [integral_add ((hcomp F).const_mul τ) ((hcomp A).const_mul ((s : ℝ) ^ 2)),
      integral_const_mul, integral_const_mul]
    change _ = τ * (∫ q, F q) + (s : ℝ) ^ 2 * ∫ q, F q * covariance_aliasAverage s G q
    rw [← covariance_aliasAverage_integral s G.continuous.measurable (hcomp G) F]
    rfl
  rw [← heq]
  exact hl.congr fun n => (chi_grid_ref_test hs τ (hν n) ht F).symm

/-- The uniform wave-variance comparison passes through the volume limit.
Evaluating the two limiting densities at zero recovers the spin
susceptibility estimate of line 2992. -/
public theorem chi_stop_spectrum_zero_bound {s : ℕ} [NeZero s] (hs : Odd s)
    {N : ℕ → ℕ} [∀ n, NeZero (N n)] (hN : Tendsto N atTop atTop)
    {ν : ℕ → ℝ} {ν₀ t τ E : ℝ} (hτ : 0 ≤ τ)
    (ht : 0 < t) (hν : ∀ n, 0 < ν n) (hν₀ : 0 < ν₀)
    (hνlim : Tendsto ν atTop (𝓝 ν₀))
    {V : (n : ℕ) → TorusSite (N n) → ℝ} (hV : ∀ᶠ n in atTop, ∀ j, 0 ≤ V n j)
    (S : C(UnitAddTorus (Fin 4), ℝ)) (hS : ∀ p, 0 ≤ S p)
    (hweak : Tendsto (fun n => chi_gridSpectrum (N n) (V n)) atTop
      (𝓝 (chi_density_measure (chi_level_density s τ S))))
    (hcomp : ∀ᶠ n in atTop, ∀ j : TorusSite (N n),
      |V n j - (τ + ∑ k : Fin 4 → Fin s,
        aliasF s (torusMomentum j) k ^ 2 / aliasA s (ν n) t (torusMomentum j) k)| ≤ E) :
    |S 0 - ((s : ℝ) ^ 2 / t - 1 / 64)| ≤ (s : ℝ) ^ 2 * E := by
  let D := chi_level_density s τ S
  let R := chi_reference_density s τ hν₀ ht
  have hb : ∀ q, |D q - R q| ≤ E := by
    apply chi_spectrum_bound_from_tests
    intro F hF
    rw [chi_momentumHaar_eq_volume]
    have hDlim := FiniteMeasure.tendsto_iff_forall_integral_tendsto.1 hweak
      (BoundedContinuousFunction.mkOfCompact F)
    change Tendsto (fun n => ∫ q, F q ∂(chi_gridSpectrum (N n) (V n) : Measure _)) _
      (𝓝 (∫ q, F q ∂(chi_density_measure D : Measure _))) at hDlim
    rw [chi_density_formula _ _ (chi_level_density_nonneg s hτ S hS)] at hDlim
    have hRlim := chi_reference_grid_tendsto (τ := τ) hs hN ht hν hν₀ hνlim F
    have hFlim := (covariance_grid_average_tendsto riemannSumOfCellOscillation hN F).const_mul E
    have hI (H : C(MomentumTorus, ℝ)) : Integrable H :=
      H.continuous.integrable_of_hasCompactSupport
        (isCompact_univ.of_isClosed_subset isClosed_closure (Set.subset_univ _))
    have hDif : (∫ q, (D q - R q) * F q) = (∫ q, D q * F q) - ∫ q, R q * F q := by
      simp_rw [sub_mul]
      exact integral_sub (hI (D * F)) (hI (R * F))
    rw [hDif]
    apply le_of_tendsto_of_tendsto (hDlim.sub hRlim).abs hFlim
    filter_upwards [hV, hcomp] with n hnV hnC
    rw [chi_gridSpectrum_integral hnV, ← mul_sub, abs_mul, abs_of_nonneg (by positivity),
      mul_left_comm E, ← Finset.sum_sub_distrib]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    rw [← mul_sub, abs_mul, abs_of_nonneg (hF _), mul_comm E]
    exact mul_le_mul_of_nonneg_left (hnC j) (hF _)
  have hz := hb 0
  change |chi_level_density s τ S 0 - chi_reference_density s τ hν₀ ht 0| ≤ E at hz
  rw [chi_level_density_zero s hs, chi_reference_density_zero s hs] at hz
  have hsn : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne s)
  have heq : S 0 - ((s : ℝ) ^ 2 / t - 1 / 64) =
      (s : ℝ) ^ 2 * (τ + (s : ℝ)⁻¹ ^ 2 * (S 0 + 1 / 64) - (τ + 1 / t)) := by
    field_simp [hsn, ht.ne']
    ring
  rw [heq, abs_mul, abs_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_left hz (sq_nonneg _)

end Phi44.Proofs
