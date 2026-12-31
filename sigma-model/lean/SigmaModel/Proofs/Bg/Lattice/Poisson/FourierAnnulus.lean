module

public import SigmaModel.Proofs.Bg.Lattice.Poisson.CoefficientBounds
public import SigmaModel.Proofs.Bg.Lattice.Poisson.LatticeSummability

/-!
# Fourier annulus estimate

`FourierAnnulus.Stmt` supplies the bounds at L2578 and L3136.
-/

public section

namespace SigmaModel.Bg

open Filter MeasureTheory Set PoissonBounds
open scoped Topology

private theorem annulusIntegralBound {N j : ℕ} {f : Momentum → ℂ}
    (hf : ContDiff ℝ N f) (hj : j ≤ N) {a M : ℝ} (ha : 0 < a) (hM : 0 ≤ M)
    (hs : ∀ p ∈ cube Real.pi, 2 * a < ‖p‖ → f p = 0)
    (hb : ∀ p ∈ cube Real.pi, ‖iteratedFDeriv ℝ j f p‖ ≤ M) :
    (∫ p in cube Real.pi, ‖iteratedFDeriv ℝ j f p‖) ≤ M * (4 * a) ^ 2 := by
  let U : Set Momentum := univ.pi (fun _ => Ioo (-Real.pi) Real.pi)
  have hU : IsOpen U := isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo
  have hsub : U ⊆ cube Real.pi := fun p hp => mem_cube.mpr fun i => by
    have hi := mem_pi.mp hp i (mem_univ i)
    exact abs_le.mpr ⟨hi.1.le, hi.2.le⟩
  have hae : U =ᵐ[volume] cube Real.pi := by
    have he : cube Real.pi = Icc (fun _ : Fin 2 => -Real.pi) (fun _ => Real.pi) := by
      ext p
      simp only [mem_cube, mem_Icc, Pi.le_def, abs_le, forall_and]
    rw [he]
    exact Measure.univ_pi_Ioo_ae_eq_Icc
  have hzero (p : Momentum) (hp : p ∈ U) (ha' : 2 * a < ‖p‖) :
      iteratedFDeriv ℝ j f p = 0 := by
    have he : f =ᶠ[𝓝 p] (0 : Momentum → ℂ) := by
      filter_upwards [hU.mem_nhds hp, (isOpen_lt continuous_const continuous_norm).mem_nhds ha']
        with q hq hq'
      exact hs q (hsub hq) hq'
    rw [(he.iteratedFDeriv ℝ j).eq_of_nhds, iteratedFDeriv_zero, Pi.zero_apply]
  let H := (cube (2 * a)).indicator (fun _ : Momentum => M)
  have hmeas := (isCompact_cube (2 * a)).measurableSet
  have hcomp : ∫ p in cube Real.pi, ‖iteratedFDeriv ℝ j f p‖ ≤
      ∫ p in cube Real.pi, H p := by
    apply integral_mono_ae
    · exact ContinuousOn.integrableOn_compact (isCompact_cube _)
        (hf.continuous_iteratedFDeriv (by exact_mod_cast hj)).norm.continuousOn
    · have hi : IntegrableOn (fun _ : Momentum => M) (cube (2 * a)) :=
        integrableOn_const (isCompact_cube (2 * a)).measure_lt_top.ne
      exact (hi.integrable_indicator hmeas).integrableOn
    · have hmem : ∀ᵐ p ∂volume.restrict (cube Real.pi), p ∈ U := by
        rw [← Measure.restrict_congr_set hae]
        exact ae_restrict_mem hU.measurableSet
      filter_upwards [hmem] with p hp
      by_cases hc : p ∈ cube (2 * a)
      · simpa only [H, indicator_of_mem hc] using hb p (hsub hp)
      · have ha' : 2 * a < ‖p‖ := lt_of_not_ge fun hh => hc (mem_cube_of_norm_le hh)
        dsimp only [H]
        rw [indicator_of_notMem hc, hzero p hp ha', norm_zero]
  refine hcomp.trans ?_
  dsimp only [H]
  rw [integral_indicator hmeas, Measure.restrict_restrict hmeas,
    integral_const, smul_eq_mul, mul_comm M]
  rw [← show 2 * (2 * a) = 4 * a by ring, ← volume_cube (show 0 ≤ 2 * a by positivity)]
  rw [measureReal_restrict_apply_univ]
  exact mul_le_mul_of_nonneg_right
    (measureReal_mono inter_subset_left (isCompact_cube (2 * a)).measure_lt_top.ne) hM

private theorem annulusScale {a B : ℝ} (ha : 0 < a) (k j : ℕ) :
    (B * a ^ ((k : ℤ) - 2 - (j : ℤ)) * (4 * a) ^ 2) * a ^ j =
      16 * B * a ^ k := by
  calc
    _ = 16 * B * (a ^ ((k : ℤ) - 2 - (j : ℤ)) * a ^ (2 : ℤ) * a ^ (j : ℤ)) := by
      simp only [zpow_natCast, show a ^ (2 : ℤ) = a ^ (2 : ℕ) from zpow_natCast a 2]
      ring
    _ = _ := by
      rw [← zpow_add₀ ha.ne', ← zpow_add₀ ha.ne']
      rw [show (k : ℤ) - 2 - (j : ℤ) + 2 + (j : ℤ) = (k : ℤ) by ring, zpow_natCast]

private theorem annulusMomentComparison {a D R s X : ℝ} (N : ℕ)
    (ha : 0 < a) (hR : 0 ≤ R) (hX : 0 ≤ X) (hRs : R ≤ 2 * s)
    (h₀ : X ≤ D) (hN : (a * s) ^ N * X ≤ D) :
    X ≤ 3 ^ N * D / (1 + a * R) ^ N := by
  apply (le_div_iff₀ (by positivity : 0 < (1 + a * R) ^ N)).mpr
  have hp : 1 + a * R ≤ 3 * max 1 (a * s) := by
    have hh := mul_le_mul_of_nonneg_left hRs ha.le
    have h₁ := le_max_left (1 : ℝ) (a * s)
    have h₂ := le_max_right (1 : ℝ) (a * s)
    linarith
  calc
    X * (1 + a * R) ^ N ≤ X * (3 * max 1 (a * s)) ^ N := by gcongr
    _ = 3 ^ N * (max 1 (a * s) ^ N * X) := by rw [mul_pow]; ring
    _ ≤ 3 ^ N * D := by
      gcongr
      rcases le_total (a * s) 1 with h | h
      · simpa only [max_eq_left h, one_pow, one_mul] using h₀
      · simpa only [max_eq_right h] using hN

private theorem annulusRawDecay {N k : ℕ} {a B : ℝ} (ha : 0 < a) (hB : 0 ≤ B)
    {f : Momentum → ℂ} (hf : ContDiff ℝ N f) (hp : FacePeriodic f)
    (hs : ∀ p ∈ cube Real.pi, 2 * a < ‖p‖ → f p = 0)
    (hb : ∀ j ≤ N, ∀ p ∈ cube Real.pi,
      ‖iteratedFDeriv ℝ j f p‖ ≤ B * a ^ ((k : ℤ) - 2 - (j : ℤ))) (z : Lattice) :
    ‖rawCoeff f z‖ ≤ 3 ^ N * (16 * B * a ^ k) / (1 + a * latticeRadius z) ^ N := by
  have hL (j : ℕ) (hj : j ≤ N) := annulusIntegralBound hf hj ha
    (show 0 ≤ B * a ^ ((k : ℤ) - 2 - (j : ℤ)) by positivity) hs (hb j hj)
  obtain ⟨i, hi⟩ := exists_large_coordinate z
  apply annulusMomentComparison N ha (radius_nonneg z) (norm_nonneg _) hi
  · have h := hL 0 (Nat.zero_le _)
    simp only [norm_iteratedFDeriv_zero] at h
    have he := annulusScale ha (B := B) k 0
    rw [pow_zero, mul_one] at he
    exact (rawCoeff_norm_le f z).trans (h.trans_eq he)
  · have h := (rawCoeff_moment_bound (fun _ _ => hf.contDiffAt) hp z i).trans (hL N le_rfl)
    rw [mul_pow, mul_assoc]
    exact (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq
      ((mul_comm _ _).trans (annulusScale ha k N))

theorem FourierAnnulus.proof : FourierAnnulus.Stmt := by
  intro N hN
  let C : ℝ := ((2 * Real.pi) ^ 2)⁻¹ * 3 ^ N * 16
  have hC : 0 < C := by positivity
  refine ⟨C, hC, ?_⟩
  intro k a B ha _ hB f hf hp hs hb
  have hdecay (z : Lattice) : ‖planeCoeff f z‖ ≤
      C * B * a ^ k / (1 + a * latticeRadius z) ^ N := by
    rw [planeCoeff_eq_raw, norm_smul, Real.norm_of_nonneg (by positivity)]
    calc
      _ ≤ ((2 * Real.pi) ^ 2)⁻¹ *
          (3 ^ N * (16 * B * a ^ k) / (1 + a * latticeRadius z) ^ N) := by
        gcongr
        exact annulusRawDecay ha hB hf (facePeriodic_of_update hp)
          (fun p h => hs p (mem_cube.mp h))
          (fun j hj p h => hb j hj p (mem_cube.mp h)) z
      _ = _ := by dsimp only [C]; ring
  refine ⟨hdecay, ?_⟩
  exact ((summable_shifted_radius_pow N hN ha).mul_left (C * B * a ^ k)).of_nonneg_of_le
    (fun _ => norm_nonneg _) fun z => by simpa only [div_eq_mul_inv] using hdecay z

end SigmaModel.Bg
