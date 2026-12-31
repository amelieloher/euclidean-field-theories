module

public import SigmaModel.Proofs.Bg.Lattice.GreenBounds.IntegrationByParts
public import SigmaModel.Proofs.Bg.Lattice.GreenBounds.RadiusSummability
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The Fourier estimate on a smooth annulus

The integrations by parts at L2578 use the two-dimensional volume of the
support and a coordinate of the lattice frequency of maximal magnitude.
-/

public section

open MeasureTheory Set
open scoped Topology

namespace SigmaModel.Bg.GreenBounds

private theorem scaled_interior_ae :
    ∀ᵐ u ∂(volume : Measure (Fin 2 → ℝ)), u ∈ unitMomentumCube →
      ∀ i, |2 * Real.pi * u i| < Real.pi := by
  let X : Set (Fin 2 → ℝ) := univ.pi (fun _ => Ioo (-1 / 2 : ℝ) (1 / 2))
  have hX : X =ᵐ[volume] unitMomentumCube := Measure.univ_pi_Ioo_ae_eq_Icc
  filter_upwards [hX] with u hu hU i
  have hi : u i ∈ Ioo (-1 / 2 : ℝ) (1 / 2) :=
    (mem_pi.mp (hu.mpr hU)) i (mem_univ i)
  rw [abs_mul, abs_of_nonneg (by positivity)]
  have hi' : |u i| < 1 / 2 := abs_lt.mpr ⟨by linarith [hi.1], hi.2⟩
  nlinarith only [mul_lt_mul_of_pos_left hi' (show 0 < 2 * Real.pi by positivity)]

private theorem iterate_zero_outside {a : ℝ} {f : (Fin 2 → ℝ) → ℂ}
    (hsupp : ∀ p, (∀ i, |p i| ≤ Real.pi) → 2 * a < ‖p‖ → f p = 0)
    (p : Fin 2 → ℝ) (hp : ∀ i, |p i| < Real.pi) (ha : 2 * a < ‖p‖) (j : ℕ) :
    iteratedFDeriv ℝ j f p = 0 := by
  have hpi (i : Fin 2) : ∀ᶠ q in 𝓝 p, |q i| < Real.pi :=
    ((continuous_apply i).abs.continuousAt.eventually_lt continuousAt_const (hp i))
  have hP : ∀ᶠ q in 𝓝 p, 2 * a < ‖q‖ :=
    continuousAt_const.eventually_lt continuous_norm.continuousAt ha
  have heq : f =ᶠ[𝓝 p] 0 := by
    filter_upwards [Filter.eventually_all.mpr hpi, hP] with q hq hqa
    exact hsupp q (fun i => (hq i).le) hqa
  rw [heq.iteratedFDeriv ℝ j |>.eq_of_nhds]
  simp

private theorem annulus_integral_iterated (j : ℕ) (a M : ℝ)
    (ha : 0 < a) (ha₁ : a ≤ 1) (hM : 0 ≤ M) (f : (Fin 2 → ℝ) → ℂ)
    (hsupp : ∀ p, (∀ i, |p i| ≤ Real.pi) → 2 * a < ‖p‖ → f p = 0)
    (hbound : ∀ p, (∀ i, |p i| ≤ Real.pi) → ‖iteratedFDeriv ℝ j f p‖ ≤ M) :
    (∫ u in unitMomentumCube, ‖iteratedFDeriv ℝ j f (fun i => 2 * Real.pi * u i)‖) ≤
      a ^ 2 * M := by
  let r : ℝ := a / Real.pi
  let U : Set (Fin 2 → ℝ) := Icc (fun _ => -r) (fun _ => r)
  let P (u : Fin 2 → ℝ) (i : Fin 2) := 2 * Real.pi * u i
  let F (u : Fin 2 → ℝ) := ‖iteratedFDeriv ℝ j f (P u)‖
  have hr : 0 < r := div_pos ha Real.pi_pos
  have hr₂ : r ≤ 1 / 2 := (div_le_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_gt_three])
  have hsub : U ⊆ unitMomentumCube :=
    Icc_subset_Icc (fun _ => by linarith) (fun _ => hr₂)
  have hint : (∫ u in unitMomentumCube, F u) = ∫ u in U, F u := by
    refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Icc.nullMeasurableSet hsub ?_
    filter_upwards [scaled_interior_ae] with u hu hU
    have hpu : 2 * a < ‖P u‖ := by
      by_contra! hn
      have hn' := (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 2 * a)).mp hn
      apply hU.2
      refine ⟨fun i => ?_, fun i => ?_⟩
      all_goals
        have hi := hn' i
        change |2 * Real.pi * u i| ≤ 2 * a at hi
        rw [abs_mul, abs_of_nonneg (by positivity)] at hi
        have habs : |u i| ≤ r :=
          (le_div_iff₀ Real.pi_pos).mpr (by nlinarith only [hi])
        first | exact (abs_le.mp habs).1 | exact (abs_le.mp habs).2
    exact norm_eq_zero.mpr (iterate_zero_outside hsupp (P u) (hu hU.1) hpu j)
  change (∫ u in unitMomentumCube, F u) ≤ _
  rw [hint]
  have hV : volume.real U = (2 * r) ^ 2 := by
    rw [measureReal_def]
    change (volume (Icc (fun _ : Fin 2 => -r) (fun _ => r))).toReal = _
    rw [Real.volume_Icc_pi]
    simp [sub_neg_eq_add, ← two_mul, hr.le]
  have hFU : ∀ u ∈ U, F u ≤ M := by
    intro u hu
    apply hbound
    intro i
    change |2 * Real.pi * u i| ≤ Real.pi
    rw [abs_mul, abs_of_nonneg (by positivity)]
    have h := (abs_le.mpr ⟨hu.1 i, hu.2 i⟩).trans hr₂
    nlinarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ 2 * Real.pi by positivity)]
  calc
    _ ≤ ‖∫ u in U, F u‖ := le_abs_self _
    _ ≤ M * volume.real U := by
      apply norm_setIntegral_le_of_norm_le_const isCompact_Icc.measure_lt_top
      intro u hu
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      exact hFU u hu
    _ ≤ _ := by
      rw [hV, mul_comm M]
      have : 2 * r ≤ a := by
        dsimp [r]
        rw [← mul_div_assoc, div_le_iff₀ Real.pi_pos]
        nlinarith only [mul_le_mul_of_nonneg_right (show 2 ≤ Real.pi by linarith
          [Real.pi_gt_three]) ha.le]
      gcongr

private theorem largest_coord (z : Lattice) :
    ∃ i, latticeRadius z ≤ 2 * |(z i : ℝ)| := by
  have hs : latticeRadius z ^ 2 = (z 0 : ℝ) ^ 2 + (z 1 : ℝ) ^ 2 := by
    simp [latticeRadius, PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, Fin.sum_univ_two, sq_abs]
  have h (i j : Fin 2) (hij : |(z i : ℝ)| ≤ |(z j : ℝ)|) :
      (z i : ℝ) ^ 2 ≤ (z j : ℝ) ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hij 2
  by_cases hz : |(z 0 : ℝ)| ≤ |(z 1 : ℝ)|
  · refine ⟨1, le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_⟩
    rw [hs, mul_pow, sq_abs]
    nlinarith only [h 0 1 hz, sq_nonneg (z 1 : ℝ)]
  · refine ⟨0, le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_⟩
    rw [hs, mul_pow, sq_abs]
    nlinarith only [h 1 0 (le_of_not_ge hz), sq_nonneg (z 0 : ℝ)]

private theorem annulus_integral_pow (j k : ℕ) (a B : ℝ)
    (ha : 0 < a) (ha₁ : a ≤ 1) (hB : 0 ≤ B) (f : (Fin 2 → ℝ) → ℂ)
    (hsupp : ∀ p, (∀ i, |p i| ≤ Real.pi) → 2 * a < ‖p‖ → f p = 0)
    (hbound : ∀ p, (∀ i, |p i| ≤ Real.pi) →
      ‖iteratedFDeriv ℝ j f p‖ ≤ B * a ^ ((k : ℤ) - 2 - (j : ℤ))) :
    (∫ u in unitMomentumCube, ‖iteratedFDeriv ℝ j f (fun i => 2 * Real.pi * u i)‖) ≤
      B * a ^ ((k : ℤ) - (j : ℤ)) := by
  convert annulus_integral_iterated j a _ ha ha₁ (by positivity) f hsupp hbound using 1
  rw [mul_left_comm, ← zpow_natCast a 2, ← zpow_add₀ ha.ne']
  congr 2
  omega

/-- The coefficient bound in the annular estimate at L2578. -/
theorem annulus_coeff_bound (N k : ℕ) (a B : ℝ) (ha : 0 < a) (ha₁ : a ≤ 1) (hB : 0 ≤ B)
    (f : (Fin 2 → ℝ) → ℂ) (hf : ContDiff ℝ N f)
    (hper : ∀ i p, f (Function.update p i (p i + 2 * Real.pi)) = f p)
    (hsupp : ∀ p, (∀ i, |p i| ≤ Real.pi) → 2 * a < ‖p‖ → f p = 0)
    (hbound : ∀ j ≤ N, ∀ p, (∀ i, |p i| ≤ Real.pi) →
      ‖iteratedFDeriv ℝ j f p‖ ≤ B * a ^ ((k : ℤ) - 2 - (j : ℤ))) (z : Lattice) :
    ‖planeCoeff f z‖ ≤ 4 ^ N * B * a ^ k / (1 + a * latticeRadius z) ^ N := by
  have hR := latticeRadius_nonneg z
  apply (le_div_iff₀ (by positivity)).mpr
  by_cases hz : a * latticeRadius z ≤ 1
  · have hzero := annulus_integral_pow 0 k a B ha ha₁ hB f hsupp
      (hbound 0 (Nat.zero_le _))
    simp only [norm_iteratedFDeriv_zero, Int.natCast_zero, sub_zero, zpow_natCast] at hzero
    have h := (planeCoeff_norm_le f z).trans hzero
    calc
      _ ≤ (B * a ^ k) * 4 ^ N := by
        apply mul_le_mul h _ (by positivity) (by positivity)
        exact pow_le_pow_left₀ (by positivity) (by linarith) N
      _ = _ := by ring
  · obtain ⟨i, hi⟩ := largest_coord z
    have hsmall : 1 < a * latticeRadius z := lt_of_not_ge hz
    have hzi : z i ≠ 0 := by
      intro ht
      simp only [ht, Int.cast_zero, abs_zero, mul_zero] at hi
      nlinarith only [mul_nonpos_of_nonneg_of_nonpos ha.le hi, hsmall]
    have hN := annulus_integral_pow N k a B ha ha₁ hB f hsupp (hbound N le_rfl)
    have h := (planeCoeff_mul_coord_pow_le N f hf hper z i hzi).trans hN
    have hbase : 1 + a * latticeRadius z ≤ (4 * a) * |(z i : ℝ)| := by
      nlinarith only [hsmall, mul_le_mul_of_nonneg_left hi ha.le]
    calc
      _ ≤ ‖planeCoeff f z‖ * ((4 * a) * |(z i : ℝ)|) ^ N :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase _) (norm_nonneg _)
      _ = (4 * a) ^ N * (|(z i : ℝ)| ^ N * ‖planeCoeff f z‖) := by rw [mul_pow]; ring
      _ ≤ (4 * a) ^ N * (B * a ^ ((k : ℤ) - (N : ℤ))) :=
        mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by
        rw [mul_pow]
        calc
          _ = 4 ^ N * B * (a ^ N * a ^ ((k : ℤ) - (N : ℤ))) := by ring
          _ = _ := by
            rw [← zpow_natCast a N, ← zpow_add₀ ha.ne', show (N : ℤ) + (k - N : ℤ) = k by omega,
              zpow_natCast]

/-- Absolute summability for the annuli used with Poisson summation. -/
theorem annulus_coeff_summable (N k : ℕ) (hN : 4 ≤ N) (a B : ℝ)
    (ha : 0 < a) (ha₁ : a ≤ 1) (hB : 0 ≤ B)
    (f : (Fin 2 → ℝ) → ℂ) (hf : ContDiff ℝ N f)
    (hper : ∀ i p, f (Function.update p i (p i + 2 * Real.pi)) = f p)
    (hsupp : ∀ p, (∀ i, |p i| ≤ Real.pi) → 2 * a < ‖p‖ → f p = 0)
    (hbound : ∀ j ≤ N, ∀ p, (∀ i, |p i| ≤ Real.pi) →
      ‖iteratedFDeriv ℝ j f p‖ ≤ B * a ^ ((k : ℤ) - 2 - (j : ℤ))) :
    Summable (fun z => ‖planeCoeff f z‖) := by
  have hs := (summable_inverse_radius hN).mul_left (4 ^ N * B * a ^ k / a ^ N)
  refine hs.of_nonneg_of_le (fun _ => norm_nonneg _) fun z => ?_
  apply (annulus_coeff_bound N k a B ha ha₁ hB f hf hper hsupp hbound z).trans
  have hR := latticeRadius_nonneg z
  change _ ≤ 4 ^ N * B * a ^ k / a ^ N * (1 / (1 + latticeRadius z) ^ N)
  rw [div_mul_div_comm, mul_one, ← mul_pow]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_left₀ (by positivity) (by linarith only [ha₁]) _)

/-- The normalized integral of the norm has the volume factor of an annulus. -/
theorem annulus_integral_norm_le (k : ℕ) (a B : ℝ) (ha : 0 < a) (ha₁ : a ≤ 1) (hB : 0 ≤ B)
    (f : (Fin 2 → ℝ) → ℂ)
    (hsupp : ∀ p, (∀ i, |p i| ≤ Real.pi) → 2 * a < ‖p‖ → f p = 0)
    (hbound : ∀ p, (∀ i, |p i| ≤ Real.pi) → ‖f p‖ ≤ B * a ^ ((k : ℤ) - 2)) :
    (∫ u in unitMomentumCube, ‖f (fun i => 2 * Real.pi * u i)‖) ≤ B * a ^ k := by
  simpa only [norm_iteratedFDeriv_zero, Int.natCast_zero, sub_zero, zpow_natCast] using
    annulus_integral_pow 0 k a B ha ha₁ hB f hsupp (fun p hp => by
      simpa only [norm_iteratedFDeriv_zero, Int.natCast_zero, sub_zero] using hbound p hp)

private theorem integral_cube_le_bound (F : (Fin 2 → ℝ) → ℝ) (hF : Continuous F)
    (B : ℝ) (hB : ∀ p ∈ unitMomentumCube, F p ≤ B) :
    (∫ p in unitMomentumCube, F p) ≤ B := by
  have hV : (volume.restrict unitMomentumCube).real Set.univ = 1 := by
    rw [measureReal_def, Measure.restrict_apply_univ, unitMomentumCube, Real.volume_Icc_pi]
    norm_num
  have hI : IntegrableOn F unitMomentumCube :=
    hF.continuousOn.integrableOn_compact isCompact_Icc
  have hc : IntegrableOn (fun _ : Fin 2 → ℝ => B) unitMomentumCube :=
    integrableOn_const isCompact_Icc.measure_lt_top.ne
  refine (integral_mono_ae hI hc ?_).trans_eq ?_
  · exact (ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall hB)
  · rw [integral_const, hV, one_smul]

/-- The analogous Fourier estimate for the smooth part of the symbol away from zero. -/
theorem smooth_periodic_coeff_bound (N : ℕ) (hN : 4 ≤ N)
    (f : (Fin 2 → ℝ) → ℂ) (hf : ContDiff ℝ N f)
    (hper : ∀ i p, f (Function.update p i (p i + 2 * Real.pi)) = f p) :
    ∃ C : ℝ, 0 < C ∧ (∀ z, ‖planeCoeff f z‖ ≤ C / (1 + latticeRadius z) ^ N) ∧
      Summable (fun z => ‖planeCoeff f z‖) := by
  let P (u : Fin 2 → ℝ) (i : Fin 2) := 2 * Real.pi * u i
  have hP : Continuous P := continuous_pi fun _ => continuous_const.mul (continuous_apply _)
  have hF := hf.continuous.comp hP
  have hD := (hf.continuous_iteratedFDeriv (by rfl)).comp hP
  obtain ⟨B₀, h₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hF.continuousOn
  obtain ⟨B₁, h₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hD.continuousOn
  let B := 1 + |B₀| + |B₁|
  have hB : 0 < B := by dsimp [B]; positivity
  have hI₀ := integral_cube_le_bound _ hF.norm B₀ h₀
  have hI₁ := integral_cube_le_bound _ hD.norm B₁ h₁
  have hI₀B : B₀ ≤ B := by dsimp [B]; linarith [le_abs_self B₀, abs_nonneg B₁]
  have hI₁B : B₁ ≤ B := by dsimp [B]; linarith [le_abs_self B₁, abs_nonneg B₀]
  let C := (4 : ℝ) ^ N * B
  have hC : 0 < C := by dsimp [C]; positivity
  have h (z : Lattice) : ‖planeCoeff f z‖ ≤ C / (1 + latticeRadius z) ^ N := by
    have hR := latticeRadius_nonneg z
    apply (le_div_iff₀ (by positivity)).mpr
    by_cases hz : latticeRadius z ≤ 1
    · have h := ((planeCoeff_norm_le f z).trans hI₀).trans hI₀B
      change _ ≤ (4 : ℝ) ^ N * B
      rw [mul_comm (4 ^ N) B]
      exact mul_le_mul h (pow_le_pow_left₀ (by positivity) (by linarith) _)
        (by positivity) hB.le
    · obtain ⟨i, hi⟩ := largest_coord z
      have hzi : z i ≠ 0 := by
        intro ht
        simp only [ht, Int.cast_zero, abs_zero, mul_zero] at hi
        linarith only [hi, lt_of_not_ge hz]
      have hbase : 1 + latticeRadius z ≤ 4 * |(z i : ℝ)| := by
        linarith only [lt_of_not_ge hz, hi]
      calc
        _ ≤ ‖planeCoeff f z‖ * (4 * |(z i : ℝ)|) ^ N :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase _) (norm_nonneg _)
        _ = 4 ^ N * (|(z i : ℝ)| ^ N * ‖planeCoeff f z‖) := by rw [mul_pow]; ring
        _ ≤ C := mul_le_mul_of_nonneg_left
          (((planeCoeff_mul_coord_pow_le N f hf hper z i hzi).trans hI₁).trans hI₁B)
          (by positivity)
  refine ⟨C, hC, h, ((summable_inverse_radius hN).mul_left C).of_nonneg_of_le
    (fun _ => norm_nonneg _) fun z => ?_⟩
  simpa only [mul_one_div] using h z

end SigmaModel.Bg.GreenBounds
