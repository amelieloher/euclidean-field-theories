module

public import KPZ.Statements.Sec08.Disk
import KPZ.Proofs.DiskProblem.Matching
import KPZ.Proofs.DiskProblem.Variational
import Mathlib.Analysis.Analytic.Constructions

/-!
# Proposition 5.4, the disk problem

The radial integral equation gives the solution and its flux. Matching the
logarithmic tail to the unit circle sets the reference coupling. The minimum
over disk jets is certified by the ground state identity.
-/

open Filter Laplacian MeasureTheory Set
open scoped ContDiff

namespace KPZ

open DiskProblem

private theorem pairPotential_one (η : Mollifier) (v : ℝ) (x : Plane) :
    pairPotential η 1 v x = v * η.autocorr x := by
  simp only [pairPotential, rescale, one_pow, inv_one, one_smul, one_mul]

private theorem cutoffFlux_disk (η : Mollifier) (v : ℝ) :
    (∫ x, pairPotential η 1 v x * cutoffSolution η v x ∂diskVolume) = cutoffFlux η v := by
  rw [integral_pairPotential_disk η (by norm_num : (0 : ℝ) < 1) le_rfl, cutoffFlux_eq]
  simp_rw [pairPotential_one, mul_assoc]
  exact integral_const_mul _ _

private theorem cutoff_signed_minimum (η : Mollifier) {v : ℝ}
    (hv : ‖v‖ * ‖potentialProfile η‖ < 1 / 4) :
    cutoffCoupling η v = cutoffFlux η v ∧
      diskEnergy η 1 v (cutoffSolution η v) = -cutoffFlux η v ∧
      ∃ q₀ ∈ closure smoothDiskJets,
        (q₀.1 : Plane → ℝ) =ᵐ[diskVolume] (fun x => cutoffSolution η v x - 1) ∧
        (q₀.2 : Plane → Plane) =ᵐ[diskVolume] gradient (cutoffSolution η v) ∧
        ∀ q ∈ closure smoothDiskJets, -cutoffFlux η v ≤ diskJetEnergy η 1 v q := by
  have ht := norm_scaledProfileOperator_le (potentialProfile η) v
  have hhalf : ‖scaledProfileOperator (potentialProfile η) v‖ ≤ 1 / 2 :=
    ht.trans (hv.le.trans (by norm_num))
  have hone : ‖scaledProfileOperator (potentialProfile η) v‖ < 1 :=
    hhalf.trans_lt (by norm_num)
  have hpos (x : Plane) (hx : ‖x‖ < 1) : 1 / 2 ≤ cutoffSolution η v x := by
    have hh := norm_cutoffSolution_sub_one_le η hhalf x hx.le
    rw [Real.norm_eq_abs, abs_le] at hh
    linarith only [hh.1, hv]
  have heq (x : Plane) (_hx : ‖x‖ < 1) :
      Δ (cutoffSolution η v) x + pairPotential η 1 v x * cutoffSolution η v x = 0 := by
    rw [pairPotential_one]
    exact laplacian_cutoffSolution η hone x
  obtain ⟨hu, he, q₀, hq₀, hval, hgrad, _, hmin⟩ :=
    disk_minimum_of_solution η 1 v (contDiff_cutoffSolution η hone)
      (cutoffSolution_boundary η v) (by norm_num : (0 : ℝ) < 1 / 2) hpos heq
  rw [cutoffFlux_disk η v] at hu he hmin
  exact ⟨hu, he, q₀, hq₀, hval, hgrad, fun q hq => (hmin q hq).1⟩

private theorem diskEnergy_one_antitone (η : Mollifier) (v w : ℝ) (hvw : v ≤ w)
    {f : Plane → ℝ} (hf : ContDiff ℝ 1 f) :
    diskEnergy η 1 w f ≤ diskEnergy η 1 v f := by
  unfold diskEnergy
  simp_rw [pairPotential_one]
  change (∫ x, (‖gradient f x‖ ^ 2 - w * η.autocorr x * f x ^ 2) ∂diskVolume) ≤
    ∫ x, (‖gradient f x‖ ^ 2 - v * η.autocorr x * f x ^ 2) ∂diskVolume
  have hi (a : ℝ) : Integrable (fun x => ‖gradient f x‖ ^ 2 - a * η.autocorr x * f x ^ 2)
      diskVolume :=
    integrable_disk_of_continuous (((continuous_diskGradient hf).norm.pow 2).sub
      ((continuous_const.mul (contDiff_diskAutocorr η).continuous).mul (hf.continuous.pow 2)))
  apply integral_mono (hi w) (hi v)
  intro x
  dsimp only
  exact sub_le_sub_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hvw (diskAutocorr_nonneg η x)) (sq_nonneg _)) _

private theorem cutoffCoupling_le (η : Mollifier) {v w : ℝ} (hvw : v ≤ w)
    (hv : ‖v‖ * ‖potentialProfile η‖ < 1 / 4)
    (hw : ‖w‖ * ‖potentialProfile η‖ < 1 / 4) :
    cutoffCoupling η v ≤ cutoffCoupling η w := by
  obtain ⟨hcv, hev, qv, hqv, hv₀, hv₁, _⟩ := cutoff_signed_minimum η hv
  obtain ⟨hcw, _, qw, hqw, _, _, hmw⟩ := cutoff_signed_minimum η hw
  have ht := (norm_scaledProfileOperator_le (potentialProfile η) v).trans_lt
    (hv.trans (by norm_num : (1 / 4 : ℝ) < 1))
  have hE := diskJetEnergy_eq_diskEnergy η 1 w qv hv₀ hv₁
  rw [hcv, hcw]
  apply neg_le_neg_iff.mp
  calc
    -cutoffFlux η w ≤ diskJetEnergy η 1 w qv := hmw qv hqv
    _ = diskEnergy η 1 w (cutoffSolution η v) := hE
    _ ≤ diskEnergy η 1 v (cutoffSolution η v) :=
      diskEnergy_one_antitone η v w hvw ((contDiff_infty.mp (contDiff_cutoffSolution η ht)) 1)
    _ = -cutoffFlux η v := hev

private theorem small_coupling (η : Mollifier) {v : ℝ}
    (hv₀ : 0 ≤ v) (hv : v ≤ (8 * (1 + ‖potentialProfile η‖))⁻¹) :
    ‖v‖ * ‖potentialProfile η‖ < 1 / 4 := by
  let M := ‖potentialProfile η‖
  have hM : 0 ≤ M := norm_nonneg _
  have hB : 0 < 8 * (1 + M) := by positivity
  have ht : v * (8 * (1 + M)) ≤ 1 :=
    (le_div_iff₀ hB).mp (by simpa only [one_div] using hv)
  rw [Real.norm_of_nonneg hv₀]
  change v * M < 1 / 4
  linarith only [ht, hv₀]

private theorem analytic_cutoffCoupling (η : Mollifier) {v : ℝ}
    (hv : ‖v‖ * ‖potentialProfile η‖ < 1 / 4) :
    AnalyticAt ℝ (cutoffCoupling η) v := by
  apply (analyticAt_cutoffFlux η (hv.trans (by norm_num))).congr
  have hc : Continuous (fun t : ℝ => ‖t‖ * ‖potentialProfile η‖) :=
    continuous_norm.mul continuous_const
  filter_upwards [hc.continuousAt.eventually_lt continuousAt_const hv] with t ht
  exact (cutoff_signed_minimum η ht).1.symm

/-- Proposition 5.4, the disk problem. -/
public theorem diskProblem : DiskProblem.Stmt := by
  intro η
  let v₁ : ℝ := (8 * (1 + ‖potentialProfile η‖))⁻¹
  let C : ℝ := 1 + 2 * ‖potentialProfile η‖
  have hv₁ : 0 < v₁ := by unfold v₁; positivity
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨v₁, C, hv₁, hC, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv
    exact analytic_cutoffCoupling η (small_coupling η hv.1 hv.2)
  · have h : ‖(0 : ℝ)‖ * ‖potentialProfile η‖ < 1 / 4 := by norm_num
    rw [(cutoff_signed_minimum η h).1, cutoffFlux_eq, zero_mul]
  · intro v hv w hw hvw
    exact cutoffCoupling_le η hvw (small_coupling η hv.1 hv.2) (small_coupling η hw.1 hw.2)
  · intro v hv
    have hs := small_coupling η hv.1 hv.2
    have ht := (norm_scaledProfileOperator_le (potentialProfile η) v).trans
      (hs.le.trans (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2))
    rw [(cutoff_signed_minimum η hs).1]
    have hb := cutoffFlux_bounds η hv.1 ht
    have hC' : 2 * ‖potentialProfile η‖ ≤ C := le_add_of_nonneg_left zero_le_one
    exact ⟨hb.1, hb.2.trans (add_le_add_right
      (mul_le_mul_of_nonneg_right hC' (sq_nonneg v)) v)⟩
  · intro v hv₀ hv₁' d hd hd₁ hcondition
    have hs := small_coupling η hv₀.le hv₁'
    have hhalf := (norm_scaledProfileOperator_le (potentialProfile η) v).trans
      (hs.le.trans (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2))
    have ht := hhalf.trans_lt (by norm_num : (1 / 2 : ℝ) < 1)
    have hcut := (cutoff_signed_minimum η hs).1
    have ha := hv₀.trans_le (cutoffFlux_bounds η hv₀.le hhalf).1
    have h : diskLogScale d < 1 / cutoffFlux η v := by
      rwa [diskLogScale_eq, ← hcut]
    let χ := matchedSolution η d v
    let u := matchedCoupling (cutoffFlux η v) d
    have hχ := contDiff_matchedSolution η ht d
    have hlog (z : Plane) (hz : d ≤ ‖z‖) :
        χ z = 1 + u / (2 * Real.pi) * Real.log (1 / ‖z‖) :=
      matchedSolution_log η ht hd ha h z hz
    have hχb (z : Plane) (hz : ‖z‖ = 1) : χ z = 1 := by
      rw [hlog z (hz ▸ hd₁), hz, div_self one_ne_zero, Real.log_one, mul_zero, add_zero]
    have hχpos (z : Plane) (hz : ‖z‖ < 1) : 1 ≤ χ z :=
      one_le_matchedSolution η hd hd₁ hv₀.le hhalf ha h z hz.le
    have hχeq (z : Plane) (_ : ‖z‖ < 1) :
        Δ χ z + pairPotential η d v z * χ z = 0 :=
      laplacian_matchedSolution η ht d z
    have hflux : (∫ z, pairPotential η d v z * χ z) = u :=
      integral_matchedSolution η hd ha h
    obtain ⟨hreference, he, hjet⟩ :=
      disk_minimum_of_solution η d v hχ hχb zero_lt_one hχpos hχeq
    rw [integral_pairPotential_disk η hd hd₁ χ, hflux] at hreference he hjet
    dsimp only
    rw [hreference, hcut]
    refine ⟨?_, χ, hχ, matchedSolution_radial η d v, hχb, he, hjet, hχeq, hflux, ?_, ?_, ?_⟩
    · exact (one_div_matchedCoupling (cutoffFlux η v) d).trans (by rw [diskLogScale_eq])
    · intro z hz _
      rw [max_eq_left hz]
      exact hlog z hz
    · intro z hz
      have hk : matchedFactor (cutoffFlux η v) d = 1 + u / (2 * Real.pi) * Real.log (1 / max d d) := by
        simp only [u, max_self, matchedFactor_eq, diskLogScale_eq, div_eq_mul_inv, mul_assoc]
      have hinner := matchedSolution_inner η hd hd₁ hv₀.le hhalf h z hz
      rw [hk] at hinner
      refine ⟨hinner.1, hinner.2.trans ?_⟩
      apply mul_le_mul_of_nonneg_right
      · unfold C
        linarith only [hv₀]
      · rw [← hk]
        exact zero_le_one.trans (one_le_matchedFactor hd hd₁ h)
    · exact norm_mul_gradient_matchedSolution η hd hd₁ hv₀.le hhalf ha h

end KPZ
