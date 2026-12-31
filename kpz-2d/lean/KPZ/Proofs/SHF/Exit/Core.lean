module

public import KPZ.Proofs.SHF.Exit.Local
public import KPZ.Proofs.SHF.Exit.Torus
import KPZ.Proofs.SHF.Exit.Invariance
import KPZ.Proofs.SHF.Exit.Algebra
import KPZ.Proofs.Foundations.NoiseLaws.NoiseIndependence
import KPZ.Proofs.Foundations.TwoEnded
import KPZ.Proofs.Sanity

/-!
# Proposition 7.2 of the SHF paper: the core of Steps 2 and 3

For fixed `(d, v)`, a regular white noise and `T ≥ 2`: if `A ≥ 4`, the gains at `0` and at `z`
(`|z| = 3q`, `q ≥ 1 ≥ d`) are within `A/4` in `L²` (Step 1, a hypothesis here) and have fourth
moments at most `(C₄ A)⁴`, then the path leaves the disk `B̄(0, q)` during `[1, T-1]` with
probability at least `1/(1600 (1 + k²))`, for any `k` with `400 C₄⁴ ≤ k²` (`exit_core`).
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace KPZ.SHF.ExitProof

/-- The arithmetic of the error of Step 2: with truncation level `L = kA`,
`(2/L²) E U⁴ + 8(1 + L²) φ ≤ (A/10)²`. -/
private theorem step2_arith {A k C₄ φ U4 : ℝ} (hA1 : 1 ≤ A) (hk : 0 < k) (hC₄ : 0 < C₄)
    (hk2 : 400 * C₄ ^ 4 ≤ k ^ 2) (hφ0 : 0 ≤ φ) (hφ : φ ≤ 1 / (1600 * (1 + k ^ 2)))
    (hU4 : U4 ≤ (C₄ * A) ^ 4) :
    (2 / (k * A) ^ 2) * U4 + 8 * (1 + (k * A) ^ 2) * φ ≤ (A / 10) ^ 2 := by
  have hA0 : 0 < A := by linarith
  have e1 : (2 / (k * A) ^ 2) * U4 ≤ A ^ 2 / 200 := by
    have h1 : (2 / (k * A) ^ 2) * U4 ≤ (2 / (k * A) ^ 2) * (C₄ * A) ^ 4 :=
      mul_le_mul_of_nonneg_left hU4 (by positivity)
    have h2 : (2 / (k * A) ^ 2) * (C₄ * A) ^ 4 = 2 * C₄ ^ 4 * A ^ 2 / k ^ 2 := by
      field_simp
    have h3 : 2 * C₄ ^ 4 * A ^ 2 / k ^ 2 ≤ A ^ 2 / 200 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have hA2 : 0 ≤ A ^ 2 := sq_nonneg A
      nlinarith
    linarith
  have e2 : 8 * (1 + (k * A) ^ 2) * φ ≤ A ^ 2 / 200 := by
    have hA2 : 1 ≤ A ^ 2 := one_le_pow₀ hA1
    have hL2 : 1 + (k * A) ^ 2 ≤ (1 + k ^ 2) * A ^ 2 := by nlinarith [sq_nonneg k]
    have h1 : 8 * (1 + (k * A) ^ 2) * φ ≤ 8 * ((1 + k ^ 2) * A ^ 2) * (1 / (1600 * (1 + k ^ 2))) :=
      mul_le_mul (by linarith) hφ hφ0 (by positivity)
    have h2 : 8 * ((1 + k ^ 2) * A ^ 2) * (1 / (1600 * (1 + k ^ 2))) = A ^ 2 / 200 := by
      field_simp
      ring
    linarith
  have : (A / 10) ^ 2 = A ^ 2 / 200 + A ^ 2 / 200 := by ring
  linarith

/-- The mean of a centred variable is zero. -/
private theorem integral_sub_mean {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : Integrable f P) :
    ∫ ω, (f ω - ∫ ω', f ω' ∂P) ∂P = 0 := by
  rw [integral_sub hf (integrable_const _), integral_const]
  simp

/-- The two slabs over disks of radius `q + d/8` about `0` and about `z`, `|z| = 3q`, `q > d/4`,
are disjoint. -/
private theorem region_disjoint {d T q : ℝ} {z : Plane} (hq : d / 4 < q) (hz : ‖z‖ = 3 * q) :
    DisjointPaths.region ⊤ d 0 T 0 q ∩ DisjointPaths.region ⊤ d 0 T z q = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro p ⟨⟨-, h0⟩, ⟨-, hzp⟩⟩
  rw [torusNorm_top, sub_zero] at h0
  rw [torusNorm_top] at hzp
  have := norm_sub_le p.2 (p.2 - z)
  rw [sub_sub_cancel] at this
  linarith

/-- Functions of the noise in the two slabs are independent. -/
private theorem indepFun_of_regions {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : NoiseSpace ⊤ → Ω → ℝ} (hξ : IsWhiteNoise ⊤ ξ P) {d T q : ℝ}
    {z : Plane} (hq : d / 4 < q) (hz : ‖z‖ = 3 * q) {f₁ f₂ : Ω → ℝ}
    (hf₁ : Measurable[noiseSigma ξ (DisjointPaths.region ⊤ d 0 T 0 q)] f₁)
    (hf₂ : Measurable[noiseSigma ξ (DisjointPaths.region ⊤ d 0 T z q)] f₂) :
    IndepFun f₁ f₂ P := by
  have hI := Foundations.noiseIndependence ⊤ Ω P ξ hξ
    (![DisjointPaths.region ⊤ d 0 T 0 q, DisjointPaths.region ⊤ d 0 T z q]) (by
      intro i j hij
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · change spaceTimeMeasure ⊤ (DisjointPaths.region ⊤ d 0 T 0 q ∩
          DisjointPaths.region ⊤ d 0 T z q) = 0
        rw [region_disjoint hq hz, measure_empty]
      · change spaceTimeMeasure ⊤ (DisjointPaths.region ⊤ d 0 T z q ∩
          DisjointPaths.region ⊤ d 0 T 0 q) = 0
        rw [inter_comm, region_disjoint hq hz, measure_empty]
      · exact absurd rfl hij)
  have h01 := hI.indep (i := 0) (j := 1) (by decide)
  rw [IndepFun_iff_Indep]
  exact indep_of_indep_of_le_left (indep_of_indep_of_le_right h01 hf₂.comap_le) hf₁.comap_le

variable {η : Mollifier} {d v : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {ξ : NoiseSpace ⊤ → Ω → ℝ}

/-- Step 2 at one point, with the arithmetic: if the exit probability is at most
`1/(1600(1 + k²))`, the centred gain is within `A/10` in `L²` of a function of the noise over the
disk. -/
private theorem local_bound (hd : 0 < d) (hv : 0 ≤ v) (hξ : IsRegularWhiteNoise ⊤ ξ P) {T : ℝ}
    (hT2 : 2 ≤ T) (x : Plane) (q : ℝ) {k C₄ : ℝ} (hk : 0 < k) (hC₄ : 0 < C₄)
    (hk2 : 400 * C₄ ^ 4 ≤ k ^ 2) (hA1 : 1 ≤ twoEndedGrowthSize η d v P ξ T)
    (hφ : (exitProb η d v P ξ T x q).toReal ≤ 1 / (1600 * (1 + k ^ 2)))
    (h4 : ∫ ω, (twoEndedHeight η d v ξ 0 T x x ω -
        ∫ ω', twoEndedHeight η d v ξ 0 T x x ω' ∂P) ^ 4 ∂P ≤
      (C₄ * twoEndedGrowthSize η d v P ξ T) ^ 4) :
    ∃ f : Ω → ℝ, Measurable[noiseSigma ξ (DisjointPaths.region ⊤ d 0 T x q)] f ∧
      MemLp f 2 P ∧
      ∫ ω, (twoEndedHeight η d v ξ 0 T x x ω - ∫ ω', twoEndedHeight η d v ξ 0 T x x ω' ∂P -
        f ω) ^ 2 ∂P ≤ (twoEndedGrowthSize η d v P ξ T / 10) ^ 2 := by
  have hL : 0 < k * twoEndedGrowthSize η d v P ξ T := mul_pos hk (by linarith)
  obtain ⟨f, hfm, hf2, -, hf⟩ := exists_local_approx (η := η) hd hv hξ hT2 x q
    (∫ ω', twoEndedHeight η d v ξ 0 T x x ω' ∂P) hL
  exact ⟨f, hfm, hf2, hf.trans (step2_arith hA1 hk hC₄ hk2 ENNReal.toReal_nonneg hφ h4)⟩

/-- Step 1, read for the centred gains. -/
private theorem gap_bound (hd : 0 < d) (hv : 0 ≤ v) (hξ : IsWhiteNoise ⊤ ξ P) {T : ℝ}
    (hT2 : 2 ≤ T) (z : Plane) {e : ℝ} (he : 0 ≤ e)
    (hgap : eLpNorm (heightGap η d v ξ T z 1) 2 P ≤ ENNReal.ofReal e) :
    ∫ ω, ((twoEndedHeight η d v ξ 0 T 0 0 ω - ∫ ω', twoEndedHeight η d v ξ 0 T 0 0 ω' ∂P) -
      (twoEndedHeight η d v ξ 0 T z z ω - ∫ ω', twoEndedHeight η d v ξ 0 T z z ω' ∂P)) ^ 2 ∂P ≤
        e ^ 2 := by
  have hG2 (x : Plane) : MemLp (twoEndedHeight η d v ξ 0 T x x) 2 P :=
    Foundations.twoEndedIntegrable η d v ⊤ hd hv le_top Ω P ξ hξ 0 T (by linarith) x x 2
      (by norm_num)
  have hgap2 : MemLp (heightGap η d v ξ T z 1) 2 P := ((hG2 z).sub (hG2 0)).const_mul 1
  refine le_trans ?_ (integral_sq_le_of_eLpNorm_le hgap2 he hgap)
  have hW : MemLp (fun ω => twoEndedHeight η d v ξ 0 T z z ω -
      twoEndedHeight η d v ξ 0 T 0 0 ω) 2 P := (hG2 z).sub (hG2 0)
  have hvar := variance_le_expectation_sq hW.aestronglyMeasurable.aemeasurable.aestronglyMeasurable
  rw [variance_eq_integral hW.aestronglyMeasurable.aemeasurable,
    integral_sub ((hG2 z).integrable one_le_two) ((hG2 0).integrable one_le_two)] at hvar
  refine le_trans (le_of_eq ?_) (hvar.trans (le_of_eq ?_))
  · exact integral_congr_ae (ae_of_all _ fun ω => by ring)
  · exact integral_congr_ae (ae_of_all _ fun ω => by simp only [Pi.pow_apply, heightGap]; ring)

/-- **The core of Steps 2 and 3 of the proof of Proposition 7.2.** -/
public theorem exit_core (hd : 0 < d) (hd1 : d ≤ 1) (hv : 0 ≤ v) (hξ : IsRegularWhiteNoise ⊤ ξ P)
    {T : ℝ} (hT2 : 2 ≤ T) {k C₄ q : ℝ} (hk : 0 < k) (hC₄ : 0 < C₄) (hk2 : 400 * C₄ ^ 4 ≤ k ^ 2)
    (hq1 : 1 ≤ q) {z : Plane} (hz : ‖z‖ = 3 * q) (hA4 : 4 ≤ twoEndedGrowthSize η d v P ξ T)
    (h4₀ : ∫ ω, (twoEndedHeight η d v ξ 0 T 0 0 ω -
        ∫ ω', twoEndedHeight η d v ξ 0 T 0 0 ω' ∂P) ^ 4 ∂P ≤
      (C₄ * twoEndedGrowthSize η d v P ξ T) ^ 4)
    (h4z : ∫ ω, (twoEndedHeight η d v ξ 0 T z z ω -
        ∫ ω', twoEndedHeight η d v ξ 0 T z z ω' ∂P) ^ 4 ∂P ≤
      (C₄ * twoEndedGrowthSize η d v P ξ T) ^ 4)
    (hgap : eLpNorm (heightGap η d v ξ T z 1) 2 P ≤
      ENNReal.ofReal (twoEndedGrowthSize η d v P ξ T / 4)) :
    1 / (1600 * (1 + k ^ 2)) ≤ (exitProb η d v P ξ T 0 q).toReal := by
  set A := twoEndedGrowthSize η d v P ξ T with hAdef
  have hA1 : 1 ≤ A := by linarith
  by_contra hcon
  rw [not_le] at hcon
  have hφz : (exitProb η d v P ξ T z q).toReal = (exitProb η d v P ξ T 0 q).toReal := by
    rw [exitProb_eq hd hv hξ.toIsWhiteNoise hT2 z q]
  obtain ⟨f₁, hf₁m, hf₁2, he₁⟩ :=
    local_bound hd hv hξ hT2 0 q hk hC₄ hk2 hA1 hcon.le h4₀
  obtain ⟨f₂, hf₂m, hf₂2, he₂⟩ :=
    local_bound hd hv hξ hT2 z q hk hC₄ hk2 hA1 (hφz ▸ hcon.le) h4z
  have he₀ := gap_bound hd hv hξ.toIsWhiteNoise hT2 z (by positivity) hgap
  have hG2 (x : Plane) : MemLp (twoEndedHeight η d v ξ 0 T x x) 2 P :=
    Foundations.twoEndedIntegrable η d v ⊤ hd hv le_top Ω P ξ hξ.toIsWhiteNoise 0 T
      (by linarith) x x 2 (by norm_num)
  have hind := indepFun_of_regions hξ.toIsWhiteNoise (by linarith) hz hf₁m hf₂m
  have hstep3 := sqrt_integral_sq_le
    (U₁ := fun ω => twoEndedHeight η d v ξ 0 T 0 0 ω - ∫ ω', twoEndedHeight η d v ξ 0 T 0 0 ω' ∂P)
    (U₂ := fun ω => twoEndedHeight η d v ξ 0 T z z ω - ∫ ω', twoEndedHeight η d v ξ 0 T z z ω' ∂P)
    ((hG2 0).sub (memLp_const _)) ((hG2 z).sub (memLp_const _))
    hf₁2 hf₂2 (integral_sub_mean ((hG2 0).integrable one_le_two))
    (integral_sub_mean ((hG2 z).integrable one_le_two)) hind (by positivity : 0 ≤ A / 4)
    (by positivity : 0 ≤ A / 10) (by positivity : 0 ≤ A / 10) he₀ he₁ he₂
  have hsd : Real.sqrt (∫ ω, (twoEndedHeight η d v ξ 0 T 0 0 ω -
      ∫ ω', twoEndedHeight η d v ξ 0 T 0 0 ω' ∂P) ^ 2 ∂P) = A - 1 := by
    rw [hAdef, twoEndedGrowthSize, ← variance_eq_integral
      ((Foundations.twoEndedConvex η d v ⊤ hd hv le_top Ω P ξ hξ.toIsWhiteNoise 0 T
        (by linarith)).2.1 0 0).aemeasurable]
    ring
  rw [hsd] at hstep3
  linarith

end KPZ.SHF.ExitProof
