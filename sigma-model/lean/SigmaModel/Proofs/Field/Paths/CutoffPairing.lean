module

public import SigmaModel.Proofs.Field.Paths.StepPaths
public import SigmaModel.Proofs.Field.Paths.TestApproximation
public import SigmaModel.Proofs.Field.Paths.TestConvergence

/-!
Identification of the cutoff path with the tested field (L8297).
Continuity of the Bessel pairing follows the argument in this repository's
`Proofs/Field/Unique/VersionUnique.lean`.
-/

public section

open MeasureTheory Filter Set
open scoped SchwartzMap ENNReal NNReal Topology

namespace SigmaModel.FieldPaths

open Bg Bg.DyadicNegativeSobolev

theorem continuous_bessel_pairing {n : ℕ} {ε : ℝ} (g : 𝓢(E2, ℂ)) :
    Continuous (fun u : HNeg n ε => u.toDistr g) := by
  let V := ComplexValues n
  have heval : Continuous fun f : 𝓢'(E2, V) => f g := continuous_eval_const g
  have hbessel := (TemperedDistribution.besselPotential E2 V (-(-ε))).continuous
  have hLp := (Lp.toTemperedDistributionCLM V (volume : Measure E2) 2).continuous
  have htoLp := (BesselPotentialSpace.toLpₗᵢ E2 V (-ε) 2).continuous
  simpa only [Function.comp_def, BesselPotentialSpace.toLpₗᵢ_apply,
    Lp.toTemperedDistributionCLM_apply, BesselPotentialSpace.besselPotential_neg_toLp_eq]
    using heval.comp (hbessel.comp (hLp.comp htoLp))

private theorem integral_spatialStep {n : ℕ} {a : E2} {L : ℝ} {l : ℕ}
    (v : CellIndex l → ComplexValues n) (g : 𝓢(E2, ℂ)) :
    (∫ x, g x • spatialStep a L l v x) =
      ∑ i, (∫ x in dyadicCell a L l i, g x) • v i := by
  have hf (i : CellIndex l) : Integrable (fun x =>
      (dyadicCell a L l i).indicator (fun y => g y • v i) x) :=
    (g.integrable.smul_const _).indicator (cell_measurable a L l i)
  have he (x : E2) : g x • spatialStep a L l v x = ∑ i : CellIndex l,
      (dyadicCell a L l i).indicator (fun y => g y • v i) x := by
    rw [spatialStep, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by by_cases hi : x ∈ dyadicCell a L l i <;> simp [hi]
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => hf i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_indicator (cell_measurable a L l i), integral_smul_const]

private theorem integral_re_im {s : Set E2} (g : 𝓢(E2, ℂ)) :
    (∫ x in s, g x) = (∫ x in s, (g x).re : ℝ) + Complex.I * (∫ x in s, (g x).im : ℝ) := by
  have hg : IntegrableOn g s (volume : Measure E2) := g.integrable.integrableOn
  have hr := Complex.reCLM.integral_comp_comm hg
  have hi := Complex.imCLM.integral_comp_comm hg
  change (∫ x in s, (g x).re) = (∫ x in s, g x).re at hr
  change (∫ x in s, (g x).im) = (∫ x in s, g x).im at hi
  rw [hr, hi, mul_comm Complex.I, Complex.re_add_im]

theorem step_test_identity {n : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {E : Ω → Amb n} {W : (ℝ × E2 → ℝ) → Ω → Amb n}
    (hd : IsLimitData P E W) {h : E2 → ℝ} (hh : IsAnchorWeight h)
    {T ρ : ℝ} (hρ : 0 < ρ) (t : Icc (0 : ℝ) T)
    {a : E2} {L : ℝ} (hL : 0 < L) (χ : E2 → ℝ) (hχ₂ : MemLp χ 2 volume)
    (hs : ∀ x, ρ < ‖x‖ → χ x = 0) {l : ℕ} (Y : CellIndex l → Ω → Amb n)
    (hY : ∀ i, Y i =ᵐ[P] limitField E W h t (cellTest a L χ l i)) (g : 𝓢(E2, ℂ)) :
    ∀ᵐ o ∂P, (∫ x, g x • spatialStep a L l (fun i => toC (Y i o)) x) =
      toC (limitField E W h t (averagedTest a L l χ (fun x => (g x).re)) o) +
        Complex.I • toC (limitField E W h t (averagedTest a L l χ (fun x => (g x).im)) o) := by
  have hlin (f : E2 → ℝ) := limitField_finset_smul hd hh t.2 hρ Finset.univ
    (cellTest a L χ l) (fun i => ∫ x in dyadicCell a L l i, f x)
    (fun i _ => cellTest_memLp hχ₂ l i) (fun _ _ x hx => cellTest_supported (hs x hx))
  have hlin' (f : E2 → ℝ) := (averagedTest_eq_sum a L l χ f hL).symm ▸ hlin f
  filter_upwards [ae_all_iff.mpr hY, hlin' (fun x => (g x).re), hlin' (fun x => (g x).im)]
    with o hYo hre him
  rw [integral_spatialStep, hre, him]
  simp_rw [← complexify_apply, map_sum, map_smul, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hYo i, integral_re_im]
  apply PiLp.ext
  intro j
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Algebra.smul_def,
    RCLike.algebraMap_eq_ofReal]
  let w := complexify n (limitField E W h t (cellTest a L χ l i) o) j
  let r : ℂ := (∫ x in dyadicCell a L l i, (g x).re : ℝ)
  let s : ℂ := (∫ x in dyadicCell a L l i, (g x).im : ℝ)
  change (r + Complex.I * s) * w = r * w + Complex.I * (s * w)
  ring

private theorem averagedTest_tendsto {n : ℕ} (hn : 3 ≤ n) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {E : Ω → Amb n} {W : (ℝ × E2 → ℝ) → Ω → Amb n}
    (hd : IsLimitData P E W) {h : E2 → ℝ} (hh : IsAnchorWeight h)
    {T ρ : ℝ} (hT : 0 < T) (hρ : 0 < ρ) (t : Icc (0 : ℝ) T)
    {a : E2} {L : ℝ} (hL : 0 < L) (χ : E2 → ℝ) (hχm : MemLp χ 2 volume)
    (hχ : Continuous χ) (hχc : HasCompactSupport χ)
    (hχb : ∀ x, ‖χ x‖ ≤ 1) (hs : ∀ x, ρ < ‖x‖ → χ x = 0)
    (hball : Metric.closedBall 0 ρ ⊆ fourierSquare a L)
    {g : E2 → ℝ} {K : ℝ≥0} (hg : LipschitzWith K g) :
    TendstoInMeasure P (fun l => limitField E W h t (averagedTest a L l χ g)) atTop
      (limitField E W h t (fun x => g x * χ x)) := by
  let b (l : ℕ) : ℝ := ((K : ℝ) + 1) * (2 * cellSide L l)
  have hbp (l : ℕ) : 0 < b l := by
    dsimp [b]
    exact mul_pos (by positivity) (mul_pos (by norm_num) (cellSide_pos hL l))
  have hblim : Tendsto b atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := ((K : ℝ) + 1) * (2 * L))
      (f := (atTop : Filter ℕ))).div_atTop
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
    simpa [b, cellSide, mul_div_assoc, mul_assoc] using h
  have hsupport : ∀ x ∉ fourierSquare a L, χ x = 0 := fun x hx => hs x
    (lt_of_not_ge (fun h => hx (hball (mem_closedBall_zero_iff.mpr h))))
  have hgmem : MemLp (fun x => g x * χ x) 2 volume :=
    (hg.continuous.mul hχ).memLp_of_hasCompactSupport (hχc.mul_left (f := g))
  have hfm (l : ℕ) : MemLp (averagedTest a L l χ g) 2 volume := by
    rw [averagedTest_eq_sum a L l χ g hL]
    exact memLp_finsetSum' _ fun i _ => (cellTest_memLp hχm l i).const_smul _
  refine tested_field_tendsto_in_measure hn hh hT hρ hd t.2 _ _ hgmem hfm
    (fun x hx => by simp [hs x hx]) (fun l x hx => by simp [averagedTest, hs x hx])
    b hbp hblim fun l x => ?_
  exact (averagedTest_uniform hL hg hχb hsupport l x).trans
    (mul_le_mul_of_nonneg_right (by linarith) (by have := cellSide_pos hL l; positivity))

theorem identify_cutoff {n : ℕ} (hn : 3 ≤ n) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {E : Ω → Amb n} {W : (ℝ × E2 → ℝ) → Ω → Amb n}
    (hd : IsLimitData P E W) {h : E2 → ℝ} (hh : IsAnchorWeight h)
    {T ρ ε : ℝ} (hT : 0 < T) (hρ : 0 < ρ)
    {a : E2} {L : ℝ} (hL : 0 < L) (χ : E2 → ℝ) (hχ : Continuous χ)
    (hχc : HasCompactSupport χ) (hχb : ∀ x, ‖χ x‖ ≤ 1) (hs : ∀ x, ρ < ‖x‖ → χ x = 0)
    (hball : Metric.closedBall 0 ρ ⊆ fourierSquare a L)
    (X : ℕ → Ω → PathSpace n ε T) (Y : Ω → PathSpace n ε T)
    (hlim : ∀ᵐ o ∂P, Tendsto (fun l => X l o) atTop (𝓝 (Y o)))
    (U : ∀ l, CellIndex l → Ω → C(Icc 0 T, Amb n))
    (hU : ∀ l i t, (fun o => U l i o t) =ᵐ[P] limitField E W h t (cellTest a L χ l i))
    (hpair : ∀ l o t (g : 𝓢(E2, ℂ)), (X l o t).toDistr g =
      ∫ x, g x • spatialStep a L (l + 3) (fun i => toC (U (l + 3) i o t)) x) :
    IsLimitPath P E W h χ Y := by
  intro t g
  obtain ⟨K, hre, him⟩ := schwartz_lipschitz_real_imag g
  have hm : MemLp χ 2 volume := hχ.memLp_of_hasCompactSupport hχc
  have hR := averagedTest_tendsto hn hd hh hT hρ t hL χ hm hχ hχc hχb hs hball hre
  have hI := averagedTest_tendsto hn hd hh hT hρ t hL χ hm hχ hχc hχb hs hball him
  have hshift : Tendsto (fun l : ℕ => l + 3) atTop atTop :=
    tendsto_atTop_mono (fun l => Nat.le_add_right l 3) tendsto_id
  obtain ⟨r, hr, hR'⟩ := (hR.comp hshift).exists_seq_tendsto_ae
  obtain ⟨s, hs', hI'⟩ := ((hI.comp hshift).comp hr.tendsto_atTop).exists_seq_tendsto_ae
  have hpoint (l : ℕ) := step_test_identity hd hh hρ t hL χ hm hs
    (fun i o => U (l + 3) i o t) (fun i => hU (l + 3) i t) g
  filter_upwards [hlim, hR', hI', ae_all_iff.mpr hpoint] with o ho hro hio hpoint'
  let q := fun i => r (s i)
  have hq : Tendsto q atTop atTop := hr.tendsto_atTop.comp hs'.tendsto_atTop
  have hpair_cont : Continuous (fun v : PathSpace n ε T => (v t).toDistr g) :=
    (continuous_bessel_pairing g).comp (continuous_eval_const t)
  have ht : Tendsto (fun i => (X (q i) o t).toDistr g) atTop (𝓝 ((Y o t).toDistr g)) :=
    (hpair_cont.tendsto (Y o)).comp (ho.comp hq)
  have hc := (complexify n).continuous
  have hR'' := (hc.tendsto _).comp (hro.comp hs'.tendsto_atTop)
  have hI'' := (hc.tendsto _).comp hio
  have hnow := hR''.add ((tendsto_const_nhds (x := Complex.I)).smul hI'')
  have htest (i : ℕ) :
      (X (q i) o t).toDistr g =
        complexify n (limitField E W h t (averagedTest a L (q i + 3) χ (fun x => (g x).re)) o) +
          Complex.I • complexify n
            (limitField E W h t (averagedTest a L (q i + 3) χ (fun x => (g x).im)) o) := by
    rw [hpair, hpoint' (q i), complexify_apply, complexify_apply]
  have htest' := funext htest
  apply tendsto_nhds_unique ht
  rw [htest']
  simpa only [Function.comp_apply, complexify_apply, q] using hnow

end SigmaModel.FieldPaths
