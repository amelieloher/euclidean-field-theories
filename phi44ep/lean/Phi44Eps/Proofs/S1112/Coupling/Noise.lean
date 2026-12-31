module

public import Phi44Eps.Proofs.S1112.Coupling.DensityDist
public import Phi44Eps.Proofs.S1112.Coupling.Compare
import Phi44Eps.Proofs.Foundations.SmoothNoise.Targets
import Phi44Eps.Proofs.S9.BackwardPath.WeightedSup
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# The noises of the two equations on one probability space

Paper `paper/phi44eps.tex`, lines 3963–3974. One isonormal process gives the noise on `ℝ³`, whose amplitude has the same moments at all lengths, and for every `R ≥ 1` a noise with the covariance of the noise on the lattice, in the units
of the length `ℓR`. The two noises differ by at most `C_b / R` in `L^b` (`exists_noises`).
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace Phi44Eps.Proofs.ObsCoupling

open Phi44Eps.Proofs.BackPath Phi44Eps.Proofs.SmoothNoise

/-- The noise on the lattice in units of the length `ℓR`. -/
structure LatNoise {Ω : Type} [MeasurableSpace Ω] (ε R : ℝ) (P : Measure Ω) (N : ℝ → Ω → Field) : Prop where
  meas : JM N
  gaussian : IsGaussianProcess (fun (i : Ici (1 : ℝ) × Site) ω => N i.1 ω i.2) P
  mean : ∀ l, 1 ≤ l → ∀ x, ∫ ω, N l ω x ∂P = 0
  cov : ∀ l l' : ℝ, 1 ≤ l → 1 ≤ l' → ∀ x y, ∫ ω, N l ω x * N l' ω y ∂P = (l * R) ^ bexp ε * (l' * R) ^ bexp ε * cutKernel ε (max (l * R) (l' * R)) (x - y)
  cont : ∀ ω x, ContinuousOn (fun l => N l ω x) (Ici 1)

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {U : HW → Ω → ℝ} {w : ℝ → Space → ℝ} {ε : ℝ}

/-- A smooth version of the process `U(κ_w(t,z))`. -/
private structure Ver (P : Measure Ω) (U : HW → Ω → ℝ) (hw : IsDensity momentBound 0 1 volume w) (M : Ω → ℝ → Space → ℝ) : Prop where
  meas : ∀ r z, Measurable fun ω => M ω r z
  ae : ∀ r ∈ Icc (0 : ℝ) 1, ∀ z, ∀ᵐ ω ∂P, M ω r z = U (vec hw r z) ω
  smooth : ∀ ω, ∀ r ∈ Icc (0 : ℝ) 1, ContDiff ℝ 2 (M ω r)
  cont : ∀ ω, Continuous fun x : Icc (0 : ℝ) 1 × Space => M ω x.1 x.2

omit [MeasurableSpace Ω] in
private theorem cont_of_jets {M : Ω → ℝ → Space → ℝ} (h : ∀ ω, ∀ k : ℕ, ContinuousOn (fun i : ℝ × Space => iteratedFDeriv ℝ k (M ω i.1) i.2) (Icc 0 1 ×ˢ univ)) (ω : Ω) : Continuous fun x : Icc (0 : ℝ) 1 × Space => M ω x.1 x.2 := by
  have h2 := (h ω 0).comp_continuous (f := fun x : Icc (0 : ℝ) 1 × Space => ((x.1 : ℝ), x.2)) (by fun_prop) fun x => ⟨x.1.2, mem_univ _⟩
  refine ((continuousMultilinearCurryFin0 ℝ Space ℝ).continuous.comp h2).congr fun x => ?_
  simp

/-- The properties of the isonormal process that are used. -/
private structure Iso (P : Measure Ω) (U : HW → Ω → ℝ) : Prop where
  prob : IsProbabilityMeasure P
  gauss : IsGaussianProcess U P
  mean : ∀ h, ∫ ω, U h ω ∂P = 0
  cov : ∀ h h', ∫ ω, U h ω * U h' ω ∂P = ⟪h, h'⟫_ℝ

private theorem exists_ver (hU : Iso P U) (hw : IsDensity momentBound 0 1 volume w) : ∃ M, Ver P U hw M := by
  have := hU.prob
  obtain ⟨C, hC⟩ := smoothNoiseVersion momentBound 1
  obtain ⟨M, h1, h2, h3, h4, -, -⟩ := hC 0 1 zero_le_one (by norm_num) volume w hw.measurable hw.nonneg hw.moment Ω P (fun ω r z => U (vec hw r z) ω)
    (hU.gauss.comp_right fun i : Icc (0 : ℝ) 1 × Space => vec hw i.1 i.2) (fun r _ z => hU.mean _) fun i j hi hj => (hU.cov _ _).trans (inner_vec hw hi hj i.2 j.2)
  exact ⟨M, h1, h2, fun ω r hr => h3 ω r hr 2, cont_of_jets h4⟩

/-- The noise at the length `ℓ` from the process on `[0,1]`. -/
private noncomputable def nz (ε : ℝ) (M : Ω → ℝ → Space → ℝ) (l : ℝ) (ω : Ω) (z : Space) : ℝ := l ^ bexp ε * M ω (projIcc (0 : ℝ) 1 zero_le_one (tl ε l)) z

omit [MeasurableSpace Ω] in
private theorem nz_eq (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) (M : Ω → ℝ → Space → ℝ) {l : ℝ} (hl : 1 ≤ l) (ω : Ω) (z : Space) : nz ε M l ω z = l ^ bexp ε * M ω (tl ε l) z := by
  have h := tl_mem hε hl
  rw [nz, projIcc_of_mem zero_le_one ⟨h.1, h.2.le⟩]

private theorem jm_nz {hw : IsDensity momentBound 0 1 volume w} {M : Ω → ℝ → Space → ℝ} (hM : Ver P U hw M) (ε : ℝ) : JM (nz ε M) := by
  have h1 : Measurable (Function.uncurry fun (x : Icc (0 : ℝ) 1 × Space) (ω : Ω) => M ω x.1 x.2) := measurable_uncurry_of_continuous_of_measurable hM.cont fun x => hM.meas _ _
  have h2 : Measurable (tl ε) := by unfold tl; fun_prop
  have h3 : Measurable fun p : (ℝ × Ω) × Space => (((projIcc (0 : ℝ) 1 zero_le_one (tl ε p.1.1), p.2), p.1.2) : (Icc (0 : ℝ) 1 × Space) × Ω) :=
    ((continuous_projIcc.measurable.comp (h2.comp measurable_fst.fst)).prodMk measurable_snd).prodMk measurable_fst.snd
  have h4 := h1.comp h3
  simp only [Function.comp_def, Function.uncurry] at h4
  have h5 : Measurable fun p : (ℝ × Ω) × Space => p.1.1 ^ bexp ε := measurable_fst.fst.pow_const _
  exact h5.mul h4

private theorem ae_nz (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) {hw : IsDensity momentBound 0 1 volume w} {M : Ω → ℝ → Space → ℝ} (hM : Ver P U hw M) {l : ℝ} (hl : 1 ≤ l) (z : Space) :
    ∀ᵐ ω ∂P, nz ε M l ω z = l ^ bexp ε * U (vec hw (tl ε l) z) ω := by
  have h := tl_mem hε hl
  filter_upwards [hM.ae _ ⟨h.1, h.2.le⟩ z] with ω hω
  rw [nz_eq hε M hl, hω]

/-- **The noise on the lattice.** -/
private theorem latNoise (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) (hU : Iso P U) {R : ℝ} (hR : 0 < R) {M : Ω → ℝ → Space → ℝ} (hM : Ver P U (isDensity_densL hε hR) M) : LatNoise ε R P fun l ω x => nz ε M l ω (scaledSite R x) := by
  refine ⟨?_, ?_, fun l hl x => ?_, fun l l' hl hl' x y => ?_, fun ω x => ?_⟩
  · have h3 : Measurable fun q : (ℝ × Ω) × Site => (q.1, scaledSite R q.2) := measurable_fst.prodMk ((measurable_of_countable (scaledSite R)).comp measurable_snd)
    have h4 := Measurable.comp (jm_nz hM ε) h3
    simp only [Function.comp_def] at h4
    exact h4
  · have h1 := (hU.gauss.comp_right fun i : Ici (1 : ℝ) × Site => vec (isDensity_densL hε hR) (tl ε i.1) (scaledSite R i.2)).smul fun i => (i.1 : ℝ) ^ bexp ε
    exact h1.congr fun i => (ae_nz hε hM i.1.2 _).mono fun ω hω => hω.symm
  · rw [integral_congr_ae (ae_nz hε hM hl _), integral_const_mul, hU.mean, mul_zero]
  · have h1 : ∀ᵐ ω ∂P, nz ε M l ω (scaledSite R x) * nz ε M l' ω (scaledSite R y) =
        l ^ bexp ε * l' ^ bexp ε * (U (vec (isDensity_densL hε hR) (tl ε l) (scaledSite R x)) ω * U (vec (isDensity_densL hε hR) (tl ε l') (scaledSite R y)) ω) := by
      filter_upwards [ae_nz hε hM hl (scaledSite R x), ae_nz hε hM hl' (scaledSite R y)] with ω h2 h3
      rw [h2, h3]
      ring
    have ht := tl_mem hε hl
    have ht' := tl_mem hε hl'
    rw [integral_congr_ae h1, integral_const_mul, hU.cov, inner_vec _ ⟨ht.1, ht.2.le⟩ ⟨ht'.1, ht'.2.le⟩, cov_densL hε hR ht ht', lengthAt_tl hε R hl, lengthAt_tl hε R hl', mul_comm R l, mul_comm R l',
      Real.mul_rpow (by linarith) hR.le, Real.mul_rpow (by linarith) hR.le]
    ring
  · have h0 : ∀ l ∈ Ici (1 : ℝ), l ≠ 0 := fun l hl => (one_pos.trans_le hl).ne'
    have h1 : ContinuousOn (tl ε) (Ici 1) := continuousOn_const.sub (continuousOn_id.rpow_const fun l hl => .inl (h0 l hl))
    have h2 : Continuous fun t : Icc (0 : ℝ) 1 => M ω t (scaledSite R x) := (hM.cont ω).comp (continuous_id.prodMk continuous_const)
    exact (continuousOn_id.rpow_const fun l hl => .inl (h0 l hl)).mul ((h2.comp continuous_projIcc).comp_continuousOn h1)

/-- **The amplitude of the noise on `ℝ³`.** -/
private theorem exists_amp_nz : ∃ K : ℕ → ℝ≥0∞, (∀ p, K p ≠ ⊤) ∧ ∀ {ε : ℝ} (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {U : HW → Ω → ℝ}, Iso P U → ∀ {M : Ω → ℝ → Space → ℝ}, Ver P U (isDensity_densS hε) M →
    ∀ l, 1 ≤ l → AmpLe P (fun ω y => nz ε M l ω (l • y)) K := by
  obtain ⟨C₀, hC₀⟩ := smoothNoiseVersion momentBound 1
  obtain ⟨C, hC⟩ := exists_weightedSup C₀
  refine ⟨fun p => ENNReal.ofReal (C p) ^ (1 / (p : ℝ)), fun p => ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top, fun {ε} hε {Ω} _ {P U} hU {M} hM l hl b => ?_⟩
  have := hU.prob
  have hl0 : 0 < l := by linarith
  have hw := isDensity_densS hε
  set c := l ^ (-alphaExp ε) with hc
  have hc0 : 0 < c := Real.rpow_pos_of_pos hl0 _
  have hc1 : c ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hl (neg_nonpos.2 (alphaExp_pos hε.1).le)
  have hmem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : c * t + (1 - c) ∈ Icc (0 : ℝ) 1 := ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
  have hmem' (i : Icc (0 : ℝ) 1) : c * i + (1 - c) ∈ Icc (0 : ℝ) 1 := hmem i.2
  have hae (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (y : Space) : ∀ᵐ ω ∂P, l ^ bexp ε * M ω (c * t + (1 - c)) (l • y) = l ^ bexp ε * U (vec hw (c * t + (1 - c)) (l • y)) ω :=
    (hM.ae _ (hmem ht) (l • y)).mono fun ω hω => by rw [hω]
  obtain ⟨M', h1, h2, h3, h4, h5, -⟩ := hC₀ 0 1 zero_le_one (by norm_num) volume (densS ε) hw.measurable hw.nonneg hw.moment Ω P (fun ω t y => l ^ bexp ε * M ω (c * t + (1 - c)) (l • y))
    (((hU.gauss.comp_right fun i : Icc (0 : ℝ) 1 × Space => vec hw (c * i.1 + (1 - c)) (l • i.2)).smul fun _ => l ^ bexp ε).congr fun i => (hae _ i.1.2 i.2).mono fun ω hω => hω.symm)
    (fun r hr z => by rw [integral_congr_ae (hae r hr z), integral_const_mul, hU.mean, mul_zero]) fun i j hi hj => by
      have e1 : ∀ᵐ ω ∂P, l ^ bexp ε * M ω (c * i.1 + (1 - c)) (l • i.2) * (l ^ bexp ε * M ω (c * j.1 + (1 - c)) (l • j.2)) =
          l ^ bexp ε * l ^ bexp ε * (U (vec hw (c * i.1 + (1 - c)) (l • i.2)) ω * U (vec hw (c * j.1 + (1 - c)) (l • j.2)) ω) := by
        filter_upwards [hae i.1 hi i.2, hae j.1 hj j.2] with ω e2 e3
        rw [e2, e3]
        ring
      rw [integral_congr_ae e1, integral_const_mul, hU.cov, inner_vec hw (hmem hi) (hmem hj)]
      exact cov_densS hε hl0 i.1 j.1 i.2 j.2
  obtain ⟨T, hTm, hTp, hTb⟩ := hC P M' 0 1 zero_le_one h1 (fun ω r hr => h3 ω r hr 2) h4 h5 b
  refine ⟨T, hTm, fun p hp => ?_, ?_⟩
  · have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
    refine nm_le_of_lintegral hp0 ?_
    rw [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hp0.ne', ENNReal.rpow_one]
    simpa only [ENNReal.rpow_natCast] using hTp p hp
  · have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have ht := tl_mem hε hl
    filter_upwards [ae_all_iff.2 fun j : ℕ => h2 0 h0 (TopologicalSpace.denseSeq Space j)] with ω hω
    have e : (fun y => nz ε M l ω (l • y)) = M' ω 0 := by
      have c1 : Continuous fun y => nz ε M l ω (l • y) := by
        have := (hM.smooth ω _ ⟨ht.1, ht.2.le⟩).continuous.comp (continuous_const_smul l)
        simp only [nz_eq hε M hl]
        exact continuous_const.mul this
      refine Continuous.ext_on (TopologicalSpace.denseRange_denseSeq Space) c1 (h3 ω 0 h0 2).continuous ?_
      rintro _ ⟨j, rfl⟩
      have h6 := hω j
      rw [mul_zero, zero_add] at h6
      dsimp only
      rw [nz_eq hε M hl, h6, tl]
    rw [e]
    exact ⟨h3 ω 0 h0 2, fun k hk z => hTb ω 0 h0 k hk z⟩

/-- **The noises of the two equations.** -/
theorem exists_noises : ∃ (K : ℕ → ℝ≥0∞) (C : ℝ → ℝ≥0∞), (∀ p, K p ≠ ⊤) ∧ (∀ b, C b ≠ ⊤) ∧ ∀ {ε : ℝ}, ε ∈ Icc (0 : ℝ) (1 / 5) → ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (N : ℝ → Ω → Space → ℝ), IsProbabilityMeasure P ∧ StarNoise P N K ∧
    ∀ R, 1 ≤ R → ∃ N' : ℝ → Ω → Field, LatNoise ε R P N' ∧ ∀ b, 1 ≤ b → ∀ l, 1 ≤ l → ∀ x : Site, nm P b (fun ω => ‖N' l ω x - N l ω (scaledSite R x)‖ₑ) ≤ C b * ENNReal.ofReal R⁻¹ := by
  obtain ⟨K, hK, hKa⟩ := exists_amp_nz
  obtain ⟨C, hC, hCd⟩ := enorm_vec_dist_le
  refine ⟨K, fun b => gmo b * ENNReal.ofReal C, hK, fun b => ENNReal.mul_ne_top (gmo_ne_top b) ENNReal.ofReal_ne_top, fun {ε} hε => ?_⟩
  obtain ⟨Ω, _, P, U, hP, hUm, hG, h0, hcov, hmom⟩ := exists_isonormal_moments
  have hU : Iso P U := ⟨hP, hG, h0, hcov⟩
  obtain ⟨M, hM⟩ := exists_ver hU (isDensity_densS hε)
  refine ⟨Ω, _, P, nz ε M, hP, ⟨jm_nz hM ε, fun p _ => hK p, hKa hε hU hM⟩, fun R hR => ?_⟩
  have hR0 : 0 < R := by linarith
  obtain ⟨M', hM'⟩ := exists_ver hU (isDensity_densL hε hR0)
  refine ⟨_, latNoise hε hU hR0 hM', fun b hb l hl x => ?_⟩
  have hb0 : 0 < b := by linarith
  have hlb : 0 ≤ l ^ bexp ε := Real.rpow_nonneg (by linarith) _
  have h1 : ∀ᵐ ω ∂P, ‖nz ε M' l ω (scaledSite R x) - nz ε M l ω (scaledSite R x)‖ₑ =
      ENNReal.ofReal (l ^ bexp ε) * ‖U (vec (isDensity_densL hε hR0) (tl ε l) (scaledSite R x)) ω - U (vec (isDensity_densS hε) (tl ε l) (scaledSite R x)) ω‖ₑ := by
    filter_upwards [ae_nz hε hM' hl (scaledSite R x), ae_nz hε hM hl (scaledSite R x)] with ω h2 h3
    rw [h2, h3, ← mul_sub, enorm_mul, Real.enorm_of_nonneg hlb]
  have hz : Measurable fun ω => ‖U (vec (isDensity_densL hε hR0) (tl ε l) (scaledSite R x)) ω - U (vec (isDensity_densS hε) (tl ε l) (scaledSite R x)) ω‖ₑ := ((hUm _).sub (hUm _)).enorm
  rw [nm_congr_ae h1, nm_const_mul hb0 _ hz]
  calc _ ≤ ENNReal.ofReal (l ^ bexp ε) * (gmo b * ‖vec (isDensity_densL hε hR0) (tl ε l) (scaledSite R x) - vec (isDensity_densS hε) (tl ε l) (scaledSite R x)‖ₑ) := mul_le_mul_right (hmom _ _ b hb) _
    _ = gmo b * (ENNReal.ofReal (l ^ bexp ε) * ‖vec (isDensity_densL hε hR0) (tl ε l) (scaledSite R x) - vec (isDensity_densS hε) (tl ε l) (scaledSite R x)‖ₑ) := by ring
    _ ≤ gmo b * ENNReal.ofReal (C * R⁻¹) := mul_le_mul_right (hCd hε hR hl _) _
    _ = _ := by rw [ENNReal.ofReal_mul hC.le, mul_assoc]

end Phi44Eps.Proofs.ObsCoupling
