module

public import Phi44Eps.Defs.Core.Running
public import Phi44Eps.Proofs.S1112.Coupling.Picard
public import Phi44Eps.Proofs.S1112.Innovation.MeanMeasurable
public import Phi44Eps.Proofs.S1112.Innovation.Kernel
import Phi44Eps.Proofs.S1112.Innovation.Paths
import Phi44Eps.Proofs.S5.GrowingSource.Influence
import Phi44Eps.Proofs.S5.Sources.Decay
import Phi44Eps.Proofs.S9.LatticeChain.Growth
import Phi44Eps.Proofs.S9.LatticeChain.Kernels
import Phi44Eps.Proofs.S9.PathPosed.FreeMean

/-!
# The drift of the equation on the lattice, in units of the length

Paper `paper/phi44eps.tex`, lines 3975–3990. At the length `u = sR` the drift of (e.scal.innov) in the units of the length is
`B_s(X)(x) = α d_u u^β ∑_y K_u(x-y) m_u(u^{-β}X)(y)`, `β = (3+α)/2`. By the influence of the source on the means its differences have moments at most `α y_u` times the largest moment of the difference of the
sources (`drift_lat`), and `α y_u ≤ 11α/10`.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.ObsCoupling

open Phi44Eps.Proofs.LatticeChain Phi44Eps.Proofs.ObsInnovation

/-- The exponent `β = (3+α)/2`. -/
@[expose] noncomputable def bexp (ε : ℝ) : ℝ := (3 + alphaExp ε) / 2

/-- The hypotheses on the law on the lattice at the lengths `u ≥ R`. -/
structure LatHyp (ε : ℝ) (g : ℝ≥0∞) (lam R : ℝ) : Prop where
  small : ε ∈ Icc (0 : ℝ) (1 / 10)
  param : IsFerroParam g (-lam)
  mass : criticalMass ε g ≤ lam
  one_le : 1 ≤ R
  running : ∀ u, R ≤ u → runningMass ε g lam u ≤ 11 / 10

theorem LatHyp.small' {ε : ℝ} {g : ℝ≥0∞} {lam R : ℝ} (h : LatHyp ε g lam R) : ε ∈ Icc (0 : ℝ) (1 / 5) := ⟨h.small.1, h.small.2.trans (by norm_num)⟩

/-- The constant of the drift. -/
@[expose] noncomputable def kap (ε : ℝ) : ℝ := alphaExp ε * (11 / 10)

theorem kap_div_le {ε : ℝ} (hε : ε ∈ Icc (0 : ℝ) (1 / 10)) : kap ε / bexp ε ≤ 3 / 4 := by
  have h : 0 < bexp ε := by unfold bexp alphaExp; linarith [hε.1]
  rw [div_le_iff₀ h, kap, bexp, alphaExp]
  linarith [hε.2]

theorem bexp_pos {ε : ℝ} (hε : 0 ≤ ε) : 0 < bexp ε := by unfold bexp alphaExp; linarith

theorem alphaExp_pos {ε : ℝ} (hε : 0 ≤ ε) : 0 < alphaExp ε := by unfold alphaExp; linarith

theorem cutMass_nonneg {ε : ℝ} (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) {u : ℝ} (hu : 0 < u) : 0 ≤ cutMass ε u := by
  have h1 := rate_nonneg hε hu
  have h2 := alphaExp_pos hε.1
  unfold rate at h1
  by_contra h
  push Not at h
  have : alphaExp ε * cutMass ε u / u < 0 := div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h2 h) hu
  linarith

/-- The drift in units of the length `u = sR`. -/
@[expose] noncomputable def latB (ε : ℝ) (g : ℝ≥0∞) (lam R : ℝ) (s : ℝ) (f : Field) (x : Site) : ℝ :=
  alphaExp ε * cutMass ε (s * R) * (s * R) ^ bexp ε * ∑' y, smoothingKernel (s * R) (x - y) * meanAt ε g lam y (s * R, (s * R) ^ (-bexp ε) • f)

section Weighted

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [SFinite P] {b : ℝ}

/-- Moments of weighted sums. -/
theorem nm_tsum_mul_le {ι : Type*} [Countable ι] (hb : 1 ≤ b) (a : ι → ℝ≥0∞) {F : ι → Ω → ℝ≥0∞} (hF : ∀ i, Measurable (F i)) {D : ℝ≥0∞} (h : ∀ i, nm P b (F i) ≤ D) :
    nm P b (fun ω => ∑' i, a i * F i ω) ≤ (∑' i, a i) * D := by
  refine (nm_tsum_le hb fun i => (hF i).const_mul (a i)).trans ?_
  rw [← ENNReal.tsum_mul_right]
  refine ENNReal.tsum_le_tsum fun i => ?_
  rw [nm_const_mul (one_pos.trans_le hb) _ (hF i)]
  exact mul_le_mul_right (h i) _

end Weighted

variable {ε lam R : ℝ} {g : ℝ≥0∞}

/-- **The influence of the source on the mean** (line 1060). -/
theorem enorm_meanAt_sub_le (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) (hg : IsFerroParam g (-lam)) (hlam : criticalMass ε g ≤ lam) {u : ℝ} (hu : 0 < u) {k k' : Field} (hk : k ∈ linearSources)
    (hk' : k' ∈ linearSources) (y : Site) :
    ‖meanAt ε g lam y (u, k) - meanAt ε g lam y (u, k')‖ₑ ≤ ∑' z, ENNReal.ofReal (pairMoment (cutLaw ε g lam u 0) y z) * ‖k z - k' z‖ₑ := by
  rw [meanAt_eq hu hk, meanAt_eq hu hk', Real.enorm_eq_ofReal_abs]
  have h := GrowingSource.ofReal_abs_integral_sub_le hg (isInteractionKernel_cut hε lam hu) (latticeLawExists_of_mem hε hg hlam hu hk) (latticeLawExists_of_mem hε hg hlam hu hk')
    (s := {y}) (F := fun φ => φ y) (l := fun _ => 1) (fun φ φ' => by simp)
  simp only [Finset.sum_singleton, ENNReal.ofReal_one, one_mul] at h
  simp only [Real.enorm_eq_ofReal_abs]
  exact h

theorem tsum_pairMoment (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) (hg : IsFerroParam g (-lam)) {u : ℝ} (hu : 0 < u) (y : Site) :
    ∑' z, ENNReal.ofReal (pairMoment (cutLaw ε g lam u 0) y z) = cutSusceptibility ε g lam u := by
  have h1 (w : Site) := Sources.pairMoment_freeState_eq hg (isInteractionKernel_cut hε lam hu) y w
  have h2 := (Equiv.subRight y).tsum_eq fun w => ENNReal.ofReal (twoPoint (freeState g (-lam) (interactionKernel ε lam (cutKernel ε u)) 0) w)
  simp only [Equiv.subRight_apply] at h2
  simp only [cutLaw, latticeLaw, h1]
  exact h2

theorem meanAt_zero (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) (hg : IsFerroParam g (-lam)) {u : ℝ} (hu : 0 < u) (y : Site) : meanAt ε g lam y (u, 0) = 0 := by
  rw [meanAt_eq hu ⟨0, fun x => by simp⟩]
  exact PathPosed.fieldMean_zero hg (isInteractionKernel_cut hε lam hu) y

theorem smul_mem_linearSources {k : Field} (hk : k ∈ linearSources) (c : ℝ) : c • k ∈ linearSources := by
  obtain ⟨a, ha⟩ := hk
  refine ⟨|c| * a, fun x => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (ha x) (abs_nonneg c)

theorem zero_mem_linearSources : (0 : Field) ∈ linearSources := ⟨0, fun x => by simp⟩

theorem ofReal_cutMass_mul (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) (hg : IsFerroParam g (-lam)) (hlam : criticalMass ε g ≤ lam) {u : ℝ} (hu : 0 < u) :
    ENNReal.ofReal (cutMass ε u) * cutSusceptibility ε g lam u = ENNReal.ofReal (runningMass ε g lam u) := by
  have h1 : cutSusceptibility ε g lam u = ENNReal.ofReal (cutChi ε g lam u) := (ENNReal.ofReal_toReal (cutSusceptibility_lt_top hε hg hlam hu).ne).symm
  rw [h1, ← ENNReal.ofReal_mul (cutMass_nonneg hε hu), runningMass]

theorem measurable_smul_field (c : ℝ) : Measurable fun f : Field => c • f := Measurable.of_eval fun x => (measurable_pi_apply x).const_smul c

section Random

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [SFinite P] {b : ℝ}

/-- The influence of a random source, in the moments. -/
theorem nm_meanAt_sub_le (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) (hg : IsFerroParam g (-lam)) (hlam : criticalMass ε g ≤ lam) {u : ℝ} (hu : 0 < u) (hb : 1 ≤ b) {f f' : Ω → Field} (hf : Measurable f)
    (hf' : Measurable f') (hm : ∀ᵐ ω ∂P, f ω ∈ linearSources) (hm' : ∀ᵐ ω ∂P, f' ω ∈ linearSources) {δ : ℝ≥0∞} (hd : ∀ z, nm P b (fun ω => ‖f ω z - f' ω z‖ₑ) ≤ δ) (y : Site) :
    nm P b (fun ω => ‖meanAt ε g lam y (u, f ω) - meanAt ε g lam y (u, f' ω)‖ₑ) ≤ cutSusceptibility ε g lam u * δ := by
  rw [← tsum_pairMoment hε hg hu y]
  refine (nm_mono_ae (one_pos.trans_le hb) ?_).trans (nm_tsum_mul_le hb _ (F := fun z ω => ‖f ω z - f' ω z‖ₑ) (fun z => ?_) hd)
  · filter_upwards [hm, hm'] with ω h h'
    exact enorm_meanAt_sub_le hε hg hlam hu h h' y
  · exact (((measurable_pi_apply z).comp hf).sub ((measurable_pi_apply z).comp hf')).enorm

end Random

theorem measurable_latB (h : LatHyp ε g lam R) : Measurable fun p : (ℝ × Field) × Site => latB ε g lam R p.1.1 p.1.2 p.2 := by
  have h1 : Measurable fun p : ℝ × Field => p.1 * R := measurable_fst.mul_const R
  have h1' (c : ℝ) : Measurable fun p : ℝ × Field => (p.1 * R) ^ c := h1.pow_const c
  have h2 : Measurable fun p : ℝ × Field => (p.1 * R, (p.1 * R) ^ (-bexp ε) • p.2) := by
    refine h1.prodMk (Measurable.of_eval fun y => ?_)
    simp only [Pi.smul_apply, smul_eq_mul]
    exact (h1' _).mul ((measurable_pi_apply y).comp measurable_snd)
  have h3 : Measurable fun p : ℝ × Field => alphaExp ε * cutMass ε (p.1 * R) * (p.1 * R) ^ bexp ε := by
    have h5 : Measurable fun p : ℝ × Field => cutMass ε (p.1 * R) := (h1' (-alphaExp ε)).div_const (Real.Gamma (1 - alphaExp ε / 2))
    exact (h5.const_mul (alphaExp ε)).mul (h1' _)
  have key (x : Site) : Measurable fun p : ℝ × Field => latB ε g lam R p.1 p.2 x := by
    have h4 : Measurable fun p : ℝ × Field => ∑' y, smoothingKernel (p.1 * R) (x - y) * meanAt ε g lam y (p.1 * R, (p.1 * R) ^ (-bexp ε) • p.2) := by
      refine Measurable.tsum fun y => ?_
      have h6 := (measurable_smooth_mean h.small' h.param h.mass x y).comp h2
      simp only [Function.comp_def] at h6
      exact h6
    exact h3.mul h4
  exact measurable_from_prod_countable_left (f := fun p : (ℝ × Field) × Site => latB ε g lam R p.1.1 p.1.2 p.2) key

theorem dm_latB (Ω : Type*) [MeasurableSpace Ω] (h : LatHyp ε g lam R) : DM Ω (latB ε g lam R) := fun X hX => by
  have h1 : Measurable fun p : (ℝ × Ω) × Site => ((p.1.1, X p.1.1 p.1.2), p.2) := (measurable_fst.fst.prodMk (hX.field.comp measurable_fst)).prodMk measurable_snd
  have h2 := (measurable_latB h).comp h1
  simp only [Function.comp_def] at h2
  exact h2

theorem tsum_smoothingKernel (u : ℝ) (x : Site) : ∑' y, ENNReal.ofReal (smoothingKernel u (x - y)) = 1 := by
  have h := hasSum_smoothingKernel u x
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun y => smoothingKernel_nonneg u _) h.summable, h.tsum_eq, ENNReal.ofReal_one]

/-- **The drift on the lattice is Lipschitz in the moments** (e.scal.contract). -/
theorem drift_lat {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [SFinite P] (h : LatHyp ε g lam R) : Drift P linearSources (kap ε) (latB ε g lam R) := by
  have hR : 0 < R := one_pos.trans_le h.one_le
  have hsR {s : ℝ} (hs : 1 ≤ s) : 0 < s * R := by positivity
  refine ⟨dm_latB Ω h, zero_mem_linearSources, fun s x hs => ?_, fun s hs b hb f f' hf hf' hm hm' δ hd x => ?_⟩
  · simp only [latB, smul_zero, meanAt_zero h.small' h.param (hsR hs), mul_zero, tsum_zero]
  have hb0 : 0 < b := one_pos.trans_le hb
  set u := s * R with hu
  have hu0 : 0 < u := hsR hs
  have hc : 0 ≤ u ^ (-bexp ε) := Real.rpow_nonneg hu0.le _
  let k : Ω → Field := fun ω => u ^ (-bexp ε) • f ω
  let k' : Ω → Field := fun ω => u ^ (-bexp ε) • f' ω
  have hk : Measurable k := (measurable_smul_field _).comp hf
  have hk' : Measurable k' := (measurable_smul_field _).comp hf'
  have h1 (z : Site) : nm P b (fun ω => ‖k ω z - k' ω z‖ₑ) ≤ ENNReal.ofReal (u ^ (-bexp ε)) * δ := by
    have e (ω : Ω) : ‖k ω z - k' ω z‖ₑ = ENNReal.ofReal (u ^ (-bexp ε)) * ‖f ω z - f' ω z‖ₑ := by
      simp only [k, k', Pi.smul_apply, smul_eq_mul]
      rw [← mul_sub, enorm_mul, Real.enorm_of_nonneg hc]
    have hz : Measurable fun ω => ‖f ω z - f' ω z‖ₑ := (((measurable_pi_apply z).comp hf).sub ((measurable_pi_apply z).comp hf')).enorm
    simp only [e]
    rw [nm_const_mul hb0 _ hz]
    exact mul_le_mul_right (hd z) _
  have h2 := nm_meanAt_sub_le h.small' h.param h.mass hu0 hb hk hk' (hm.mono fun ω hω => smul_mem_linearSources hω _) (hm'.mono fun ω hω => smul_mem_linearSources hω _) h1
  have hA : 0 ≤ alphaExp ε * cutMass ε u * u ^ bexp ε := mul_nonneg (mul_nonneg (alphaExp_pos h.small.1).le (cutMass_nonneg h.small' hu0)) (Real.rpow_nonneg hu0.le _)
  have hmm (y : Site) : Measurable fun ω => ‖meanAt ε g lam y (u, k ω) - meanAt ε g lam y (u, k' ω)‖ₑ :=
    (((measurable_meanAt h.small' h.param h.mass y).comp (measurable_const.prodMk hk)).sub ((measurable_meanAt h.small' h.param h.mass y).comp (measurable_const.prodMk hk'))).enorm
  have h3 (ω : Ω) : ‖latB ε g lam R s (f ω) x - latB ε g lam R s (f' ω) x‖ₑ ≤
      ENNReal.ofReal (alphaExp ε * cutMass ε u * u ^ bexp ε) * ∑' y, ENNReal.ofReal (smoothingKernel u (x - y)) * ‖meanAt ε g lam y (u, k ω) - meanAt ε g lam y (u, k' ω)‖ₑ := by
    rw [latB, latB, ← mul_sub, enorm_mul, Real.enorm_of_nonneg hA]
    refine mul_le_mul_right ((enorm_tsum_sub_le _ _).trans_eq (tsum_congr fun y => ?_)) _
    rw [← mul_sub, enorm_mul, Real.enorm_of_nonneg (smoothingKernel_nonneg _ _)]
  refine (nm_mono hb0 h3).trans ?_
  rw [nm_const_mul hb0 _ (Measurable.tsum fun y => (hmm y).const_mul _)]
  refine (mul_le_mul_right (nm_tsum_mul_le hb _ hmm h2) _).trans ?_
  rw [tsum_smoothingKernel, one_mul]
  have hm0 := cutMass_nonneg h.small' hu0
  have e : ENNReal.ofReal (alphaExp ε * cutMass ε u * u ^ bexp ε) * (cutSusceptibility ε g lam u * (ENNReal.ofReal (u ^ (-bexp ε)) * δ)) =
      ENNReal.ofReal (alphaExp ε) * (ENNReal.ofReal (cutMass ε u) * cutSusceptibility ε g lam u) * δ := by
    have e1 : ENNReal.ofReal (u ^ bexp ε) * ENNReal.ofReal (u ^ (-bexp ε)) = 1 := by
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hu0.le _), ← Real.rpow_add hu0, add_neg_cancel, Real.rpow_zero, ENNReal.ofReal_one]
    rw [ENNReal.ofReal_mul (mul_nonneg (alphaExp_pos h.small.1).le hm0), ENNReal.ofReal_mul (alphaExp_pos h.small.1).le]
    calc _ = ENNReal.ofReal (alphaExp ε) * (ENNReal.ofReal (cutMass ε u) * cutSusceptibility ε g lam u) * δ * (ENNReal.ofReal (u ^ bexp ε) * ENNReal.ofReal (u ^ (-bexp ε))) := by ring
      _ = _ := by rw [e1, mul_one]
  rw [e, ofReal_cutMass_mul h.small' h.param h.mass hu0, kap, ENNReal.ofReal_mul (alphaExp_pos h.small.1).le]
  gcongr
  exact h.running u (le_mul_of_one_le_left hR.le hs)

/-- A random field with bounded sixth moments grows at most linearly. -/
theorem ae_mem_linearSources {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {f : Ω → Field} (hf : Measurable f) {A : ℝ≥0∞} (hA : A ≠ ⊤) (h : ∀ x, nm P 6 (fun ω => ‖f ω x‖ₑ) ≤ A) :
    ∀ᵐ ω ∂P, f ω ∈ linearSources := by
  have h1 := ae_linearSources (Q := P) (D := fun _ => 0) (fun _ => le_rfl) summable_zero (f := fun _ => 0) (z := f) measurable_const hf (A := 0) (B := A ^ (6 : ℝ)) (by simp)
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hA) (by simp) fun x => by
      have := lintegral_rpow_le (by norm_num) (h x)
      simpa only [Real.enorm_eq_ofReal_abs, ENNReal.rpow_ofNat] using this
  simpa using h1

/-- The bound of one step with any bounds for the noise and the field. -/
theorem Drift.nm_step_lt {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] {P : Measure Ω} [SFinite P] {𝒢 : Set (E → ℝ)} {β κ b : ℝ} {B : ℝ → (E → ℝ) → E → ℝ} {N X : ℝ → Ω → E → ℝ}
    (h : Drift P 𝒢 κ B) (hβ : 0 < β) (hκ : κ / β ≤ 3 / 4) (hb : 1 ≤ b) (hN : JM N) (hX : JM X) (hg : Good P 𝒢 X) {M A : ℝ≥0∞} (hMt : M ≠ ⊤) (hAt : A ≠ ⊤) (hM : NmLe P b N M) (hA : NmLe P b X A) :
    ∃ A' : ℝ≥0∞, A' ≠ ⊤ ∧ NmLe P b (step β B N X) A' := by
  refine ⟨4 * max M A, ENNReal.mul_ne_top (by simp) (max_lt hMt.lt_top hAt.lt_top).ne, h.nm_step_le hβ hκ hb hN hX hg (fun s hs x => (hM s hs x).trans (le_max_left _ _)) fun s hs x => ?_⟩
  refine (hA s hs x).trans ((le_max_right M A).trans ?_)
  nth_rewrite 1 [← one_mul (max M A)]
  exact mul_le_mul_left (by norm_num) _

/-- The iteration on the lattice keeps the linear growth. -/
theorem keeps_lat {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [SFinite P] (h : LatHyp ε g lam R) {N : ℝ → Ω → Field} (hN : JM N) {M : ℝ → ℝ≥0∞} (hMt : ∀ b, 1 ≤ b → M b ≠ ⊤)
    (hM : ∀ b, 1 ≤ b → NmLe P b N (M b)) : Keeps P linearSources (bexp ε) (latB ε g lam R) N := by
  intro X hX hg hA s hs
  obtain ⟨A, hAt, hA⟩ := hA 6 (by norm_num)
  obtain ⟨A', hAt', hA'⟩ := (drift_lat (P := P) h).nm_step_lt (bexp_pos h.small.1) (kap_div_le h.small) (by norm_num) hN hX hg (hMt 6 (by norm_num)) hAt (hM 6 (by norm_num)) hA
  exact ae_mem_linearSources ((JM.step (dm_latB Ω h) hN hX).at s) hAt' (hA' s hs)

end Phi44Eps.Proofs.ObsCoupling
