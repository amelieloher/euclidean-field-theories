module

public import Phi44Eps.Proofs.S1112.Coupling.LatticeDrift
public import Phi44Eps.Proofs.S1112.Coupling.StarTest
import Phi44Eps.Proofs.S1112.Innovation.Paths
import Phi44Eps.Proofs.S5.Sources.Box
import Phi44Eps.Proofs.S9.LatticeChain.Kernels
import Phi44Eps.Proofs.S9.LogZ.Cumulants
import Phi44Eps.Proofs.S9.Transfer.Values
import Phi44Eps.Proofs.S10.Lipschitz.Lattice
import Phi44Eps.Proofs.S10.Unique.Mean
import Phi44Eps.Proofs.S10.Unique.Riemann
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

/-!
# The functional `dW_*(f)[q_{w,p}]` as a measurable function of the source, and its influence bound

Paper `paper/phi44eps.tex`, lines 3391, 3981–3990. `dW_*(f)[q]` is the limit of `dW_N(f)[q]` for the critical field with `g = 1`, `N ∈ ℕ`, and `dW_N(f)[q] = ∑_y N^{-β} q(y/N) m_N(f^N)(y)` (`runningWDeriv_eq`).
So it is a measurable function of `(w,p,f)` (`measurable_starF`), and for random sources Fatou's lemma and the influence of the source on the lattice give
`‖dW_*(f)[q] - dW_*(f')[q]‖_b ≤ (11/(10 d₁)) ∫q · sup_x ‖f(x) - f'(x)‖_b` (`nm_starF_sub_le`). This replaces (e.scal.lip), which is written with the profile `P_*`.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.ObsCoupling

open Phi44Eps.Proofs.LatticeChain Phi44Eps.Proofs.ObsInnovation

/-- The functions of at most linear growth. -/
@[expose] def LinGrowth (f : Space → ℝ) : Prop := ∃ A : ℝ, ∀ z, |f z| ≤ A * (1 + ‖z‖)

variable {ε lam : ℝ} {g : ℝ≥0∞}

/-- **The derivative of `W_u` as a sum over the lattice.** -/
theorem runningWDeriv_eq (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) (hg : IsFerroParam g (-lam)) (hlam : criticalMass ε g ≤ lam) {u : ℝ} (hu : 0 < u) {f q : Space → ℝ} (hf : LinGrowth f) (hq : IsCc q) :
    runningWDeriv ε g lam u f ![q] = ∑' y, u ^ (-bexp ε) * q (scaledSite u y) * meanAt ε g lam y (u, unitSource ε u f) := by
  have hk : unitSource ε u f ∈ linearSources := FixedLipschitz.isSource_unit hu hf
  have hμ := Sources.hasExpMoments_freeState (latticeLawExists_of_mem hε hg hlam hu hk)
  let s := (Transfer.finite_scaled hq.2 hu).toFinset
  have hs (x : Site) (hx : x ∉ s) : q (scaledSite u x) = 0 := by simpa [s] using hx
  have hi (y : Site) : Integrable (fun φ : Field => φ y) (cutLaw ε g lam u (unitSource ε u f)) := by
    have h1 := hμ.2 {y} 1
    simp only [Finset.sum_singleton, one_mul] at h1
    refine h1.mono' (measurable_pi_apply y).aestronglyMeasurable (.of_forall fun φ => ?_)
    rw [Real.norm_eq_abs]
    linarith [Real.add_one_le_exp |φ y|]
  rw [← FixedUnique.mean_eq, FixedUnique.mean]
  have h1 (φ : Field) : fieldPairing (unitSource ε u q) φ = ∑ y ∈ s, unitSource ε u q y * φ y := LogZ.fieldPairing_eq_linearSum (fun x hx => by rw [unitSource, hs x hx, mul_zero]) φ
  simp only [h1]
  rw [integral_finsetSum _ fun y _ => (hi y).const_mul _, tsum_eq_sum (s := s) fun y hy => by rw [hs y hy, mul_zero, zero_mul]]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [integral_const_mul, meanAt_eq hu hk]
  rfl

/-- The hypotheses on the critical field with `g = 1`. -/
structure StarHyp (ε : ℝ) : Prop where
  small : ε ∈ Icc (0 : ℝ) (1 / 10)
  param : IsFerroParam 1 (-criticalMass ε 1)
  running : ∀ᶠ N : ℕ in atTop, runningMass ε 1 (criticalMass ε 1) N ≤ 11 / 10
  lim : ∀ f q : Space → ℝ, Continuous f → LinGrowth f → IsCc q → Tendsto (fun R : ℝ => runningWDeriv ε 1 (criticalMass ε 1) R f ![q]) atTop (𝓝 (fixedWDeriv ε f ![q]))

theorem StarHyp.small' (h : StarHyp ε) : ε ∈ Icc (0 : ℝ) (1 / 5) := ⟨h.small.1, h.small.2.trans (by norm_num)⟩

/-- `dW_N(f)[q_{w,p}]` for `g = 1`. -/
@[expose] noncomputable def starSum (ε : ℝ) (N : ℕ) (w p : Space) (f : Space → ℝ) : ℝ :=
  ∑' y, ((N : ℝ) + 1) ^ (-bexp ε) * qt w p (scaledSite ((N : ℝ) + 1) y) * meanAt ε 1 (criticalMass ε 1) y ((N : ℝ) + 1, unitSource ε ((N : ℝ) + 1) f)

/-- `dW_*(f)[q_{w,p}]`. -/
@[expose] noncomputable def starF (ε : ℝ) (w p : Space) (f : Space → ℝ) : ℝ := limUnder atTop fun N : ℕ => starSum ε N w p f

theorem tendsto_starSum (h : StarHyp ε) (w p : Space) {f : Space → ℝ} (hf : Continuous f) (hg : LinGrowth f) : Tendsto (fun N : ℕ => starSum ε N w p f) atTop (𝓝 (fixedWDeriv ε f ![qt w p])) := by
  have h1 : Tendsto (fun N : ℕ => (N : ℝ) + 1) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  refine ((h.lim f (qt w p) hf hg (isCc_qt w p)).comp h1).congr fun N => ?_
  exact runningWDeriv_eq h.small' h.param le_rfl (by positivity) hg (isCc_qt w p)

theorem starF_eq (h : StarHyp ε) (w p : Space) {f : Space → ℝ} (hf : Continuous f) (hg : LinGrowth f) : starF ε w p f = fixedWDeriv ε f ![qt w p] := (tendsto_starSum h w p hf hg).limUnder_eq

theorem measurable_unitSource (ε R : ℝ) : Measurable (unitSource ε R) := by
  refine Measurable.of_eval fun x => ?_
  have h : Measurable fun f : Space → ℝ => f (scaledSite R x) := measurable_pi_apply _
  exact h.const_mul (R ^ (-((3 + alphaExp ε) / 2)))

theorem measurable_starSum (h : StarHyp ε) (N : ℕ) : Measurable fun x : (Space × Space) × (Space → ℝ) => starSum ε N x.1.1 x.1.2 x.2 := by
  refine Measurable.tsum fun y => ?_
  have h1 : Measurable fun x : (Space × Space) × (Space → ℝ) => qt x.1.1 x.1.2 (scaledSite ((N : ℝ) + 1) y) :=
    (continuous_qt.comp (continuous_id.prodMk continuous_const)).measurable.comp measurable_fst
  have h2 : Measurable fun x : (Space × Space) × (Space → ℝ) => (((N : ℝ) + 1, unitSource ε ((N : ℝ) + 1) x.2) : ℝ × Field) := measurable_const.prodMk ((measurable_unitSource _ _).comp measurable_snd)
  have h3 := (measurable_meanAt h.small' h.param le_rfl y).comp h2
  simp only [Function.comp_def] at h3
  exact (h1.const_mul _).mul h3

theorem measurable_starF (h : StarHyp ε) : Measurable fun x : (Space × Space) × (Space → ℝ) => starF ε x.1.1 x.1.2 x.2 :=
  (MeasureTheory.StronglyMeasurable.limUnder fun N => (measurable_starSum h N).stronglyMeasurable).measurable

/-- The integral of `q_{w,p}`. -/
@[expose] noncomputable def qmass (w p : Space) : ℝ≥0∞ := ∫⁻ y, ENNReal.ofReal (qt w p y)

theorem tendsto_riemann (w p : Space) : Tendsto (fun N : ℕ => ENNReal.ofReal (((N : ℝ) + 1) ^ (-3 : ℝ)) * ∑' y : Site, ENNReal.ofReal (qt w p (scaledSite ((N : ℝ) + 1) y))) atTop (𝓝 (qmass w p)) := by
  have hq := isCc_qt w p
  have hi : Integrable (qt w p) := hq.1.integrable_of_hasCompactSupport hq.2
  have e : qmass w p = ENNReal.ofReal (∫ y, qt w p y) := (ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun y => qt_nonneg w p y)).symm
  have h1 : Tendsto (fun R : ℝ => R ^ (-3 : ℝ) * ∑' x : Site, qt w p (scaledSite R x)) atTop (𝓝 (∫ y, qt w p y)) := by
    refine Metric.tendsto_atTop.2 fun δ hδ => ?_
    obtain ⟨r, -, hr⟩ := FixedUnique.exists_riemann one_pos (q := fun _ : Fin 1 => qt w p) (fun _ => hq) (half_pos hδ)
    refine ⟨r, fun R hR => ?_⟩
    have := hr R hR 0
    simp only [Fin.prod_univ_one, Pi.zero_apply, add_zero, KernelNorm.tupleInt] at this
    rw [Real.dist_eq]
    linarith
  have h2 : Tendsto (fun N : ℕ => (N : ℝ) + 1) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  rw [e]
  refine ((ENNReal.continuous_ofReal.tendsto _).comp (h1.comp h2)).congr fun N => ?_
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hs : Summable fun y : Site => qt w p (scaledSite ((N : ℝ) + 1) y) := summable_of_hasFiniteSupport (Transfer.finite_scaled hq.2 hN)
  simp only [Function.comp_apply]
  rw [ENNReal.ofReal_mul (Real.rpow_nonneg hN.le _), ENNReal.ofReal_tsum_of_nonneg (fun y => qt_nonneg _ _ _) hs]

/-- The constant `11/(10 d₁)`. -/
@[expose] noncomputable def starC (ε : ℝ) : ℝ := 11 / 10 / cutMass ε 1

theorem cutMass_one_pos (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) : 0 < cutMass ε 1 := by
  rw [cutMass, Real.one_rpow]
  exact div_pos one_pos (Real.Gamma_pos_of_pos (by unfold alphaExp; linarith [hε.2]))

section Random

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [SFinite P] {b : ℝ}

theorem nm_starSum_sub_le (h : StarHyp ε) (hb : 1 ≤ b) (N : ℕ) (hN : runningMass ε 1 (criticalMass ε 1) ((N : ℝ) + 1) ≤ 11 / 10) (w p : Space) {f f' : Ω → Space → ℝ} (hf : Measurable f) (hf' : Measurable f')
    (hm : ∀ᵐ ω ∂P, LinGrowth (f ω)) (hm' : ∀ᵐ ω ∂P, LinGrowth (f' ω)) {δ : ℝ≥0∞} (hd : ∀ z, nm P b (fun ω => ‖f ω z - f' ω z‖ₑ) ≤ δ) :
    nm P b (fun ω => ‖starSum ε N w p (f ω) - starSum ε N w p (f' ω)‖ₑ) ≤
      ENNReal.ofReal (starC ε) * (ENNReal.ofReal (((N : ℝ) + 1) ^ (-3 : ℝ)) * ∑' y : Site, ENNReal.ofReal (qt w p (scaledSite ((N : ℝ) + 1) y))) * δ := by
  have hb0 : 0 < b := one_pos.trans_le hb
  set u : ℝ := (N : ℝ) + 1 with hu
  have hu0 : 0 < u := by positivity
  set c := u ^ (-bexp ε) with hc
  have hc0 : 0 ≤ c := Real.rpow_nonneg hu0.le _
  let k : Ω → Field := fun ω => unitSource ε u (f ω)
  let k' : Ω → Field := fun ω => unitSource ε u (f' ω)
  have hk : Measurable k := (measurable_unitSource _ _).comp hf
  have hk' : Measurable k' := (measurable_unitSource _ _).comp hf'
  have h1 (z : Site) : nm P b (fun ω => ‖k ω z - k' ω z‖ₑ) ≤ ENNReal.ofReal c * δ := by
    have e (ω : Ω) : ‖k ω z - k' ω z‖ₑ = ENNReal.ofReal c * ‖f ω (scaledSite u z) - f' ω (scaledSite u z)‖ₑ := by
      change ‖c * f ω (scaledSite u z) - c * f' ω (scaledSite u z)‖ₑ = _
      rw [← mul_sub, enorm_mul, Real.enorm_of_nonneg hc0]
    have hz : Measurable fun ω => ‖f ω (scaledSite u z) - f' ω (scaledSite u z)‖ₑ := (((measurable_pi_apply _).comp hf).sub ((measurable_pi_apply _).comp hf')).enorm
    simp only [e]
    rw [nm_const_mul hb0 _ hz]
    exact mul_le_mul_right (hd _) _
  have h2 := nm_meanAt_sub_le h.small' h.param le_rfl hu0 hb hk hk' (hm.mono fun ω hω => FixedLipschitz.isSource_unit hu0 hω) (hm'.mono fun ω hω => FixedLipschitz.isSource_unit hu0 hω) h1
  have hmm (y : Site) : Measurable fun ω => ‖meanAt ε 1 (criticalMass ε 1) y (u, k ω) - meanAt ε 1 (criticalMass ε 1) y (u, k' ω)‖ₑ :=
    (((measurable_meanAt h.small' h.param le_rfl y).comp (measurable_const.prodMk hk)).sub ((measurable_meanAt h.small' h.param le_rfl y).comp (measurable_const.prodMk hk'))).enorm
  have h3 (ω : Ω) : ‖starSum ε N w p (f ω) - starSum ε N w p (f' ω)‖ₑ ≤
      ∑' y, ENNReal.ofReal (c * qt w p (scaledSite u y)) * ‖meanAt ε 1 (criticalMass ε 1) y (u, k ω) - meanAt ε 1 (criticalMass ε 1) y (u, k' ω)‖ₑ := by
    refine (enorm_tsum_sub_le _ _).trans_eq (tsum_congr fun y => ?_)
    rw [← mul_sub, enorm_mul, Real.enorm_of_nonneg (mul_nonneg hc0 (qt_nonneg _ _ _))]
  refine (nm_mono hb0 h3).trans ((nm_tsum_mul_le hb _ hmm h2).trans ?_)
  have hd1 := cutMass_one_pos h.small'
  have hχ := ofReal_cutMass_mul h.small' h.param le_rfl hu0
  -- the powers of `u`
  have hdu : cutMass ε u = cutMass ε 1 * u ^ (-alphaExp ε) := by simp only [cutMass, Real.one_rpow]; ring
  have hcc : c * c = u ^ (-3 : ℝ) * ((cutMass ε 1)⁻¹ * cutMass ε u) := by
    rw [hdu, inv_mul_cancel_left₀ hd1.ne', hc, ← Real.rpow_add hu0, ← Real.rpow_add hu0, bexp]
    congr 1
    ring
  have hdu0 := cutMass_nonneg h.small' hu0
  simp only [ENNReal.ofReal_mul hc0, ENNReal.tsum_mul_left]
  calc _ = (ENNReal.ofReal c * ENNReal.ofReal c) * (∑' y, ENNReal.ofReal (qt w p (scaledSite u y))) * cutSusceptibility ε 1 (criticalMass ε 1) u * δ := by ring
    _ = ENNReal.ofReal (cutMass ε 1)⁻¹ * (ENNReal.ofReal (cutMass ε u) * cutSusceptibility ε 1 (criticalMass ε 1) u) * (ENNReal.ofReal (u ^ (-3 : ℝ)) * ∑' y, ENNReal.ofReal (qt w p (scaledSite u y))) * δ := by
        rw [← ENNReal.ofReal_mul hc0, hcc, ENNReal.ofReal_mul (Real.rpow_nonneg hu0.le _), ENNReal.ofReal_mul (inv_nonneg.2 hd1.le)]
        ring
    _ ≤ ENNReal.ofReal (starC ε) * (ENNReal.ofReal (u ^ (-3 : ℝ)) * ∑' y, ENNReal.ofReal (qt w p (scaledSite u y))) * δ := by
        rw [hχ, ← ENNReal.ofReal_mul (inv_nonneg.2 hd1.le)]
        refine mul_le_mul_left (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _) _
        rw [starC, div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left hN (inv_nonneg.2 hd1.le)

/-- **The influence of a random source on `dW_*(f)[q_{w,p}]`** (e.scal.lip). -/
theorem nm_starF_sub_le (h : StarHyp ε) (hb : 1 ≤ b) (w p : Space) {f f' : Ω → Space → ℝ} (hf : Measurable f) (hf' : Measurable f') (hm : ∀ᵐ ω ∂P, Continuous (f ω) ∧ LinGrowth (f ω))
    (hm' : ∀ᵐ ω ∂P, Continuous (f' ω) ∧ LinGrowth (f' ω)) {δ : ℝ≥0∞} (hδ : δ ≠ ⊤) (hd : ∀ z, nm P b (fun ω => ‖f ω z - f' ω z‖ₑ) ≤ δ) :
    nm P b (fun ω => ‖starF ε w p (f ω) - starF ε w p (f' ω)‖ₑ) ≤ ENNReal.ofReal (starC ε) * qmass w p * δ := by
  have hms (N : ℕ) {f : Ω → Space → ℝ} (hf : Measurable f) : Measurable fun ω => starSum ε N w p (f ω) := by
    have h1 : Measurable fun ω => ((w, p), f ω) := measurable_const.prodMk hf
    have h2 := (measurable_starSum h N).comp h1
    simp only [Function.comp_def] at h2
    exact h2
  have h1 : Tendsto (fun N : ℕ => ENNReal.ofReal (starC ε) * (ENNReal.ofReal (((N : ℝ) + 1) ^ (-3 : ℝ)) * ∑' y : Site, ENNReal.ofReal (qt w p (scaledSite ((N : ℝ) + 1) y))) * δ) atTop
      (𝓝 (ENNReal.ofReal (starC ε) * qmass w p * δ)) :=
    ENNReal.Tendsto.mul_const (ENNReal.Tendsto.const_mul (tendsto_riemann w p) (.inr ENNReal.ofReal_ne_top)) (.inr hδ)
  refine nm_le_of_tendsto (one_pos.trans_le hb) (F := fun N ω => ‖starSum ε N w p (f ω) - starSum ε N w p (f' ω)‖ₑ) (fun N => ((hms N hf).sub (hms N hf')).enorm) ?_ ?_ h1
  · filter_upwards [hm, hm'] with ω hω hω'
    rw [starF_eq h w p hω.1 hω.2, starF_eq h w p hω'.1 hω'.2]
    exact ((tendsto_starSum h w p hω.1 hω.2).sub (tendsto_starSum h w p hω'.1 hω'.2)).enorm
  · have h2 := (tendsto_add_atTop_nat 1).eventually h.running
    filter_upwards [h2] with N hN
    refine nm_starSum_sub_le h hb N (by exact_mod_cast hN) w p hf hf' (hm.mono fun ω hω => hω.2) (hm'.mono fun ω hω => hω.2) hd

theorem linGrowth_zero : LinGrowth 0 := ⟨0, fun z => by simp⟩

theorem starF_zero (h : StarHyp ε) (w p : Space) : starF ε w p 0 = 0 := by
  have h1 (N : ℕ) : starSum ε N w p 0 = 0 := by
    have h2 : unitSource ε ((N : ℝ) + 1) 0 = 0 := FixedUnique.unitSource_zero
    simp only [starSum, h2, meanAt_zero h.small' h.param (by positivity : (0 : ℝ) < (N : ℝ) + 1), mul_zero, tsum_zero]
  rw [starF]
  simp only [h1]
  exact tendsto_const_nhds.limUnder_eq

end Random

end Phi44Eps.Proofs.ObsCoupling
