module

public import Phi44.Statements.S1314.InfVol
public import Phi44.Statements.S1314.Kernel
public import Phi44.Statements.S1314.Source
public import Phi44.Statements.S1314.DynLimit
public import Phi44.Statements.S12.ResponseComparison
public import Phi44.Statements.S12.ResponseIdentities
public import Phi44.Statements.Foundations.S12.Existence
public import Phi44.Statements.S8b.TunedMass
public import Phi44.Statements.S8b.Exports
public import Phi44.Statements.S9.TunedTori
public import Phi44.Statements.S9.CriticalPoint
public import Phi44.Statements.Foundations.S9.Correlation
public import Phi44.Statements.Foundations.Fnd.Fourier
import Phi44.Proofs.S1314.InfVol.Grid
import Phi44.Proofs.S1314.InfVol.ResponseLimit
import Phi44.Proofs.S1314.InfVol.Spectrum
import Phi44.Proofs.S1314.Mobility.TunedExtract
import Phi44.Proofs.S1314.Mobility.Eventually
import Phi44.Proofs.S1314.Analytic.TorusSolutions
import Phi44.Proofs.S1314.Analytic.Momentum
import Phi44.Proofs.S1011.Cov.SpectralUniqueness
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# Lemma 13.7, limits

The Laplace integrals and their derivatives converge on the growing tori
(lines 4687–4691). The response identity and the large-radius approximation
then identify the limiting inverse wave norm and the two response limits
(lines 4693–4703). The weighted spectral measures identify the limit with
the reciprocal of the critical spectral density (lines 4705–4709).
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace Phi44.Proofs

open InfVol MobilityAux

private theorem approximationError_tendsto (B C : ℝ) :
    Tendsto (fun r : ℝ => (r ^ 2)⁻¹ * (B + C * r)) atTop (𝓝 0) := by
  have ht := tendsto_inv_atTop_zero (𝕜 := ℝ)
  have he := ((ht.pow 2).const_mul B).add (ht.const_mul C)
  simp only [zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero, add_zero] at he
  refine he.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  change B * r⁻¹ ^ 2 + C * r⁻¹ = (r ^ 2)⁻¹ * (B + C * r)
  field_simp [hr.ne']

private theorem infimum_of_radius_limit {a : ℝ → ℝ}
    (h₀ : ∀ r > 0, 0 ≤ a r) (ha : AntitoneOn a (Ioi 0)) :
    Tendsto a atTop (𝓝 (⨅ r : Ioi (0 : ℝ), a r)) := by
  apply tendsto_comp_val_Ioi_atTop.mp
  apply tendsto_atTop_ciInf
  · exact fun r r' h => ha r.property r'.property h
  · exact ⟨0, fun _ ⟨r, hr⟩ => hr ▸ h₀ r r.property⟩

private theorem alpha_hasDerivAt {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {φ : ℝ → Ω → Field} {p : Fin 4 → ℝ} {R d : ℝ}
    (h : HasDerivAt (fun r => (dynSymbol φ P r p).re) d R) :
    HasDerivAt (fun r => alphaSymbol φ P r p)
      (2 * R * ((dynSymbol φ P R p).re - symbolAtInfinity φ P p) + R ^ 2 * d) R := by
  have hp : HasDerivAt (fun r : ℝ => r ^ 2) (2 * R) R := by
    simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using hasDerivAt_pow 2 R
  exact hp.mul (h.sub_const _)

/-- Lemma 13.7 (l.infvol), limits at the critical mass. -/
theorem infiniteVolumePartLimits_of (h1 : Phi44.KernelTorus.Stmt) (h2 : Phi44.KernelZ4.Stmt)
    (h3 : Phi44.KernelTunedLimit.Stmt) (h4 : Phi44.ResponseAllMomenta.Stmt)
    (h5 : Phi44.ResponseComparison.Stmt) (h6 : Phi44.ResponseIdentities.Stmt)
    (h7 : Phi44.ResponseFamily.ExistsUnique.Stmt) (h8 : Phi44.TunedMass.Stmt)
    (h9 : Phi44.FlowExports.Stmt) (_h10 : Phi44.InfraredBound.Stmt) (h11 : Phi44.TunedTori.Stmt)
    (h12 : Phi44.CriticalPoint.Stmt) (h13 : Phi44.TorusLangevinExists.Stmt)
    (_h14 : Phi44.RiemannSum.Stmt) (_h15 : Phi44.ChainConsistency.Stmt)
    (_h16 : Phi44.ChainDomination.Stmt) : Phi44.InfiniteVolume.partLimits.Stmt := by
  classical
  obtain ⟨g₂, hg₂, h2⟩ := h2
  obtain ⟨g₁₂, hg₁₂, _, _, c, hc, h12⟩ := h12
  refine tunedEventually_mono ?_ (tunedEventually_and (tunedMass_extract h8)
    (tunedEventually_and (tuned_wavePrecision_bound h9)
      (tunedEventually_and h3 (tunedEventually_and h4 (tunedEventually_and h5 h11)))))
  intro D ⟨⟨⟨Clow, hClow, Cup, hCup, h8D⟩, hb₃⟩,
    ⟨Cex, _, _, hEven, h9D⟩, ⟨Cker, hCker, h3D⟩, ⟨Cwall, hCwall, h4D⟩, ⟨Ccmp, hCcmp, h5D⟩, h11D⟩
  have hb : 1 < D.b := lt_of_lt_of_le (by norm_num) hb₃
  have hL : Tendsto D.side atTop atTop := by
    apply tendsto_atTop.mpr
    intro N
    exact ((tendsto_tunedSide_atTop D hb).eventually_ge_atTop (N : ℝ)).mono fun _ h => by exact_mod_cast h
  filter_upwards [h8D, h9D, h3D, h4D, h5D, h11D, Ioo_mem_nhdsGT hg₂, Ioo_mem_nhdsGT hg₁₂]
    with g h8g h9g h3g h4g h5g h11g hg2 hg12
  have hg := hg2.1
  obtain ⟨Ghat, hGhat, hGb⟩ := (h12 g hg hg12.2.le).2.2.2.2.2.2.2.2.2.2
  intro T Ω _ P _ ξ φ hφ
  obtain ⟨_, hkDer, _, hkMass, hkInt⟩ := h2 g hg2 Ω P ξ φ hφ
  obtain ⟨hMassUpper, hTuned⟩ := h3g T
  have hTori := TunedTori.Stmt.tunedFlow h11g T
  have hMassAbs : ∀ᶠ M in atTop, |T.lam M| ≤ |criticalMass g| + 1 :=
    hTori.1.abs.eventually_le_const (lt_add_one _)
  let Ωs M := Ω × TorusField (D.side M)
  let Ps (M : ℕ) : Measure (Ωs M) := P.prod (T.gibbs M)
  let instInfVolGibbs (M : ℕ) : IsProbabilityMeasure (T.gibbs M) :=
    analytic_torusGibbs_probability (D.side M) (T.lam M) g hg
  let instInfVolProduct (M : ℕ) : IsProbabilityMeasure (Ps M) := by dsimp [Ps]; infer_instance
  choose ξs φs hsol using fun M : ℕ =>
    exists_torus_solution_from_lattice_noise h13 P hφ.noise (D.side M) (T.lam M) g hg
  have hTor M := (h1 (D.side M) (T.lam M) g hg (Ωs M) (Ps M) (ξs M) (φs M) (hsol M)).2.2.2.2.2
  have hTun := hTuned Ω P ξ φ hφ
  have hCan := hTun Ωs Ps ξs φs (fun M _ => hsol M)
  have hInv (R : ℝ) (p : Fin 4 → ℝ) :
      dynSymbolInv φ P R p = laplace (latticeTime φ P p) (R ^ 2)⁻¹ :=
    dynSymbolInv_eq_laplace φ P (fun t ht x => (hkDer t ht.le x).2) R p
  have hgrid (p : Fin 4 → ℝ) (hp : p ∈ brillouinZone) :=
    exists_torusMomentumBZ_tendsto D.side (tendsto_tunedSide_atTop D hb) hp
  have htrack {p : Fin 4 → ℝ} {ks : ∀ M, TorusSite (D.side M)}
      (hp : Tendsto (fun M => torusMomentumBZ (ks M)) atTop (𝓝 p))
      {R : ℝ} (hR : 0 < R) :=
    tendsto_torus_laplace T (Ps := Ps) (fun M _ => hsol M) h1 hg hL hMassAbs hCan hp
      (show 0 < (R ^ 2)⁻¹ by positivity)
  have hInvPosBZ (p : Fin 4 → ℝ) (hp : p ∈ brillouinZone) (R : ℝ) (hR : 0 < R) :
      (dynSymbolInv φ P R p).im = 0 ∧ 0 < (dynSymbolInv φ P R p).re := by
    obtain ⟨ks, hks⟩ := hgrid p hp
    apply laplace_real_pos_of_symbol_bounds (a := fun M => torusDynSymbol (φs M) (Ps M) R (ks M))
      (v := fun M => torusDynSymbolInv (φs M) (Ps M) R (ks M)) (lower := (R ^ 2)⁻¹)
      (upper := (R ^ 2)⁻¹ + 16 + Cker) (by positivity) (by positivity)
    · filter_upwards [eventually_ge_atTop (1 : ℕ)] with M hM
      have hh := hTor M R hR (ks M)
      refine ⟨hh.2.1, hh.2.2.2.1, hh.2.2.2.2.1.trans ?_, rfl⟩
      linarith only [latticeSymbol_le_sixteen (torusMomentum (ks M)), show T.lam M + 3 * g * ∫ ψ, ψ 0 ^ 2 ∂torusGibbs (D.side M) (T.lam M) g ≤ Cker from
        hMassUpper M hM]
    · simpa only [hInv, torusDynSymbolInv_eq_laplace] using (htrack hks hR).1
  have hInvPer (p : Fin 4 → ℝ) (n : Site) (R : ℝ) :
      dynSymbolInv φ P R (fun k => p k + (2 * Real.pi) * n k) = dynSymbolInv φ P R p :=
    inv_injective (dynSymbol_add_period φ P R p n)
  have hInvPos (p : Fin 4 → ℝ) (R : ℝ) (hR : 0 < R) :
      (dynSymbolInv φ P R p).im = 0 ∧ 0 < (dynSymbolInv φ P R p).re := by
    obtain ⟨q, hq, n, hqn⟩ := exists_brillouin_representative p
    rw [funext hqn, hInvPer]
    exact hInvPosBZ q hq R hR
  have hne (p : Fin 4 → ℝ) (R : ℝ) (hR : 0 < R) : laplace (latticeTime φ P p) (R ^ 2)⁻¹ ≠ 0 := by
    rw [← hInv]
    intro hz
    exact (hInvPos p R hR).2.ne' (congrArg Complex.re hz)
  have hTorusLimit (p : Fin 4 → ℝ) (ks : ∀ M, TorusSite (D.side M))
      (hp : Tendsto (fun M => torusMomentumBZ (ks M)) atTop (𝓝 p)) (R : ℝ) (hR : 0 < R)
      (X : ℕ → Type) [∀ M, MeasurableSpace (X M)] (Q : ∀ M, Measure (X M)) [∀ M, IsProbabilityMeasure (Q M)]
      (η : ∀ M, (ℝ × TorusSite (D.side M) → ℝ) → X M → ℝ) (ψ : ∀ M, ℝ → X M → TorusField (D.side M))
      (hψ : ∀ M, 1 ≤ M → IsTorusLangevinSolution (D.side M) (T.lam M) g (T.gibbs M) (η M) (ψ M) (Q M)) :
      Tendsto (fun M => torusDynSymbol (ψ M) (Q M) R (ks M)) atTop (𝓝 (dynSymbol φ P R p)) := by
    have hl := tendsto_torus_laplace T hψ h1 hg hL hMassAbs (hTun X Q η ψ hψ) hp
      (show 0 < (R ^ 2)⁻¹ by positivity)
    simpa only [dynSymbol, torusDynSymbol, hInv, torusDynSymbolInv_eq_laplace] using hl.1.inv₀ (hne p R hR)
  have hReLimit {p : Fin 4 → ℝ} {ks : ∀ M, TorusSite (D.side M)}
      (hp : Tendsto (fun M => torusMomentumBZ (ks M)) atTop (𝓝 p)) (R : ℝ) (hR : 0 < R) :
      Tendsto (fun M => (torusDynSymbol (φs M) (Ps M) R (ks M)).re) atTop (𝓝 ((dynSymbol φ P R p).re)) :=
    Complex.continuous_re.continuousAt.tendsto.comp
      (hTorusLimit p ks hp R hR Ωs Ps ξs φs (fun M _ => hsol M))
  have hReOrder (p : Fin 4 → ℝ) (R : ℝ) (hR : 0 < R) :
      (R ^ 2)⁻¹ ≤ (dynSymbol φ P R p).re ∧
        ∀ R' : ℝ, R ≤ R' → (dynSymbol φ P R' p).re ≤ (dynSymbol φ P R p).re := by
    obtain ⟨q, hq, n, hqn⟩ := exists_brillouin_representative p
    obtain ⟨ks, hks⟩ := hgrid q hq
    have he (r : ℝ) : dynSymbol φ P r p = dynSymbol φ P r q := by
      rw [funext hqn, dynSymbol_add_period]
    refine ⟨?_, fun R' hR' => ?_⟩
    · rw [he R]
      exact ge_of_tendsto (hReLimit hks R hR) (Eventually.of_forall fun M => (hTor M R hR (ks M)).2.2.2.1)
    · rw [he R, he R']
      exact le_of_tendsto_of_tendsto' (hReLimit hks R' (hR.trans_le hR')) (hReLimit hks R hR)
        (fun M => (hTor M R hR (ks M)).2.2.2.2.2.2.1 R' hR')
  have hInfinity (p : Fin 4 → ℝ) :
      Tendsto (fun R => (dynSymbol φ P R p).re) atTop (𝓝 (symbolAtInfinity φ P p)) :=
    infimum_of_radius_limit (fun r hr => (by positivity : 0 ≤ (r ^ 2)⁻¹).trans (hReOrder p r hr).1)
      (fun r hr r' _ hrr' => (hReOrder p r hr).2 r' hrr')
  have hInfPer (p : Fin 4 → ℝ) (n : Site) :
      symbolAtInfinity φ P (fun k => p k + (2 * Real.pi) * n k) = symbolAtInfinity φ P p := by
    simp only [symbolAtInfinity, dynSymbol_add_period]
  have hInf₀ (p : Fin 4 → ℝ) : 0 ≤ symbolAtInfinity φ P p :=
    ge_of_tendsto (hInfinity p) ((eventually_gt_atTop (0 : ℝ)).mono fun r hr =>
      (by positivity : 0 ≤ (r ^ 2)⁻¹).trans (hReOrder p r hr).1)
  have hKernelNorm (p : Fin 4 → ℝ) : ∀ᵐ t ∂timeMeasure, ‖latticeTime φ P p t‖ ≤ 1 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi (μ := volume) (s := Ioi (0 : ℝ))] with t ht
    obtain ⟨hb', hd, hs⟩ := hkMass t (show 0 < t from ht).le
    exact latticeFourier_bound (fun x => (hb' x).1) hd hs p
  have hLatDer (p : Fin 4 → ℝ) (R : ℝ) (hR : 0 < R) :
      HasDerivAt (fun r => (dynSymbol φ P r p).re) (radiusDerivative (latticeTime φ P p) R) R := by
    simpa only [dynSymbol, hInv] using hasDerivAt_laplaceInv_re (aestronglyMeasurable_latticeTime φ P p)
      (hKernelNorm p) hR (hne p R hR)
  let B := 1 + Ccmp * g ^ 2
  let V := 2 * (Cwall * (Cup * g)) ^ 2
  let err (R : ℝ) := (R ^ 2)⁻¹ * (B + V * R)
  have herr : Tendsto err atTop (𝓝 0) := approximationError_tendsto B V
  have hresponse (p : Fin 4 → ℝ) (ks : ∀ M, TorusSite (D.side M))
      (hp : Tendsto (fun M => torusMomentumBZ (ks M)) atTop (𝓝 p))
      (A : ℕ → ℝ → ℝ) (Z : ∀ M, ℝ → TorusField (D.side M) → ℂ)
      (G : ∀ M, ℝ → TorusField (D.side M) → TorusSite (D.side M) → ℂ)
      (hAZ : ∀ M, 1 ≤ M → IsResponseFamily (T.gibbs M) (wave (ks M)) (waveCoeff (ks M)) (A M) (Z M) (G M)) :
      Tendsto (fun M => wavePrecision T M (ks M)) atTop (𝓝 (symbolAtInfinity φ P p)) ∧
      (∀ R ≥ 1, dist (symbolAtInfinity φ P p) ((dynSymbol φ P R p).re) ≤ err R) ∧
      ∀ R : ℝ, 0 < R →
        Tendsto (fun M => responseCoeff (T.gibbs M) (wave (ks M)) (Z M R)) atTop (𝓝 (alphaSymbol φ P R p)) ∧
        Tendsto (fun M => (sqNorm (T.gibbs M)
          (nonlinearResponse (T.gibbs M) (wave (ks M)) (Z M R))).toReal) atTop
          (𝓝 (responseSqNormZ4 φ P R p)) := by
    let a M r := (torusDynSymbol (φs M) (Ps M) r (ks M)).re
    let α M r := responseCoeff (T.gibbs M) (wave (ks M)) (Z M r)
    have hId M hM r hr := h6 (D.side M) (T.lam M) g hg (ks M) (A M) (Z M) (G M) (hAZ M hM) r hr
    have he (M : ℕ) (hM : 1 ≤ M) (r : ℝ) (hr : 0 < r) : a M r = wavePrecision T M (ks M) + (r ^ 2)⁻¹ * α M r := by
      have hn := response_number_eq hg h7 (hAZ M hM)
        (fun r hr => (hTor M r hr (ks M)).2.2.2.2.2.2.2) r hr
      exact hn.symm.trans (hId M hM r hr).2.2.2.1
    have hsmall M hM r hr :=
      (h5g T M hM (ks M) (A M) (Z M) (G M) (hAZ M hM) r r hr le_rfl).2.2.2.2.2
    have hband (m : ℕ) : ∀ᶠ M in atTop, ∀ r ∈ Icc (D.ell m) (D.ell (m + 1)),
        sqNorm (T.gibbs M) (nonlinearResponse (T.gibbs M) (wave (ks M)) (Z M r)) ≤
          ENNReal.ofReal ((Cwall * T.coup M m * r) ^ 2) := by
      obtain ⟨M₀, hM₀⟩ := h4g T m
      exact ((eventually_ge_atTop M₀).and (eventually_ge_atTop (1 : ℕ))).mono fun M hM =>
        hM₀ M hM.1 hM.2 (ks M) (A M) (Z M) (G M) (hAZ M hM.2)
    have hcoupling (M : ℕ) (hM : 1 ≤ M) (m : ℕ) (hm : m ≤ M) : 0 ≤ T.coup M m ∧ T.coup M m ≤ Cup * g := by
      have ho := h8g T M hM m hm
      refine ⟨le_trans (by positivity) ho.1, ho.2.1.trans ?_⟩
      have hd := div_le_div_of_nonneg_left hCup.le (inv_pos.mpr hg)
        (le_add_of_nonneg_right (Nat.cast_nonneg (α := ℝ) m))
      simpa only [div_inv_eq_mul] using hd
    have herror (R : ℝ) (hR : 1 ≤ R) :
        ∀ᶠ M in atTop, dist (wavePrecision T M (ks M)) (a M R) ≤ err R := by
      have hR' := zero_lt_one.trans_le hR
      filter_upwards [eventually_ge_atTop (1 : ℕ),
        eventually_responseCoeff_bound T hb hg h6 hcoupling ks A Z G hAZ
          (fun M hM => ⟨(hsmall M hM 1 zero_lt_one).1,
            by simpa only [one_pow, mul_one, TunedFlow.gibbs, TunedSetup.side, spinLaw]
              using (hsmall M hM 1 zero_lt_one).2.2⟩)
          hband hCwall.le hR] with M hM hα
      have hα₀ : 0 ≤ α M R := zero_le_one.trans (hsmall M hM R hR').1
      rw [Real.dist_eq, he M hM R hR', sub_add_eq_sub_sub, sub_self, zero_sub, abs_neg,
        abs_of_nonneg (mul_nonneg (by positivity) hα₀)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      dsimp only [B, V, α] at hα ⊢
      have hV : 0 ≤ V := by dsimp [V]; positivity
      linarith only [hα, hV]
    have hX := tendsto_of_radius_approximation (hInfinity p) herr
      (fun r hr => hReLimit hp r (zero_lt_one.trans_le hr)) herror
    refine ⟨hX, fun R hR => le_of_tendsto
      (hX.dist (hReLimit hp R (zero_lt_one.trans_le hR))) (herror R hR), ?_⟩
    intro R hR
    have hαeq (M : ℕ) (hM : 1 ≤ M) (r : ℝ) (hr : 0 < r) : α M r = r ^ 2 * (a M r - wavePrecision T M (ks M)) := by
      rw [he M hM r hr, add_sub_cancel_left, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hr.ne'), one_mul]
    have hal := ((hReLimit hp R hR).sub hX).const_mul (R ^ 2)
    refine ⟨hal.congr' ((eventually_ge_atTop (1 : ℕ)).mono fun M hM => (hαeq M hM R hR).symm), ?_⟩
    have hrad := tendsto_radiusDerivative (htrack hp hR).1 (htrack hp hR).2 (hne p R hR)
    have hwlim := ((((hReLimit hp R hR).sub hX).const_mul (2 * R)).add
      (hrad.const_mul (R ^ 2))).const_mul (R ^ 3 / 2)
    have hLatW : responseSqNormZ4 φ P R p = R ^ 3 / 2 *
        (2 * R * ((dynSymbol φ P R p).re - symbolAtInfinity φ P p) +
          R ^ 2 * radiusDerivative (latticeTime φ P p) R) := by
      rw [responseSqNormZ4, (alpha_hasDerivAt (hLatDer p R hR)).deriv]
    rw [hLatW]
    refine hwlim.congr' ((eventually_ge_atTop (1 : ℕ)).mono fun M hM => ?_)
    have hnt : laplace (torusTime (φs M) (Ps M) (ks M)) (R ^ 2)⁻¹ ≠ 0 := by
      rw [← torusDynSymbolInv_eq_laplace]
      intro hzero
      have hle := (hTor M R hR (ks M)).2.2.2.1
      rw [torusDynSymbol, hzero, inv_zero, Complex.zero_re] at hle
      exact (not_le_of_gt (by positivity : 0 < (R ^ 2)⁻¹)) hle
    have hdt : HasDerivAt (a M) (radiusDerivative (torusTime (φs M) (Ps M) (ks M)) R) R := by
      have hbound : ∀ᵐ t ∂timeMeasure, ‖torusTime (φs M) (Ps M) (ks M) t‖ ≤ 1 := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi (μ := volume) (s := Ioi (0 : ℝ))] with t ht
        obtain ⟨htx, hts⟩ := (h1 (D.side M) (T.lam M) g hg (Ωs M) (Ps M) (ξs M) (φs M)
          (hsol M)).2.2.2.1 t (show 0 < t from ht).le
        exact torusFourier_bound (fun x => (htx x).1) hts _
      simpa only [a, torusDynSymbol, torusDynSymbolInv_eq_laplace] using
        hasDerivAt_laplaceInv_re (aestronglyMeasurable_torusTime _ _ _) hbound hR hnt
    exact (response_derivative_value hR (he M hM) hdt (hId M hM R hR).2.2.2.2.1).symm
  have hWave (p : Fin 4 → ℝ) (ks : ∀ M, TorusSite (D.side M))
      (hp : Tendsto (fun M => torusMomentumBZ (ks M)) atTop (𝓝 p)) :
      Tendsto (fun M => wavePrecision T M (ks M)) atTop (𝓝 (symbolAtInfinity φ P p)) ∧
        ∀ R ≥ 1, dist (symbolAtInfinity φ P p) ((dynSymbol φ P R p).re) ≤ err R := by
    choose A Z G hAZ using fun M => (h7 (D.side M) (T.lam M) g hg (ks M)).2.2.1
    have h := hresponse p ks hp A Z G (fun M _ => hAZ M)
    exact ⟨h.1, h.2.1⟩
  have hCont (R : ℝ) (hR : 0 < R) :
      Continuous (fun p => dynSymbol φ P R p) ∧ Continuous (fun p => radiusDerivative (latticeTime φ P p) R) := by
    constructor <;> apply continuous_iff_continuousAt.mpr <;> intro p
    · have h := tendsto_laplace_pair (show 0 < (R ^ 2)⁻¹ by positivity)
        (Eventually.of_forall fun q => aestronglyMeasurable_latticeTime φ P q)
        (Eventually.of_forall hKernelNorm)
        (latticeTime_tendsto (fun t ht => ⟨fun x => ((hkMass t ht).1 x).1, (hkMass t ht).2.1⟩) p)
      simpa only [ContinuousAt, dynSymbol, hInv] using h.1.inv₀ (hne p R hR)
    · have h := tendsto_laplace_pair (show 0 < (R ^ 2)⁻¹ by positivity)
        (Eventually.of_forall fun q => aestronglyMeasurable_latticeTime φ P q)
        (Eventually.of_forall hKernelNorm)
        (latticeTime_tendsto (fun t ht => ⟨fun x => ((hkMass t ht).1 x).1, (hkMass t ht).2.1⟩) p)
      exact tendsto_radiusDerivative h.1 h.2 (hne p R hR)
  have hContInf : Continuous (symbolAtInfinity φ P) := by
    have hunif : TendstoUniformly (fun R p => (dynSymbol φ P R p).re) (symbolAtInfinity φ P) atTop := by
      rw [Metric.tendstoUniformly_iff]
      intro ε hε
      filter_upwards [eventually_ge_atTop (1 : ℝ), herr.eventually_lt_const hε] with R hR hεR p
      obtain ⟨q, hq, n, hqn⟩ := exists_brillouin_representative p
      obtain ⟨ks, hks⟩ := hgrid q hq
      rw [funext hqn, hInfPer, dynSymbol_add_period]
      exact ((hWave q ks hks).2 R hR).trans_lt hεR
    exact hunif.continuous (((eventually_gt_atTop (0 : ℝ)).mono fun R hR =>
      Complex.continuous_re.comp (hCont R hR).1).frequently)
  refine ⟨?_, ?_, hInfinity, ?_, hContInf, ?_, ?_⟩
  · intro p _ ks hp R hR
    exact ⟨hTorusLimit p ks hp R hR, (hWave p ks hp).1,
      fun A Z G hAZ => (hresponse p ks hp A Z G hAZ).2.2 R hR⟩
  · intro p R hR
    have hpos := hInvPos p R hR
    have him : (dynSymbol φ P R p).im = 0 := by
      have he : dynSymbolInv φ P R p = ((dynSymbolInv φ P R p).re : ℂ) :=
        Complex.ext rfl (by simpa using hpos.1)
      rw [dynSymbol, he, ← Complex.ofReal_inv, Complex.ofReal_im]
    exact ⟨hkInt R hR p, hpos.1, hpos.2, him, (hReOrder p R hR).1, (hReOrder p R hR).2,
      (alpha_hasDerivAt (hLatDer p R hR)).differentiableAt⟩
  · intro R hR
    let f p := (dynSymbol φ P R p).re - symbolAtInfinity φ P p
    have hf : Continuous f := (Complex.continuous_re.comp (hCont R hR).1).sub hContInf
    refine ⟨(hCont R hR).1, hf.const_mul _, ?_⟩
    have he (p : Fin 4 → ℝ) : responseSqNormZ4 φ P R p = R ^ 3 / 2 *
        (2 * R * f p + R ^ 2 * radiusDerivative (latticeTime φ P p) R) := by
      rw [responseSqNormZ4, (alpha_hasDerivAt (hLatDer p R hR)).deriv]
    simp_rw [he]
    exact ((hf.const_mul _).add ((hCont R hR).2.const_mul _)).const_mul _
  · intro H hH
    have hunif (ε : ℝ) (hε : 0 < ε) := eventually_uniform_grid_limits hgrid
      (fun p _ ks hks => (hWave p ks hks).1) isCompact_Icc (fun _ j => torusMomentumBZ_mem j) hε
    have hident := identify_spectrum T hg hL hEven h7 hTori.2 (symbolAtInfinity φ P)
      hContInf hInf₀ hInfPer hunif hGhat hc (hGb.mono fun _ h => h.1)
    filter_upwards [hident, covariance_spectral_ae_eq hH hGhat] with p hp he
    simpa only [he] using hp
  · have hq : Tendsto (fun M => torusMomentumBZ (0 : TorusSite (D.side M))) atTop (𝓝 0) := by
      have hzero (M : ℕ) : torusMomentumBZ (0 : TorusSite (D.side M)) = (0 : Fin 4 → ℝ) := by
        ext k
        simp only [torusMomentumBZ, Pi.zero_apply, ZMod.valMinAbs_zero, Int.cast_zero, mul_zero, zero_div]
      exact tendsto_const_nhds.congr fun M => (hzero M).symm
    exact tendsto_nhds_unique ((hWave 0 (fun _ => 0) hq).1)
      (tendsto_wavePrecision_zero T hb (fun M hM => h9g T M hM 0))

end Phi44.Proofs
