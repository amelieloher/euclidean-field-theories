module

public import Phi44Eps.Statements.S15.ResponseStatements
import Phi44Eps.Proofs.Foundations.FerroLaw.Probability
import Phi44Eps.Proofs.Foundations.FormDomain.Basic
import Phi44Eps.Proofs.S15.Fluctuations.Variance
import Phi44Eps.Proofs.S15.GoodBounds.Main
import Phi44Eps.Proofs.S15.GoodTori.Main
import Phi44Eps.Proofs.S15.LocalLimits.Main
import Phi44Eps.Proofs.S15.LocalLimits.Pairing
import Phi44Eps.Proofs.S15.LocalLimits.Source
import Phi44Eps.Proofs.S15.Poincare.Main
import Phi44Eps.Proofs.S15.Rate.Mixture
import Phi44Eps.Proofs.S15.Rate.Torus
import Phi44Eps.Proofs.S15.Spectrum.Main
import Phi44Eps.Proofs.S15.Variational.Lipschitz
import Phi44Eps.Proofs.S15.Variational.Lower

/-!
# A lower bound for the response at slow rates

Paper `paper/phi44eps.tex`, Step 2 of the proof of Lemma 15.10 (lines 5910–5920). On a torus `Γ_κ[v] ≥ V/(1 + κ e^{χ_r(1+|λ|)})` with `V = 𝔼[var(X_v | h_r)]` (`torus_lower`), by e.vol.lower and the Poincaré inequality. Close to criticality
the exponential is at most a number that does not depend on the torus, and Lemma 15.5 bounds `V` from below. In the critical limit this gives `critical_lower`.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace Phi44Eps.Proofs.RateDependence

section Torus

variable {n : ℕ} [NeZero n] {ε lam r : ℝ} {g : ℝ≥0∞}

/-- The Poincaré inequality for test functions. -/
private theorem poincare_test (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 5)) (hg : 0 < g) (hg' : g < ⊤) (hr : 0 < r) (k : TorusField n) (F : SpinTestFunction (TorusSite n)) :
    Var[F.1; torusCutLaw n ε g lam r k] ≤
      Real.exp ((∑ x, twoPoint (torusCutLaw n ε g lam r 0) x) * (1 + |lam|)) * ∫ φ, ‖FormDomain.gradE F.1 φ‖ ^ 2 ∂torusCutLaw n ε g lam r k := by
  have hP : IsProbabilityMeasure (torusCutLaw n ε g lam r k) := isProbabilityMeasure_ferroLaw hg _ _ _
  obtain ⟨a1, a2, a3⟩ := FormDomain.hasFormGradient_testFunction (μ := torusCutLaw n ε g lam r k) F
  have h := poincareAtSource ε hε g hg hg' lam n r k hr (a1.toLp _) (a2.toLp _) a3
  rwa [variance_congr a1.coeFn_toLp, integral_congr_ae (a2.coeFn_toLp.mono fun φ h => congrArg (fun z => ‖z‖ ^ 2) h)] at h

/-- `Γ_κ[v] ≥ V/(1 + κ e^{χ_r(1+|λ|)})` on a torus, with `V = 𝔼[var(X_v | h_r)]`. -/
private theorem torus_lower (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 5)) (hg : 0 < g) (hg' : g < ⊤) (hr : 0 < r) {κ : ℝ} (hκ : 0 < κ) (v : TorusField n) :
    0 ≤ meanCondCov n ε g lam r ⊤ 0 (fieldPairing v) (fieldPairing v) ∧
    meanCondCov n ε g lam r ⊤ 0 (fieldPairing v) (fieldPairing v) / (1 + κ * Real.exp ((∑ x, twoPoint (torusCutLaw n ε g lam r 0) x) * (1 + |lam|))) ≤ torusSpinResponse ε g lam n κ v := by
  have hP : IsProbabilityMeasure (torusLaw n ε g lam 0 0) := isProbabilityMeasure_ferroLaw hg _ _ _
  have e : torusCutLawTop n ε g lam ⊤ 0 = torusLaw n ε g lam 0 0 := by simp only [torusCutLawTop, torusCutKernelTop, ite_true]
  have hr' : r ∈ chainLengths ⊤ := ⟨hr, le_top⟩
  have hX : MemLp (fieldPairing v) 2 (torusCutLawTop n ε g lam ⊤ 0) := Variational.memLp_pairing hg _ _ _ v
  obtain ⟨-, h2⟩ := integrable_condVar (lam := lam) hε.1.le hε.2 hg hr' 0 (Variational.continuous_pairing v).measurable hX
  set V := meanCondCov n ε g lam r ⊤ 0 (fieldPairing v) (fieldPairing v)
  set C := Real.exp ((∑ x, twoPoint (torusCutLaw n ε g lam r 0) x) * (1 + |lam|))
  have hC : 0 < C := Real.exp_pos _
  have hV : 0 ≤ V := by
    rw [h2]
    exact integral_nonneg fun k => variance_nonneg _ _
  refine ⟨hV, ?_⟩
  rcases hV.eq_or_lt with h0 | h0
  · rw [← h0, zero_div]
    exact torusSpinResponse_nonneg hε hg hg' lam v hκ
  refine le_trans (le_of_eq ?_) (variationalFormulasLower ε hε g hg hg' lam n κ r (C * V) v hκ hr (by positivity) h0 fun F => ?_)
  · change V / (1 + κ * C) = V ^ 2 / (V + κ * (C * V))
    field_simp
  have hFc := F.2.1.continuous
  have hF : MemLp F.1 2 (torusCutLawTop n ε g lam ⊤ 0) := by
    rw [e]
    exact hFc.memLp_of_hasCompactSupport F.2.2
  obtain ⟨-, a2, -⟩ := FormDomain.hasFormGradient_testFunction (μ := torusLaw n ε g lam 0 0) F
  have hE : Integrable (fun φ => ‖FormDomain.gradE F.1 φ‖ ^ 2) (torusCutLawTop n ε g lam ⊤ 0) := by
    rw [e]
    exact (memLp_two_iff_integrable_sq_norm a2.aestronglyMeasurable).1 a2
  have e2 : dirichletEnergy 1 (torusLaw n ε g lam 0 0) F.1 = ∫ φ, ‖FormDomain.gradE F.1 φ‖ ^ 2 ∂torusCutLawTop n ε g lam ⊤ 0 := by
    rw [e]
    refine integral_congr_ae (ae_of_all _ fun φ => ?_)
    simp only [Matrix.one_mulVec, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, FormDomain.gradE]
  obtain ⟨i1, -⟩ := integrable_condVar (lam := lam) hε.1.le hε.2 hg hr' 0 hFc.measurable hF
  obtain ⟨i2, e3⟩ := integral_condMean_top (lam := lam) hε.1.le hε.2 hg hr' 0 hE
  have h3 := sq_meanCondCov_le (lam := lam) hε.1.le hε.2 hg hr' 0 hX hF
  rw [← h2] at h3
  refine h3.trans ?_
  rw [e2, ← e3, mul_comm C V, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hV
  rw [← integral_const_mul]
  exact integral_mono i1 (i2.const_mul C) fun k => poincare_test hε hg hg' hr k F

/-- `‖per v‖_{ℓ¹} ≤ ‖v‖_{ℓ¹}`. -/
private theorem sum_abs_periodize_le {v : Field} (hv : Summable fun x => |v x|) : ∑ z, |periodize n v z| ≤ ∑' x, |v x| := by
  let s : TorusField n := fun z => SignType.sign (periodize n v z)
  have hs (z : TorusSite n) : |s z| ≤ 1 := by
    rcases lt_trichotomy (periodize n v z) 0 with h | h | h <;> simp [s, h]
  have h1 := LocalLimits.fieldPairing_periodize n hv s
  have h2 : ∑ z, |periodize n v z| = fieldPairing v fun x => s (torusProj n x) := by
    rw [← h1, fieldPairing, tsum_fintype]
    exact Finset.sum_congr rfl fun z _ => (self_mul_sign _).symm
  rw [h2, fieldPairing]
  refine (Real.le_norm_self _).trans (tsum_of_norm_bounded hv.hasSum fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hs _)

end Torus

/-- **The lower bound at slow rates** (paper, line 5917) for the critical dynamics: `Γ_κ[v] ≥ (𝔼[X_v²] - C r^{-(3-α)} ‖v‖²)/(1 + κ D)`, where `D` depends on `ε`, `g` and `r`, and `C` does not depend on `r`. -/
theorem critical_lower : ∃ C R₀ εstar : ℝ, 0 < εstar ∧ εstar ≤ 1 / 5 ∧ ∀ ε : ℝ, 0 < ε → ε < εstar → ∀ g : ℝ≥0∞, 0 < g → g < ⊤ → ∀ r : ℝ, R₀ ≤ r → ∃ D : ℝ, 0 ≤ D ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : Site → ℝ≥0 → Ω → ℝ) (φ : ℝ≥0 → Ω → Field), IsCriticalDynamics ε g W φ P →
      ∀ v : Field, Summable (fun x => |v x|) → ∀ κ : ℝ, 0 < κ →
        (∫ ψ, fieldPairing v ψ ^ 2 ∂criticalLaw ε g - C * r ^ (-(3 - alphaExp ε)) * (∑' x, |v x|) ^ 2) / (1 + κ * D) ≤ responseForm φ P κ v := by
  obtain ⟨Cw, ⟨h1, h2⟩, h3⟩ := ((goodToriExist.and varianceGivenObservation).and goodTorusBounds).exists
  obtain ⟨K, h1⟩ := h1
  obtain ⟨C, hC, h2⟩ := h2 K
  obtain ⟨c', C', _, _, h3⟩ := h3 K
  obtain ⟨S, -, ⟨⟨ε₁, hε₁, h1⟩, ε₂, hε₂, h2⟩, ⟨ε₃, hε₃, h3⟩, -, -, hS⟩ :=
    ((h1.and h2).and (h3.and (forStaticConstants_bounds Cw one_pos (G := fun _ => 1) (fun _ _ => one_pos) fun _ _ => 1))).exists
  refine ⟨C, S.Rstar, min (min ε₁ ε₂) (min ε₃ (1 / 5)), by positivity, (min_le_right _ _).trans (min_le_right _ _), fun ε h0 hε g hg hg' r hr => ?_⟩
  have l1 := hε.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have l2 := hε.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have l3 := hε.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hε5 : ε ∈ Set.Ioc (0 : ℝ) (1 / 5) := ⟨h0, (hε.trans_le ((min_le_right _ _).trans (min_le_right _ _))).le⟩
  have hr0 : 0 < r := by linarith
  let X := |cutChi ε g (criticalMass ε g) r + runningCoupling ε g (criticalMass ε g) r ^ 2 * r ^ alphaExp ε|
  refine ⟨Real.exp (X * (1 + (|criticalMass ε g| + 1))), (Real.exp_pos _).le, fun Ω _ P _ W φ hφ v hv κ hκ => ?_⟩
  have hlim1 := (responseLimits ε hε5 g hg hg' Ω P W φ hφ κ hκ).2.2.2 v hv
  have hlim2 := ((criticalLimitOfMoments ε hε5 g hg).2.2.2 v v hv hv).2.2
  simp only [← pow_two] at hlim2
  refine le_of_tendsto_of_tendsto ((hlim2.sub_const _).div_const _) hlim1 ?_
  have hmass : ∀ᶠ q : ℝ × ℕ+ in criticalLimit ε g, |q.1| ≤ |criticalMass ε g| + 1 :=
    ((LocalLimits.tendsto_criticalLimit_fst.mono_right nhdsWithin_le_nhds).abs.eventually_lt_const (lt_add_one _)).mono fun _ h => h.le
  filter_upwards [h1 ε h0 l1 g hg r hr, hmass] with q hgood hq
  have hrr : r ∈ Set.Icc S.Rstar r := ⟨hr, le_rfl⟩
  obtain ⟨-, -, -, -, hchi, -⟩ := (h3 ε h0 l3 g hg q.1 q.2 r hgood).1 r hrr
  obtain ⟨-, -, hfar⟩ := (h2 ε h0 l2 g hg q.1 q.2 r hgood r hrr).1 (periodize q.2 v)
  obtain ⟨hV, hlow⟩ := torus_lower (n := q.2) (lam := q.1) hε5 hg hg' hr0 hκ (periodize q.2 v)
  refine le_trans ?_ hlow
  have hchi' : (∑ x, twoPoint (torusCutLaw q.2 ε g q.1 r 0) x) * (1 + |q.1|) ≤ X * (1 + (|criticalMass ε g| + 1)) := by
    have h5 := (abs_le.1 hchi).2
    have h6 : ∑ x, twoPoint (torusCutLaw q.2 ε g q.1 r 0) x ≤ X := le_trans (by linarith) (le_abs_self _)
    exact mul_le_mul h6 (by linarith) (by positivity) (abs_nonneg _)
  have hsum : (∑ x, |periodize q.2 v x|) ^ 2 ≤ (∑' x, |v x|) ^ 2 := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) (sum_abs_periodize_le hv) 2
  have h7 : 0 ≤ C * r ^ (-(3 - alphaExp ε)) := by positivity
  have h8 := mul_le_mul_of_nonneg_left hsum h7
  beta_reduce at hfar
  have h9 := (sub_le_sub_left h8 _).trans (sub_le_comm.1 hfar)
  refine (div_le_div_of_nonneg_right h9 (by positivity)).trans ?_
  exact div_le_div_of_nonneg_left hV (by positivity) (by gcongr)

end Phi44Eps.Proofs.RateDependence
