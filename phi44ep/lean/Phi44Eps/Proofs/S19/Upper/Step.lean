module

public import Phi44Eps.Statements.S19.TransportStatements
import Phi44Eps.Proofs.Foundations.DiffusionGradient.TimeDerivative
import Phi44Eps.Proofs.Foundations.FerroLaw.Probability
import Phi44Eps.Proofs.Foundations.ObservationEnergy.Window
import Phi44Eps.Proofs.S16.Variance.Mixture
import Phi44Eps.Proofs.S19.Block.Tower
import Phi44Eps.Proofs.S19.Transport.Block
import Phi44Eps.Proofs.S19.Transport.PairLaw
import Phi44Eps.Proofs.S5.FieldCovariance.Basic
import Phi44Eps.Proofs.S5.FieldCovariance.Covariance
import Phi44Eps.Proofs.S9.Chain.Bayes
import Phi44Eps.Proofs.S9.Chain.Coarse
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# The transport of a covariance over one block of the chain

Paper `paper/phi44eps.tex`, proof of Proposition 19.1, lines 8580–8584: e.upper.transport "applied in each of the `N` blocks". Let `W` be a bounded function of the observations at the lengths `≥ R`. For a test function `F`,
`E[cov_{r,h_r}(X_{v'}, F)] = ρ E[cov_{R,h_R}(X_W, F)]` with `v' = ρ 𝒥W(h_r)` (`cov_step`). The covariance has no sign, so `BlockTower.integral_next` is applied after a bound that depends only on `W` is added.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.ExponentUpper

section Law

variable {N : ℕ} [NeZero N] {ε lam : ℝ} {g : ℝ≥0∞}

/-- `cov(X_w, F) = ∑ₓ w(x) cov(φ(x), F)`. -/
theorem cov_pairing_eq (hg : 0 < g) (r : ℝ) (F : SpinTestFunction (TorusSite N)) (k w : TorusField N) :
    cov[fieldPairing w, F.1; torusCutLaw N ε g lam r k] = ∑ x, w x * cov[fun φ : TorusField N => φ x, F.1; torusCutLaw N ε g lam r k] := by
  have hP : IsProbabilityMeasure (torusCutLaw N ε g lam r k) := isProbabilityMeasure_ferroLaw hg _ _ _
  have hL (x : TorusSite N) : MemLp (fun φ : TorusField N => φ x) 2 (torusCutLaw N ε g lam r k) := FieldCovariance.memLp_apply hg _ _ _ x
  have hF : MemLp F.1 2 (torusCutLaw N ε g lam r k) := F.2.1.continuous.memLp_of_hasCompactSupport F.2.2
  rw [Transport.fieldPairing_eq, covariance_fun_sum_left (fun x => (hL x).const_mul (w x)) hF]
  exact Finset.sum_congr rfl fun x _ => covariance_const_mul_left _

/-- `k ↦ cov_{r,k}(φ(x), F)` is measurable. -/
theorem measurable_cov (hg : 0 < g) (r : ℝ) (F : SpinTestFunction (TorusSite N)) (x : TorusSite N) :
    Measurable fun k : TorusField N => cov[fun φ : TorusField N => φ x, F.1; torusCutLaw N ε g lam r k] := by
  have hK := Chain.isMarkovKernel_fieldKernel (N := N) ε hg lam r
  have hi {f : TorusField N → ℝ} (hf : Continuous f) : Measurable fun k : TorusField N => ∫ φ, f φ ∂torusCutLaw N ε g lam r k :=
    ((hf.measurable.stronglyMeasurable.comp_measurable measurable_snd).integral_kernel_prod_right' (κ := Chain.fieldKernel N ε g lam r)).measurable
  have hFc := F.2.1.continuous
  have e : (fun k : TorusField N => cov[fun φ : TorusField N => φ x, F.1; torusCutLaw N ε g lam r k]) =
      fun k => ∫ φ, φ x * F.1 φ ∂torusCutLaw N ε g lam r k - (∫ φ, φ x ∂torusCutLaw N ε g lam r k) * ∫ φ, F.1 φ ∂torusCutLaw N ε g lam r k := funext fun k => by
    have hP : IsProbabilityMeasure (torusCutLaw N ε g lam r k) := isProbabilityMeasure_ferroLaw hg _ _ _
    exact covariance_eq_sub (FieldCovariance.memLp_apply hg _ _ _ x) (hFc.memLp_of_hasCompactSupport F.2.2)
  rw [e]
  exact (hi ((continuous_apply x).mul hFc)).sub ((hi (continuous_apply x)).mul (hi hFc))

/-- `cov_{r,k}(φ(x), F)` is bounded, uniformly in the source `k` (Lemma 5.5(ii)). -/
theorem exists_cov_bound (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) {r : ℝ} (hr : 0 < r) (F : SpinTestFunction (TorusSite N)) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (k : TorusField N) (x : TorusSite N), |cov[fun φ : TorusField N => φ x, F.1; torusCutLaw N ε g lam r k]| ≤ A := by
  obtain ⟨M, hM⟩ := F.2.1.continuous.bounded_above_of_compact_support F.2.2
  have hJ := ObsEnergy.isFerromagnetic_torusMatrix_cut (N := N) hε lam hr
  have hc (k : TorusField N) := (arbitraryFieldCovariance (TorusSite N) g (-lam) _ k hgb hJ).2.2
  set Y := ∑ x : TorusSite N, pairMoment (torusCutLaw N ε g lam r 0) x x with hY
  have hY0 (x : TorusSite N) : 0 ≤ pairMoment (torusCutLaw N ε g lam r 0) x x := (hc 0 x x).1.trans (hc 0 x x).2
  have hYx (x : TorusSite N) : pairMoment (torusCutLaw N ε g lam r 0) x x ≤ Y := Finset.single_le_sum (fun x _ => hY0 x) (Finset.mem_univ x)
  have hY1 : 0 ≤ Y := Finset.sum_nonneg fun x _ => hY0 x
  refine ⟨Y + M ^ 2, by positivity, fun k x => ?_⟩
  have hP : IsProbabilityMeasure (torusCutLaw N ε g lam r k) := isProbabilityMeasure_ferroLaw hgb.1 _ _ _
  have hL : MemLp (fun φ : TorusField N => φ x) 2 (torusCutLaw N ε g lam r k) := FieldCovariance.memLp_apply hgb.1 _ _ _ x
  have hF : MemLp F.1 2 (torusCutLaw N ε g lam r k) := F.2.1.continuous.memLp_of_hasCompactSupport F.2.2
  have h1 : Var[fun φ : TorusField N => φ x; torusCutLaw N ε g lam r k] ≤ Y := by
    rw [← covariance_self hL.aemeasurable]
    exact (hc k x x).2.trans (hYx x)
  have h2 : Var[F.1; torusCutLaw N ε g lam r k] ≤ M ^ 2 := by
    refine (variance_le_expectation_sq hF.aestronglyMeasurable).trans ?_
    refine (integral_mono_of_nonneg (ae_of_all _ fun φ => sq_nonneg _) (integrable_const (M ^ 2)) (ae_of_all _ fun φ => ?_)).trans_eq (by simp)
    have := hM φ
    rw [Real.norm_eq_abs] at this
    exact (sq_abs (F.1 φ)).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) this 2)
  have h3 := ObsVariance.sq_covariance_le hL hF
  have h4 := variance_nonneg (fun φ : TorusField N => φ x) (torusCutLaw N ε g lam r k)
  have h5 := variance_nonneg F.1 (torusCutLaw N ε g lam r k)
  refine abs_le_of_sq_le_sq (h3.trans ?_) (by positivity)
  nlinarith [mul_le_mul h1 h2 h5 hY1, mul_nonneg hY1 (sq_nonneg M)]

/-- For a bounded random vector `W` the covariance `cov_{r,h_r}(X_W, F)` is an integrable function. -/
theorem integrable_cov (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) {r : ℝ} (hr : 0 < r) (F : SpinTestFunction (TorusSite N)) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {Y W : Ω → TorusField N} (hY : Measurable Y) (hW : Measurable W) {c : ℝ} (hc : ∀ ω x, |W ω x| ≤ c) :
    Integrable (fun ω => cov[fieldPairing (W ω), F.1; torusCutLaw N ε g lam r (Y ω)]) P := by
  obtain ⟨A, hA, h1⟩ := exists_cov_bound hε hgb hr F
  simp only [cov_pairing_eq hgb.1]
  refine integrable_finsetSum _ fun x _ => Integrable.of_bound (((measurable_pi_apply x).comp hW).mul ((measurable_cov hgb.1 r F x).comp hY)).aestronglyMeasurable (c * A) (ae_of_all _ fun ω => ?_)
  rw [norm_mul]
  exact mul_le_mul (hc ω x) (h1 _ x) (norm_nonneg _) ((abs_nonneg _).trans (hc ω x))

end Law

variable {B : UpperBlock}

/-- `v'` is bounded by a number, if `v` is. -/
theorem abs_v'_le_of_bound (hB : B.IsContractive) {h : B.Fld} {J : B.Fld → B.Mat} (hJ : B.IsTransport h J) {v : B.Fld} {c : ℝ} (hc : ∀ x, |v x| ≤ c) (k : B.Fld) (x : TorusSite B.N) :
    |B.v' J v k x| ≤ B.ρ * ∑ y, ∑ z, B.S⁻¹ y z * c := by
  have hS (y z : TorusSite B.N) : 0 ≤ B.S⁻¹ y z := (hJ.nonneg 0 y z).trans (hJ.le 0 y z)
  have hc0 : 0 ≤ c := (abs_nonneg _).trans (hc x)
  change |B.ρ * (J k *ᵥ v) x| ≤ _
  rw [abs_mul, abs_of_nonneg (Transport.rho_nonneg hB)]
  refine mul_le_mul_of_nonneg_left ((hJ.abs_le v k x).trans ?_) (Transport.rho_nonneg hB)
  refine (Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hc z) (hS x z)).trans ?_
  exact Finset.single_le_sum (f := fun y => ∑ z, B.S⁻¹ y z * c) (fun y _ => Finset.sum_nonneg fun z _ => mul_nonneg (hS y z) hc0) (Finset.mem_univ x)

/-- **The transport over one block of the chain** (line 8580). -/
theorem cov_step (hB : B.IsContractive) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {φ : Ω → B.Fld} {H : ℝ → Ω → B.Fld} (hch : IsTorusChain B.N B.ε B.g B.lam ⊤ 0 φ H P)
    {J : B.Fld → B.Fld → B.Mat} (hJc : Continuous fun p : B.Fld × B.Fld => J p.1 p.2) (hJ : ∀ h, B.IsTransport h (J h)) {W : Ω → B.Fld} (hW : Measurable[obsSigma H (coarseLengths B.R ⊤)] W)
    {c : ℝ} (hc : ∀ ω x, |W ω x| ≤ c) (F : SpinTestFunction (TorusSite B.N)) :
    ∫ ω, cov[fieldPairing (B.v' (J (H B.R ω)) (W ω) (H B.r ω)), F.1; B.law (H B.r ω)] ∂P = B.ρ * ∫ ω, cov[fieldPairing (W ω), F.1; B.lawR (H B.R ω)] ∂P := by
  have hP := hch.isProbabilityMeasure
  have hg := hB.ferroParam.1
  have hb : IsChainBase (⊤ : ℝ≥0∞) (0 : B.Fld) := ⟨ENNReal.zero_lt_top, fun _ => rfl⟩
  have hR := hB.pos.trans hB.lt
  have hPo (h : B.Fld) := Transport.isProbabilityMeasure_obs hB h
  have hF1 : IsPolyC1 F.1 := DiffusionGradient.isPolyC1_of_compact (F.2.1.of_le (by exact_mod_cast le_top)) F.2.2
  obtain ⟨A, hA, hbd⟩ := exists_cov_bound (Transport.mem_eps hB) hB.ferroParam hB.pos F
  have hWm : Measurable W := by
    have h1 : Measurable (obsPath H (coarseLengths B.R ⊤)) := Measurable.of_eval fun u => hch.measurable_obs u (Chain.coarse_subset hR u.2)
    exact hW.mono h1.comap_le le_rfl
  have hv' : Continuous fun p : B.Fld × B.Fld × B.Fld => B.v' (J p.2.1) p.1 p.2.2 := ((hJc.comp continuous_snd).matrix_mulVec continuous_fst).const_smul B.ρ
  let Φ : B.Fld → B.Fld → B.Fld → ℝ := fun v h k => cov[fieldPairing (B.v' (J h) v k), F.1; B.law k]
  let β : B.Fld → ℝ := fun v => ∑ x, B.ρ * (B.S⁻¹ *ᵥ fun z => |v z|) x * A
  have hΦe (v h k : B.Fld) : Φ v h k = ∑ x, B.v' (J h) v k x * cov[fun φ : B.Fld => φ x, F.1; B.law k] := cov_pairing_eq hg B.r F k _
  have hΦm : Measurable fun p : B.Fld × B.Fld × B.Fld => Φ p.1 p.2.1 p.2.2 := by
    simp only [hΦe]
    exact Finset.measurable_fun_sum _ fun x _ => (((continuous_apply x).comp hv').measurable).mul ((measurable_cov hg B.r F x).comp (measurable_snd.comp measurable_snd))
  have hβc : Continuous β := by
    refine continuous_finsetSum _ fun x _ => (continuous_const.mul ((continuous_apply x).comp (continuous_const.matrix_mulVec ?_))).mul continuous_const
    exact continuous_pi fun z => (continuous_apply z).abs
  have hle (v h k : B.Fld) : |Φ v h k| ≤ β v := by
    rw [hΦe]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    rw [abs_mul]
    refine mul_le_mul ?_ (hbd k x) (abs_nonneg _) ?_
    · change |B.ρ * (J h k *ᵥ v) x| ≤ _
      rw [abs_mul, abs_of_nonneg (Transport.rho_nonneg hB)]
      exact mul_le_mul_of_nonneg_left ((hJ h).abs_le v k x) (Transport.rho_nonneg hB)
    · exact mul_nonneg (Transport.rho_nonneg hB) ((abs_nonneg _).trans ((hJ h).abs_le v k x))
  have hΦi (v h : B.Fld) : Integrable (Φ v h) (B.obs h) :=
    Integrable.of_bound (hΦm.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))).aestronglyMeasurable (β v) (ae_of_all _ fun k => hle v h k)
  -- the mean over the block
  have hmean (v h : B.Fld) : ∫ k, Φ v h k ∂B.obs h = B.ρ * cov[fieldPairing v, F.1; B.lawR h] := by
    rw [(hJ h).transport v F.1 hF1, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun k => ?_)
    change Φ v h k = B.ρ * cov[fieldPairing (J h k *ᵥ v), F.1; torusCutLaw B.N B.ε B.g B.lam B.r k]
    rw [hΦe, cov_pairing_eq hg, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => mul_assoc _ _ _
  have hβi : Integrable (fun ω => β (W ω)) P := by
    refine Integrable.of_bound (hβc.measurable.comp hWm).aestronglyMeasurable (∑ x, B.ρ * (∑ z, B.S⁻¹ x z * c) * A) (ae_of_all _ fun ω => ?_)
    have hS (y z : TorusSite B.N) : 0 ≤ B.S⁻¹ y z := ((hJ 0).nonneg 0 y z).trans ((hJ 0).le 0 y z)
    rw [Real.norm_of_nonneg ((abs_nonneg _).trans (hle (W ω) 0 0))]
    refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (Transport.rho_nonneg hB)) hA
    exact Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hc ω z) (hS x z)
  have hsum (v h : B.Fld) : ∫ k, (Φ v h k + β v) ∂B.obs h = ∫ k, Φ v h k ∂B.obs h + β v := by
    rw [integral_add (hΦi v h) (integrable_const _), integral_const, probReal_univ, one_smul]
  obtain ⟨i1, i2, e⟩ := BlockTower.integral_next hB.nonneg hB.le hB.ferroParam hb hch hB.pos hB.lt.le ENNReal.ofReal_lt_top hW (Φ := fun v h k => Φ v h k + β v)
    (hΦm.add (hβc.measurable.comp measurable_fst)) (fun v h k => by linarith [neg_abs_le (Φ v h k), hle v h k]) (fun v h => (hΦi v h).add (integrable_const _)) (hβi.const_mul 2) fun ω => by
      refine (hsum (W ω) (H B.R ω)).trans_le ?_
      have h1 : ∫ k, Φ (W ω) (H B.R ω) k ∂B.obs (H B.R ω) ≤ β (W ω) := by
        refine (integral_mono (hΦi _ _) (integrable_const (β (W ω))) fun k => (le_abs_self _).trans (hle _ _ k)).trans_eq ?_
        rw [integral_const, probReal_univ, one_smul]
      linarith
  have j1 : Integrable (fun ω => Φ (W ω) (H B.R ω) (H B.r ω)) P := (i1.sub hβi).congr (ae_of_all _ fun ω => add_sub_cancel_right _ _)
  have e2 (ω : Ω) : ∫ k, (Φ (W ω) (H B.R ω) k + β (W ω)) ∂torusObsLaw B.N B.ε B.g B.lam B.r (.ofReal B.R) (H B.R ω) = B.ρ * cov[fieldPairing (W ω), F.1; B.lawR (H B.R ω)] + β (W ω) :=
    (hsum (W ω) (H B.R ω)).trans (by rw [hmean])
  simp only [e2] at i2 e
  have j2 : Integrable (fun ω => B.ρ * cov[fieldPairing (W ω), F.1; B.lawR (H B.R ω)]) P := (i2.sub hβi).congr (ae_of_all _ fun ω => add_sub_cancel_right _ _)
  rw [integral_add j1 hβi, integral_add j2 hβi, integral_const_mul] at e
  exact add_right_cancel e

end Phi44Eps.Proofs.ExponentUpper
