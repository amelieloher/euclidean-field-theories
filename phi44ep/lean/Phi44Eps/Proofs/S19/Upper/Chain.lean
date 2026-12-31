module

public import Phi44Eps.Statements.S15.GoodStatements
public import Phi44Eps.Statements.S19.BlockStatements
public import Phi44Eps.Statements.S19.TransportStatements
import Phi44Eps.Proofs.Foundations.FerroLaw.Probability
import Phi44Eps.Proofs.Foundations.FormDomain.Basic
import Phi44Eps.Proofs.Foundations.ObservationEnergy.Window
import Phi44Eps.Proofs.S15.Fluctuations.Size
import Phi44Eps.Proofs.S15.Poincare.Main
import Phi44Eps.Proofs.S15.Rate.Mixture
import Phi44Eps.Proofs.S15.Variational.Lipschitz
import Phi44Eps.Proofs.S16.Laws.Joint
import Phi44Eps.Proofs.S16.Variance.Mixture
import Phi44Eps.Proofs.S19.Block.Recursion
import Phi44Eps.Proofs.S19.Transport.Block
import Phi44Eps.Proofs.S19.Transport.Main
import Phi44Eps.Proofs.S19.Upper.Step
import Phi44Eps.Proofs.S5.FieldCovariance.Basic
import Phi44Eps.Proofs.S5.FieldCovariance.Covariance
import Phi44Eps.Proofs.S5.FiniteSet.Torus
import Phi44Eps.Proofs.S9.Chain.Coarse
import Phi44Eps.Proofs.S9.ChainExists.Existence

/-!
# The covariance with the zero wave, transported from `R₀` to `R_g`

Paper `paper/phi44eps.tex`, proof of Proposition 19.1, lines 8580–8592. With the chain of blocks of Lemma 19.8, `d_{R_g} E[cov_{R_g,h}(X_{v_M}, F)] = d_{R₀} E[cov(X_{v₀}, F | h_{R₀})]` (`chain_cov`); the variance of `X_{v_M}` is at
most `χ_{R_g} |v_M|²`, and that of `F` is bounded by the Poincaré inequality of Lemma 15.9. So `sq_meanCondCov_le_chain` bounds the square of the right side by `d_{R_g}² χ_{R_g} E[|v_M|²] e^{χ_{R_g}(1+|λ|)} E[|∂F|²]`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.ExponentUpper

section Law

variable {N : ℕ} [NeZero N] {ε lam : ℝ} {g : ℝ≥0∞}

/-- `var_{r,k}(X_w) ≤ χ_r |w|²` for every source `k` (Lemma 5.5(ii)). -/
private theorem var_pairing_le (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) {r : ℝ} (hr : 0 < r) (k w : TorusField N) :
    Var[fieldPairing w; torusCutLaw N ε g lam r k] ≤ (∑ x, twoPoint (torusCutLaw N ε g lam r 0) x) * sqNorm w := by
  have hP : IsProbabilityMeasure (torusCutLaw N ε g lam r k) := isProbabilityMeasure_ferroLaw hgb.1 _ _ _
  have hL (x : TorusSite N) : MemLp (fun φ : TorusField N => φ x) 2 (torusCutLaw N ε g lam r k) := FieldCovariance.memLp_apply hgb.1 _ _ _ x
  have hc := (arbitraryFieldCovariance (TorusSite N) g (-lam) _ k hgb (ObsEnergy.isFerromagnetic_torusMatrix_cut (N := N) hε lam hr)).2.2
  set T : TorusSite N → ℝ := twoPoint (torusCutLaw N ε g lam r 0) with hT
  have hpm (x y : TorusSite N) : pairMoment (torusCutLaw N ε g lam r 0) x y = T (y - x) := by
    have h1 := FiniteSet.torus_pairMoment_eq (N := N) (ε := ε) (g := g) (lam := lam) (R := .ofReal r) x y
    rwa [ObsLaws.cutLawTop_ofReal hr] at h1
  have e : fieldPairing w = Finset.univ.sum fun x => fun φ : TorusField N => w x * φ x := by
    funext φ
    rw [fieldPairing, tsum_fintype, Finset.sum_apply]
  have hv : Var[fieldPairing w; torusCutLaw N ε g lam r k] = ∑ x, ∑ y, w x * fieldCov (torusCutLaw N ε g lam r k) x y * w y := by
    rw [e, variance_sum fun x => (hL x).const_mul (w x)]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [covariance_const_mul_left, covariance_const_mul_right, fieldCov]
    ring
  have h1 (x y : TorusSite N) : w x * fieldCov (torusCutLaw N ε g lam r k) x y * w y ≤ 1 / 2 * (w x ^ 2 * T (y - x)) + 1 / 2 * (w y ^ 2 * T (y - x)) := by
    obtain ⟨a1, a2⟩ := hc x y
    rw [show pairMoment (ferroLaw g (-lam) (torusMatrix N ε lam (torusCutKernel N ε r)) 0) x y = T (y - x) from hpm x y] at a2
    have b1 : w x * w y ≤ (w x ^ 2 + w y ^ 2) / 2 := by nlinarith [sq_nonneg (w x - w y)]
    calc _ = fieldCov (torusCutLaw N ε g lam r k) x y * (w x * w y) := by ring
      _ ≤ fieldCov (torusCutLaw N ε g lam r k) x y * ((w x ^ 2 + w y ^ 2) / 2) := mul_le_mul_of_nonneg_left b1 a1
      _ ≤ T (y - x) * ((w x ^ 2 + w y ^ 2) / 2) := mul_le_mul_of_nonneg_right a2 (by positivity)
      _ = _ := by ring
  rw [hv]
  refine (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => h1 x y).trans (le_of_eq ?_)
  have e1 : ∑ x, ∑ y, 1 / 2 * (w x ^ 2 * T (y - x)) = 1 / 2 * ((∑ x, T x) * sqNorm w) := by
    simp only [← Finset.mul_sum, sqNorm]
    congr 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by rw [show ∑ y, T (y - x) = ∑ y, T y from (Equiv.subRight x).sum_comp T, mul_comm]
  have e2 : ∑ x, ∑ y, 1 / 2 * (w y ^ 2 * T (y - x)) = 1 / 2 * ((∑ x, T x) * sqNorm w) := by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, sqNorm]
    congr 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by rw [show ∑ x, T (y - x) = ∑ x, T x from (Equiv.subLeft y).sum_comp T, mul_comm]
  simp only [Finset.sum_add_distrib]
  rw [e1, e2]
  ring

/-- `E[var(F | h_r)] ≤ e^{χ_r (1+|λ|)} E[|∂F|²]` (Lemma 15.9, line 8586). -/
private theorem condVar_le (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 5)) (hg : 0 < g) (hg' : g < ⊤) {r : ℝ} (hr : 0 < r) (F : SpinTestFunction (TorusSite N)) :
    Integrable (fun k => Var[F.1; torusCutLaw N ε g lam r k]) (torusObsLaw N ε g lam r ⊤ 0) ∧
    ∫ k, Var[F.1; torusCutLaw N ε g lam r k] ∂torusObsLaw N ε g lam r ⊤ 0 ≤
      Real.exp ((∑ x, twoPoint (torusCutLaw N ε g lam r 0) x) * (1 + |lam|)) * dirichletEnergy 1 (torusLaw N ε g lam 0 0) F.1 := by
  have hP0 : IsProbabilityMeasure (torusLaw N ε g lam 0 0) := isProbabilityMeasure_ferroLaw hg _ _ _
  have e : torusCutLawTop N ε g lam ⊤ 0 = torusLaw N ε g lam 0 0 := by simp only [torusCutLawTop, torusCutKernelTop, ite_true]
  have hr' : r ∈ chainLengths ⊤ := ⟨hr, le_top⟩
  have hFc := F.2.1.continuous
  have hF : MemLp F.1 2 (torusCutLawTop N ε g lam ⊤ 0) := by
    rw [e]
    exact hFc.memLp_of_hasCompactSupport F.2.2
  obtain ⟨-, a2, -⟩ := FormDomain.hasFormGradient_testFunction (μ := torusLaw N ε g lam 0 0) F
  have hE : Integrable (fun φ => ‖FormDomain.gradE F.1 φ‖ ^ 2) (torusCutLawTop N ε g lam ⊤ 0) := by
    rw [e]
    exact (memLp_two_iff_integrable_sq_norm a2.aestronglyMeasurable).1 a2
  have e2 : dirichletEnergy 1 (torusLaw N ε g lam 0 0) F.1 = ∫ φ, ‖FormDomain.gradE F.1 φ‖ ^ 2 ∂torusCutLawTop N ε g lam ⊤ 0 := by
    rw [e]
    refine integral_congr_ae (ae_of_all _ fun φ => ?_)
    simp only [Matrix.one_mulVec, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, FormDomain.gradE]
  obtain ⟨i1, -⟩ := RateDependence.integrable_condVar (lam := lam) hε.1.le hε.2 hg hr' 0 hFc.measurable hF
  obtain ⟨i2, e3⟩ := RateDependence.integral_condMean_top (lam := lam) hε.1.le hε.2 hg hr' 0 hE
  refine ⟨i1, ?_⟩
  rw [e2, ← e3, ← integral_const_mul]
  refine integral_mono i1 (i2.const_mul _) fun k => ?_
  have hP : IsProbabilityMeasure (torusCutLaw N ε g lam r k) := isProbabilityMeasure_ferroLaw hg _ _ _
  obtain ⟨b1, b2, b3⟩ := FormDomain.hasFormGradient_testFunction (μ := torusCutLaw N ε g lam r k) F
  have h := poincareAtSource ε hε g hg hg' lam N r k hr (b1.toLp _) (b2.toLp _) b3
  rwa [variance_congr b1.coeFn_toLp, integral_congr_ae (b2.coeFn_toLp.mono fun φ h => congrArg (fun z => ‖z‖ ^ 2) h)] at h

end Law

variable {X : UpperChain}

/-- The vectors `v_j` are bounded: at every site `|v_{j+1}| ≤ ρ 𝒮⁻¹ |v_j|`. -/
private theorem exists_vec_bound {J : ∀ j, (X.block j).Fld → (X.block j).Fld → (X.block j).Mat} (hB : ∀ j < X.M, (X.block j).IsContractive)
    (hJ : ∀ j < X.M, ∀ h, (X.block j).IsTransport h (J j h)) : ∀ j ≤ X.M, ∃ c : ℝ, ∀ (p : ℕ → TorusField X.N) (x : TorusSite X.N), |X.vec J p j x| ≤ c
  | 0, _ => ⟨|((X.N : ℝ) ^ 3) ^ (-(1 / 2) : ℝ)|, fun _ _ => le_rfl⟩
  | j + 1, hj => by
    obtain ⟨c, hc⟩ := exists_vec_bound hB hJ j (Nat.le_of_succ_le hj)
    exact ⟨_, fun p x => abs_v'_le_of_bound (hB j hj) (hJ j hj (p j)) (hc p) (p (j + 1)) x⟩

section Chain

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {φ : Ω → TorusField X.N} {H : ℝ → Ω → TorusField X.N}

private theorem measurable_vec_top (hch : IsTorusChain X.N X.ε X.g X.lam ⊤ 0 φ H P) (h0 : 0 < X.R₀) (hK : 0 ≤ X.K) {J : ∀ j, (X.block j).Fld → (X.block j).Fld → (X.block j).Mat}
    (hJc : ∀ j < X.M, Continuous fun p : (X.block j).Fld × (X.block j).Fld => J j p.1 p.2) {j : ℕ} (hj : j ≤ X.M) : Measurable fun ω => X.vec J (fun i => H (X.len i) ω) j := by
  have h1 : Measurable (obsPath H (coarseLengths (X.len j) ⊤)) := Measurable.of_eval fun u => hch.measurable_obs u (Chain.coarse_subset (BlockChain.len_pos h0 j) u.2)
  exact (BlockChain.measurable_vec h0 hK hJc j hj).mono h1.comap_le le_rfl

/-- **The transport through all blocks** (lines 8580–8584): `d_{R_j} E[cov_{R_j,h_{R_j}}(X_{v_j}, F)]` does not depend on `j`. The product of the factors `ρ` is `d_{R₀}/d_{R_g} = (R₀/R_g)^{-α}`. -/
private theorem chain_cov (hch : IsTorusChain X.N X.ε X.g X.lam ⊤ 0 φ H P) (h0 : 0 < X.R₀) (hK : 0 ≤ X.K) {J : ∀ j, (X.block j).Fld → (X.block j).Fld → (X.block j).Mat}
    (hB : ∀ j < X.M, (X.block j).IsContractive) (hJ : ∀ j < X.M, Continuous (fun p : (X.block j).Fld × (X.block j).Fld => J j p.1 p.2) ∧ ∀ h, (X.block j).IsTransport h (J j h))
    (F : SpinTestFunction (TorusSite X.N)) : ∀ j ≤ X.M,
      cutMass X.ε (X.len j) * ∫ ω, cov[fieldPairing (X.vec J (fun i => H (X.len i) ω) j), F.1; torusCutLaw X.N X.ε X.g X.lam (X.len j) (H (X.len j) ω)] ∂P =
        cutMass X.ε (X.len 0) * ∫ ω, cov[fieldPairing (zeroWave X.N), F.1; torusCutLaw X.N X.ε X.g X.lam (X.len 0) (H (X.len 0) ω)] ∂P
  | 0, _ => rfl
  | j + 1, hj => by
    obtain ⟨c, hc⟩ := exists_vec_bound hB (fun j hj => (hJ j hj).2) j (Nat.le_of_succ_le hj)
    have h1 := cov_step (B := X.block j) (hB j hj) hch (hJ j hj).1 (hJ j hj).2 (BlockChain.measurable_vec h0 hK (fun j hj => (hJ j hj).1) j (Nat.le_of_succ_le hj)) (fun ω x => hc _ x) F
    have h2 : (X.block j).ρ * cutMass X.ε (X.len (j + 1)) = cutMass X.ε (X.len j) := Transport.rho_mul (hB j hj)
    rw [← chain_cov hch h0 hK hB hJ F j (Nat.le_of_succ_le hj), ← h2, mul_comm (X.block j).ρ, mul_assoc]
    exact congrArg (cutMass X.ε (X.len (j + 1)) * ·) h1

end Chain

/-- **The bound for the covariance with the zero wave** (lines 8580–8592). `Q` is a bound for `E[|v_M|²]`, for every family of transports. -/
theorem sq_meanCondCov_le_chain (X : UpperChain) (hε : X.ε ∈ Set.Ioc (0 : ℝ) (1 / 5)) (hg : 0 < X.g) (hg' : X.g < ⊤) (h0 : 0 < X.R₀) (hRg : 0 < X.Rg) (hK : 0 ≤ X.K) (hM : 1 ≤ X.M)
    (hB : ∀ j < X.M, (X.block j).IsContractive) {Q : ℝ}
    (hQ : ∀ J : ∀ j, (X.block j).Fld → (X.block j).Fld → (X.block j).Mat,
      (∀ j < X.M, Continuous (fun p : (X.block j).Fld × (X.block j).Fld => J j p.1 p.2) ∧ ∀ h, (X.block j).IsTransport h (J j h)) →
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (φ : Ω → TorusField X.N) (H : ℝ → Ω → TorusField X.N), IsTorusChain X.N X.ε X.g X.lam ⊤ 0 φ H P →
        Integrable (fun ω => sqNorm (X.vec J (fun j => H (X.len j) ω) X.M)) P ∧ ∫ ω, sqNorm (X.vec J (fun j => H (X.len j) ω) X.M) ∂P ≤ Q)
    (F : SpinTestFunction (TorusSite X.N)) :
    let chi := ∑ x, twoPoint (torusCutLaw X.N X.ε X.g X.lam X.Rg 0) x
    (cutMass X.ε X.R₀ * meanCondCov X.N X.ε X.g X.lam X.R₀ ⊤ 0 (fieldPairing (zeroWave X.N)) F.1) ^ 2 ≤
      cutMass X.ε X.Rg ^ 2 * (chi * Q * (Real.exp (chi * (1 + |X.lam|)) * dirichletEnergy 1 (torusLaw X.N X.ε X.g X.lam 0 0) F.1)) := by
  intro chi
  have hε' : X.ε ∈ Set.Icc (0 : ℝ) (1 / 5) := ⟨hε.1.le, hε.2⟩
  have hgb : IsFerroParam X.g (-X.lam) := ⟨hg, fun h => absurd h hg'.ne⟩
  have hb : IsChainBase (⊤ : ℝ≥0∞) (0 : TorusField X.N) := ⟨ENNReal.zero_lt_top, fun _ => rfl⟩
  -- the transports and the chain
  have hex (j : ℕ) : ∃ J : (X.block j).Fld → (X.block j).Fld → (X.block j).Mat, j < X.M → Continuous (fun p : (X.block j).Fld × (X.block j).Fld => J p.1 p.2) ∧ ∀ h, (X.block j).IsTransport h (J h) := by
    by_cases hj : j < X.M
    · obtain ⟨-, -, J, h1, h2⟩ := covarianceTransport (X.block j) (hB j hj)
      exact ⟨J, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h => absurd h hj⟩
  choose J hJ using hex
  obtain ⟨Ω, _, P, φ, H, hch⟩ := observationChainExists.1 X.N X.ε X.g X.lam ⊤ 0 hε'.1 hε'.2 hgb hb
  have hP := hch.isProbabilityMeasure
  obtain ⟨iv, hv⟩ := hQ J hJ Ω P φ H hch
  have hlM : X.len X.M = X.Rg := X.len_last (by omega) h0 hRg
  have hl0 : X.len 0 = X.R₀ := BlockChain.len_zero X
  have hrg : X.Rg ∈ chainLengths ⊤ := ⟨hRg, le_top⟩
  have hr0 : X.R₀ ∈ chainLengths ⊤ := ⟨h0, le_top⟩
  have hHg := hch.measurable_obs X.Rg hrg
  set V : Ω → TorusField X.N := fun ω => X.vec J (fun i => H (X.len i) ω) X.M with hVdef
  have hVm : Measurable V := measurable_vec_top hch h0 hK (fun j hj => (hJ j hj).1) le_rfl
  obtain ⟨c, hc⟩ := exists_vec_bound hB (fun j hj => (hJ j hj).2) X.M le_rfl
  have hmain := chain_cov hch h0 hK hB hJ F X.M le_rfl
  rw [hlM, hl0] at hmain
  -- the left side
  have hcm (r : ℝ) (w : TorusField X.N) : Measurable fun k => cov[fieldPairing w, F.1; torusCutLaw X.N X.ε X.g X.lam r k] := by
    simp only [cov_pairing_eq hg]
    exact Finset.measurable_fun_sum _ fun x _ => (measurable_cov hg r F x).const_mul (w x)
  have e0 : ∫ ω, cov[fieldPairing (zeroWave X.N), F.1; torusCutLaw X.N X.ε X.g X.lam X.R₀ (H X.R₀ ω)] ∂P = meanCondCov X.N X.ε X.g X.lam X.R₀ ⊤ 0 (fieldPairing (zeroWave X.N)) F.1 := by
    rw [meanCondCov, ← Fluctuations.chain_map_obs hε'.1 hε'.2 hgb hb hch hr0, integral_map (hch.measurable_obs X.R₀ hr0).aemeasurable (hcm X.R₀ _).aestronglyMeasurable]
  rw [← e0, ← hmain, mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  -- the two variances
  obtain ⟨iF, hF⟩ := condVar_le (lam := X.lam) hε hg hg' hRg F
  rw [← Fluctuations.chain_map_obs hε'.1 hε'.2 hgb hb hch hrg] at iF hF
  rw [integral_map hHg.aemeasurable iF.aestronglyMeasurable] at hF
  have iF' : Integrable (fun ω => Var[F.1; torusCutLaw X.N X.ε X.g X.lam X.Rg (H X.Rg ω)]) P := iF.comp_measurable hHg
  have iC : Integrable (fun ω => cov[fieldPairing (V ω), F.1; torusCutLaw X.N X.ε X.g X.lam X.Rg (H X.Rg ω)]) P := integrable_cov hε' hgb hRg F hHg hVm fun ω x => hc _ x
  have hq (t : ℝ) : 0 ≤ (chi * ∫ ω, sqNorm (V ω) ∂P) * (t * t) + 2 * (∫ ω, cov[fieldPairing (V ω), F.1; torusCutLaw X.N X.ε X.g X.lam X.Rg (H X.Rg ω)] ∂P) * t +
      ∫ ω, Var[F.1; torusCutLaw X.N X.ε X.g X.lam X.Rg (H X.Rg ω)] ∂P := by
    have i1 := (iv.const_mul chi).mul_const (t * t)
    have i2 := (iC.const_mul 2).mul_const t
    have i3 : Integrable (fun ω => chi * sqNorm (X.vec J (fun j => H (X.len j) ω) X.M) * (t * t) + 2 * cov[fieldPairing (V ω), F.1; torusCutLaw X.N X.ε X.g X.lam X.Rg (H X.Rg ω)] * t) P := i1.add i2
    rw [← integral_const_mul, ← integral_mul_const, ← integral_const_mul, ← integral_mul_const, ← integral_add i1 i2, ← integral_add i3 iF']
    refine integral_nonneg fun ω => ?_
    have hPk : IsProbabilityMeasure (torusCutLaw X.N X.ε X.g X.lam X.Rg (H X.Rg ω)) := isProbabilityMeasure_ferroLaw hg _ _ _
    have b1 : MemLp (fieldPairing (V ω)) 2 (torusCutLaw X.N X.ε X.g X.lam X.Rg (H X.Rg ω)) := Variational.memLp_pairing hg _ _ _ _
    have b2 : MemLp F.1 2 (torusCutLaw X.N X.ε X.g X.lam X.Rg (H X.Rg ω)) := F.2.1.continuous.memLp_of_hasCompactSupport F.2.2
    have b3 := variance_nonneg (t • fieldPairing (V ω) + F.1) (torusCutLaw X.N X.ε X.g X.lam X.Rg (H X.Rg ω))
    rw [variance_add (b1.const_smul t) b2, variance_smul, covariance_smul_left] at b3
    have b4 := mul_le_mul_of_nonneg_left (var_pairing_le hε' hgb hRg (H X.Rg ω) (V ω)) (sq_nonneg t)
    change 0 ≤ chi * sqNorm (V ω) * (t * t) + 2 * cov[fieldPairing (V ω), F.1; torusCutLaw X.N X.ε X.g X.lam X.Rg (H X.Rg ω)] * t + Var[F.1; torusCutLaw X.N X.ε X.g X.lam X.Rg (H X.Rg ω)]
    have b5 : t ^ 2 * (chi * sqNorm (V ω)) = chi * sqNorm (V ω) * (t * t) := by ring
    linarith
  have h2 := discrim_le_zero hq
  rw [discrim] at h2
  have hchi : 0 ≤ chi := Finset.sum_nonneg fun x _ => by
    have h3 := FiniteSet.torus_pairMoment_nonneg (N := X.N) (lam := X.lam) hε' hgb (ENNReal.ofReal_pos.2 hRg) 0 x
    rwa [ObsLaws.cutLawTop_ofReal hRg] at h3
  have hA : 0 ≤ ∫ ω, sqNorm (V ω) ∂P := integral_nonneg fun ω => Finset.sum_nonneg fun x _ => sq_nonneg _
  have hVar : 0 ≤ ∫ ω, Var[F.1; torusCutLaw X.N X.ε X.g X.lam X.Rg (H X.Rg ω)] ∂P := integral_nonneg fun ω => variance_nonneg _ _
  refine le_trans (by linarith : _ ≤ (chi * ∫ ω, sqNorm (V ω) ∂P) * ∫ ω, Var[F.1; torusCutLaw X.N X.ε X.g X.lam X.Rg (H X.Rg ω)] ∂P) ?_
  exact mul_le_mul (mul_le_mul_of_nonneg_left hv hchi) hF hVar (mul_nonneg hchi (hA.trans hv))

end Phi44Eps.Proofs.ExponentUpper
