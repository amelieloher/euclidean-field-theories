module

public import Phi44Eps.Statements.S15.VariationalStatements
public import Phi44Eps.Proofs.S1314.SpecificHeat.Energy
public import Phi44Eps.Proofs.S18A.ToIsing.ShortLength
import Phi44Eps.Proofs.Foundations.FerroLaw.Probability
import Phi44Eps.Proofs.Foundations.ObservationEnergy.Window
import Phi44Eps.Proofs.Foundations.PressureSecond.Limit
import Phi44Eps.Proofs.S1314.SpecificHeat.Literal
import Phi44Eps.Proofs.S15.Poincare.Gradient
import Phi44Eps.Proofs.S15.Poincare.Main
import Phi44Eps.Proofs.S15.Poincare.Mixture
import Phi44Eps.Proofs.S15.Variational.Lipschitz
import Phi44Eps.Proofs.S16.Variance.Gradient
import Phi44Eps.Proofs.S16.Variance.Mixture
import Phi44Eps.Proofs.S18A.ToIsing.Mean
import Phi44Eps.Proofs.S18A.Stationary.SquareBounds
import Phi44Eps.Proofs.S5.FreeLaws.SecondMoment

/-!
# The mean conditional variance of the energy at a fixed length

Paper `paper/phi44eps.tex`, Proposition 14.5, Step 5 (line 5405): at the length `R_*` the quantity `I(R_*)` is bounded. The paper takes this from the sums of the truncated correlations. Here it follows for `g < ∞` from the Poincaré inequality at an
arbitrary source (Lemma 15.9), whose right side is the second moment of the field, and for `g = ∞` from the inequality for the heat-bath form: a flip of one spin changes the energy by a bounded amount.
-/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.SpecificHeat

variable {N : ℕ} [NeZero N] {ε : ℝ} {g : ℝ≥0∞} {lam : ℝ}

private theorem card_site : (Fintype.card (TorusSite N) : ℝ) = (N : ℝ) ^ 3 := by simp [TorusSite, ZMod.card]

/-- The mean over the observation at the length `r` of the means given the observation. -/
private theorem mean_mean (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hg : IsFerroParam g (-lam)) {r : ℝ} (hr : 0 < r) {F : TorusField N → ℝ} (hF : Measurable F)
    (hi : Integrable F (torusCutLawTop N ε g lam ⊤ 0)) : Integrable (fun k => ∫ φ, F φ ∂torusCutLaw N ε g lam r k) (torusObsLaw N ε g lam r ⊤ 0) ∧
      ∫ k, ∫ φ, F φ ∂torusCutLaw N ε g lam r k ∂torusObsLaw N ε g lam r ⊤ 0 = ∫ φ, F φ ∂torusCutLawTop N ε g lam ⊤ 0 := by
  let M : ObsModel := ⟨ε, g, lam, N, r⟩
  have hM : M.IsAdmissible := ⟨hε.1, hε.2, hg, hr⟩
  obtain ⟨κ, hκ, hκk, e⟩ := ObsVariance.exists_fieldEtaKernel (M := M) hM (t := r) le_rfl
  have e1 : torusObsPairLaw N ε g lam r ⊤ 0 = κ ∘ₘ torusObsLaw N ε g lam r ⊤ 0 := e ⊤ (0 : TorusField N) isChainBase_top le_top
  have hi' : Integrable (fun p : TorusField N × TorusField N => F p.1) (torusObsPairLaw N ε g lam r ⊤ 0) := by
    rw [← map_fst_pairLaw_top r] at hi
    exact hi.comp_measurable measurable_fst
  have e2 (k : TorusField N) : ∫ p, F p.1 ∂κ k = ∫ φ, F φ ∂torusCutLaw N ε g lam r k := by
    rw [hκk, ← Poincare.map_fst_pairLaw r hr k]
    exact (integral_map measurable_fst.aemeasurable hF.aestronglyMeasurable).symm
  have e3 : ∫ p, F p.1 ∂torusObsPairLaw N ε g lam r ⊤ 0 = ∫ φ, F φ ∂torusCutLawTop N ε g lam ⊤ 0 := by
    rw [← map_fst_pairLaw_top r]
    exact (integral_map measurable_fst.aemeasurable hF.aestronglyMeasurable).symm
  rw [e1] at hi'
  have h2 := ObsVariance.integral_mean hi'
  rw [← e1, e3] at h2
  exact ⟨(ObsVariance.integrable_mean hi').congr (ae_of_all _ e2), (integral_congr_ae (ae_of_all _ fun k => (e2 k).symm)).trans h2⟩

/-! ### Finite coupling -/

private theorem energy_finite (hg : g ≠ ⊤) (φ : TorusField N) : energy N ε g lam φ = 1 / 2 * ∑ x, φ x ^ 2 := by
  have h (u : TorusSite N) : energyKernel N ε g u = if u = 0 then 1 else 0 := by
    rw [energyKernel]
    have e : (fun w : Site => if torusProj N w = u then PressureSecond.slopeKernel ε g w else 0) = fun w => if w = 0 then (if u = 0 then 1 else 0) else 0 := by
      funext w
      rw [PressureSecond.slopeKernel, ite_eq_right hg]
      by_cases hw : w = 0
      · subst hw
        have h0 : torusProj N (0 : Site) = 0 := by funext i; simp [torusProj]
        simp [h0, eq_comm]
      · simp [hw]
    rw [e, tsum_ite_eq]
  rw [energy, energyCoef, ite_eq_right hg]
  congr 1
  simp only [h, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single 0 (fun u _ hu => by simp [hu]) (by simp)]
  simp [pow_two]

/-- **Finite coupling**: by the Poincaré inequality. -/
theorem meanCondCov_energy_finite (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 5)) (hg : 0 < g) (hgt : g < ⊤) {r : ℝ} (hr : 0 < r) :
    meanCondCov N ε g lam r ⊤ 0 (energy N ε g lam) (energy N ε g lam) ≤
      Real.exp ((∑ x, twoPoint (torusCutLaw N ε g lam r 0) x) * (1 + |lam|)) * ((N : ℝ) ^ 3 * (max (-lam) 0 / g.toReal + 1 / √g.toReal)) := by
  classical
  have hε' : ε ∈ Set.Icc (0 : ℝ) (1 / 5) := ⟨hε.1.le, hε.2⟩
  have hgp : IsFerroParam g (-lam) := ⟨hg, fun h => absurd h hgt.ne⟩
  set F : TorusField N → ℝ := energy N ε g lam with hF
  have hFe : F = fun φ => 1 / 2 * ∑ x, φ x ^ 2 := funext fun φ => energy_finite hgt.ne φ
  have hFm : Measurable F := (continuous_energy ε g lam).measurable
  have hd (φ : TorusField N) : spinGradient F φ = φ := by
    funext x
    rw [spinGradient, hFe]
    have h1 : HasFDerivAt (fun φ : TorusField N => 1 / 2 * ∑ x, φ x ^ 2) ((1 / 2 : ℝ) • ∑ y, (2 * φ y) • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : TorusSite N => ℝ) y)) φ := by
      refine (HasFDerivAt.fun_sum fun y _ => ?_).const_mul _
      have h2 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : TorusSite N => ℝ) y).hasFDerivAt (x := φ) |>.pow 2
      simpa using h2
    rw [h1.fderiv]
    simp [Pi.single_apply]
  have hloc : LocallyLipschitz F := by
    rw [hFe]
    exact ContDiff.locallyLipschitz (𝕂 := ℝ) (by fun_prop)
  obtain ⟨C, k, hC⟩ := growth_energy (N := N) ε g lam
  have hC0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 0)
  have hone (φ : TorusField N) : 1 ≤ 1 + ‖φ‖ := by linarith [norm_nonneg φ]
  have hb (φ : TorusField N) : |F φ| ≤ (C + 1) * (1 + ‖φ‖) ^ (k + 1) := by
    refine (hC φ).trans (mul_le_mul (by linarith) (pow_le_pow_right₀ (hone φ) (Nat.le_succ k)) (by positivity) (by linarith))
  have hb' (φ : TorusField N) (_ : DifferentiableAt ℝ F φ) : ‖spinGradient F φ‖ ≤ (C + 1) * (1 + ‖φ‖) ^ (k + 1) := by
    rw [hd]
    have h1 : 1 + ‖φ‖ ≤ (1 + ‖φ‖) ^ (k + 1) := le_self_pow₀ (hone φ) (Nat.succ_ne_zero k)
    nlinarith [norm_nonneg φ, pow_nonneg (zero_le_one.trans (hone φ)) (k + 1)]
  have hsq (φ : TorusField N) : ‖(WithLp.toLp 2 φ : EuclideanSpace ℝ (TorusSite N))‖ ^ 2 = ∑ x, φ x ^ 2 := by simp [EuclideanSpace.norm_sq_eq]
  have key (h : TorusField N) : cov[F, F; torusCutLaw N ε g lam r h] ≤ Real.exp ((∑ x, twoPoint (torusCutLaw N ε g lam r 0) x) * (1 + |lam|)) * ∫ φ, ∑ x, φ x ^ 2 ∂torusCutLaw N ε g lam r h := by
    obtain ⟨a1, a2, a3⟩ := locallyLipschitzInFormDomain (TorusSite N) g (-lam) (torusMatrix N ε lam (torusCutKernel N ε r)) h hg hgt F (C + 1) (k + 1) hloc hb hb'
    have h2 := poincareAtSource ε hε g hg hgt lam N r h hr _ _ a3
    have b1 : (a1.toLp F : TorusField N → ℝ) =ᵐ[torusCutLaw N ε g lam r h] F := a1.coeFn_toLp
    have b2 : (a2.toLp _ : TorusField N → EuclideanSpace ℝ (TorusSite N)) =ᵐ[torusCutLaw N ε g lam r h] fun φ => WithLp.toLp 2 (spinGradient F φ) := a2.coeFn_toLp
    rw [covariance_self hFm.aemeasurable]
    refine ((variance_congr b1).symm.le.trans h2).trans (le_of_eq (congrArg _ (integral_congr_ae (b2.mono fun φ h => ?_))))
    exact (congrArg (fun z => ‖z‖ ^ 2) h).trans (by simp only [hd, hsq])
  have hmom := ((secondMomentBound ε hε' g lam ⊤ hgp ENNReal.zero_lt_top).2 hgt).1 N
  have hi (x : TorusSite N) : Integrable (fun φ : TorusField N => φ x ^ 2) (torusCutLawTop N ε g lam ⊤ 0) := (memLp_two_iff_integrable_sq (measurable_pi_apply x).aestronglyMeasurable).1 (FrozenLimit.memLp_coord (hmom x).1 x)
  obtain ⟨m1, m2⟩ := mean_mean hε' hgp hr (F := fun φ => ∑ x, φ x ^ 2) (by fun_prop) (integrable_finsetSum _ fun x _ => hi x)
  have hP := ObsVariance.isProbabilityMeasure_obsLaw (M := ⟨ε, g, lam, N, r⟩) ⟨hε'.1, hε.2, hgp, hr⟩ r ⊤ 0
  calc meanCondCov N ε g lam r ⊤ 0 F F ≤ ∫ k, Real.exp ((∑ x, twoPoint (torusCutLaw N ε g lam r 0) x) * (1 + |lam|)) * ∫ φ, ∑ x, φ x ^ 2 ∂torusCutLaw N ε g lam r k ∂torusObsLaw N ε g lam r ⊤ 0 := by
        refine integral_mono_of_nonneg (ae_of_all _ fun k => ?_) (m1.const_mul _) (ae_of_all _ key)
        change 0 ≤ cov[F, F; torusCutLaw N ε g lam r k]
        rw [covariance_self hFm.aemeasurable]
        exact variance_nonneg _ _
    _ = Real.exp ((∑ x, twoPoint (torusCutLaw N ε g lam r 0) x) * (1 + |lam|)) * ∑ x, ∫ φ, φ x ^ 2 ∂torusCutLawTop N ε g lam ⊤ 0 := by
        rw [integral_const_mul, m2, integral_finsetSum _ fun x _ => hi x]
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        rw [← card_site, ← nsmul_eq_mul]
        refine Finset.sum_le_card_nsmul _ _ _ fun x _ => ?_
        simpa only [pairMoment, ← pow_two] using (hmom x).2.2

/-! ### The Ising model -/

/-- The flip of one spin changes the energy by at most `2 ∑ |K|`. -/
private theorem energy_flip (hlam : lam < 0) (x : TorusSite N) (σ : TorusSite N → Bool) :
    |energy N ε ⊤ lam (spinField (-lam) (Function.update σ x true)) - energy N ε ⊤ lam (spinField (-lam) (Function.update σ x false))| ≤ 2 * ∑ u, |energyKernel N ε ⊤ u| := by
  have hb : 0 < -lam := neg_pos.2 hlam
  set φ := spinField (-lam) (Function.update σ x true) with hφ
  set ψ := spinField (-lam) (Function.update σ x false) with hψ
  have habs (τ : TorusSite N → Bool) (y : TorusSite N) : |spinField (-lam) τ y| = √(-lam) := by
    unfold spinField
    split_ifs <;> simp [abs_of_nonneg (Real.sqrt_nonneg _)]
  have hne {y : TorusSite N} (hy : y ≠ x) : φ y = ψ y := by simp [hφ, hψ, spinField, Function.update_of_ne hy]
  have hpr (y z : TorusSite N) : |φ y * φ z - ψ y * ψ z| ≤ (if y = x then 2 * -lam else 0) + if z = x then 2 * -lam else 0 := by
    by_cases hy : y = x ∨ z = x
    · have h1 : |φ y * φ z - ψ y * ψ z| ≤ 2 * -lam := by
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_mul, habs, habs, habs, habs, Real.mul_self_sqrt hb.le]
        linarith
      have h2 (p : Prop) [Decidable p] : 0 ≤ if p then 2 * -lam else 0 := by split_ifs <;> linarith
      rcases hy with hy | hy
      · rw [ite_eq_left hy]; linarith [h2 (z = x)]
      · rw [ite_eq_left (c := z = x) hy]; linarith [h2 (y = x)]
    · rw [not_or] at hy
      rw [hne hy.1, hne hy.2, sub_self, abs_zero, ite_eq_right hy.1, ite_eq_right hy.2, add_zero]
  rw [energy, energy, ← mul_sub, ← sum_sub_distrib, abs_mul, energyCoef, ite_eq_left rfl, abs_of_pos (by positivity)]
  have h3 : |∑ u, (∑ y, energyKernel N ε ⊤ u * (φ y * φ (y + u)) - ∑ y, energyKernel N ε ⊤ u * (ψ y * ψ (y + u)))| ≤ ∑ u, |energyKernel N ε ⊤ u| * (4 * -lam) := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun u _ => ?_)
    rw [← mul_sum, ← mul_sum, ← mul_sub, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun y _ => hpr y (y + u)).trans (le_of_eq ?_))
    have h4 (y : TorusSite N) : y + u = x ↔ y = x - u := ⟨fun h => by rw [← h, add_sub_cancel_right], fun h => by rw [h, sub_add_cancel]⟩
    simp only [sum_add_distrib, h4, sum_ite_eq', mem_univ, ite_true]
    ring
  refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans (le_of_eq ?_)
  rw [← sum_mul]
  have h5 := hlam.ne
  field_simp
  ring

/-- **The Ising model**: by the inequality for the heat-bath form. -/
theorem meanCondCov_energy_ising (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 5)) {C : ℝ} (hC : 0 < C) (hlam : lam < 0) (hb : -lam ≤ C) {r : ℝ} (hr : 1 ≤ r) :
    meanCondCov N ε ⊤ lam r ⊤ 0 (energy N ε ⊤ lam) (energy N ε ⊤ lam) ≤
      Real.exp ((∑ x, twoPoint (torusCutLaw N ε ⊤ lam r 0) x) * cutMass ε (ToIsing.shortLength C)) * (2 * ((2 * ∑ u, |energyKernel N ε ⊤ u|) ^ 2 * (N : ℝ) ^ 3)) := by
  classical
  have hε' : ε ∈ Set.Icc (0 : ℝ) (1 / 5) := ⟨hε.1.le, hε.2⟩
  have hgp : IsFerroParam ⊤ (-lam) := ⟨ENNReal.zero_lt_top, fun _ => neg_pos.2 hlam⟩
  have hr0 : 0 < r := by linarith
  set F : TorusField N → ℝ := energy N ε ⊤ lam with hF
  have hFm : Measurable F := (continuous_energy ε ⊤ lam).measurable
  set c := (2 * ∑ u, |energyKernel N ε ⊤ u|) ^ 2 with hc
  have key (h : TorusField N) : cov[F, F; torusCutLaw N ε ⊤ lam r h] ≤ Real.exp ((∑ x, twoPoint (torusCutLaw N ε ⊤ lam r 0) x) * cutMass ε (ToIsing.shortLength C)) * (2 * (c * (N : ℝ) ^ 3)) := by
    rw [covariance_self hFm.aemeasurable]
    refine (ToIsing.variance_le_heatBathForm hε hC hlam hb hr h hFm).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ two_pos.le) (Real.exp_pos _).le)
    have hP : IsProbabilityMeasure (torusCutLaw N ε ⊤ lam r h) := isProbabilityMeasure_ferroLaw ENNReal.zero_lt_top _ _ _
    have h1 := ToIsing.heatBathForm_le_of_flip (neg_pos.2 hlam) (ObsEnergy.isFerromagnetic_torusMatrix_cut (N := N) hε' lam hr0).1 h hFm (c := c) (sq_nonneg _) (A := fun _ _ => 1) (fun _ _ => zero_le_one)
      (fun x σ => by
        have h2 := energy_flip (ε := ε) hlam x σ
        have h3 := sq_le_sq' (abs_le.1 h2).1 (abs_le.1 h2).2
        have h4 : 0 ≤ c := sq_nonneg _
        linarith)
    refine h1.trans (le_of_eq ?_)
    change c * ∑ _x : TorusSite N, ∫ _φ, (1 : ℝ) ∂torusCutLaw N ε ⊤ lam r h = _
    rw [integral_const, probReal_univ, sum_const, card_univ, nsmul_eq_mul, card_site, one_smul, mul_one]
  have hP := ObsVariance.isProbabilityMeasure_obsLaw (M := ⟨ε, ⊤, lam, N, r⟩) ⟨hε'.1, hε.2, hgp, hr0⟩ r ⊤ 0
  have hP' : IsProbabilityMeasure (torusObsLaw N ε ⊤ lam r ⊤ 0) := hP
  refine (integral_mono_of_nonneg (ae_of_all _ fun k => ?_) (integrable_const _) (ae_of_all _ key)).trans (le_of_eq (by simp))
  change 0 ≤ cov[F, F; torusCutLaw N ε ⊤ lam r k]
  rw [covariance_self hFm.aemeasurable]
  exact variance_nonneg _ _

/-- The kernel of the energy of the Ising model. -/
theorem sum_abs_energyKernel_le (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) : ∑ u, |energyKernel N ε ⊤ u| ≤ ∑' w, |PressureSecond.slopeKernel ε ⊤ w| := by
  have hs := (PressureSecond.summable_slopeKernel (g := ⊤) hε).abs
  have h1 := FrozenLimit.Folds.hasSum (n := N) (k := fun w => |PressureSecond.slopeKernel ε ⊤ w|) (K := fun x => ∑' w : Site, if torusProj N w = x then |PressureSecond.slopeKernel ε ⊤ w| else 0)
    (fun x => (Summable.of_norm_bounded hs fun w => by split_ifs <;> simp).hasSum) fun _ => 1
  rw [(h1.congr_fun fun w => (one_mul _).symm).tsum_eq]
  refine sum_le_sum fun u _ => ?_
  rw [one_mul, energyKernel]
  have h2 : Summable fun w : Site => ‖if torusProj N w = u then PressureSecond.slopeKernel ε ⊤ w else 0‖ := Summable.of_norm_bounded hs fun w => by split_ifs <;> simp
  refine (norm_tsum_le_tsum_norm h2).trans (le_of_eq (tsum_congr fun w => ?_))
  split_ifs <;> simp

end Phi44Eps.Proofs.SpecificHeat
