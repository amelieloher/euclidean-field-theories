module

public import Phi44.Statements.S8a.Interp
public import Phi44.Defs.S8b.Waves
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Phi44.Proofs.S8b.Exports.ConditionalSmooth
import Phi44.Proofs.S8b.Exports.InterpolationMean
import Phi44.Proofs.S8b.Zstep.Interpolation
import Phi44.Proofs.S8b.Zstep.JetAlgebra

/-! The one-step derivative estimate for the mean of a linear observable,
using interpolation as in paper lines 2539 and 2668. -/

namespace Phi44.Proofs

open Filter MeasureTheory
open scoped ContDiff Interval Topology

private theorem clm_iteratedFDeriv_ge_two {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (F : X →L[ℝ] ℝ) (k : ℕ) (hk : 2 ≤ k) (x : X) :
    iteratedFDeriv ℝ k F x = 0 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction j generalizing x with
  | zero =>
    change iteratedFDeriv ℝ 2 F x = 0
    ext v
    rw [iteratedFDeriv_two_apply]
    have he : fderiv ℝ F = fun _ => F := funext (fun _ => F.fderiv)
    rw [he, fderiv_const_apply, zero_apply, zero_apply, zero_apply]
  | succ j ih =>
    ext v
    change iteratedFDeriv ℝ ((2 + j) + 1) F x v = _
    rw [iteratedFDeriv_succ_apply_left]
    have he : iteratedFDeriv ℝ (2 + j) F = fun _ => 0 := funext ih
    rw [he, fderiv_const_apply, zero_apply, zero_apply, zero_apply]

private theorem clm_hasExpGrowthDerivsThrough {N : ℕ} [NeZero N]
    (F : TorusField N →L[ℝ] ℝ) (k : ℕ) : HasExpGrowthDerivsThrough k F := by
  refine ⟨F.contDiff, fun j _ => ⟨‖F‖, 1, fun φ => ?_⟩⟩
  rw [one_mul]
  rcases j with _ | _ | j
  · rw [norm_iteratedFDeriv_zero]
    exact (F.le_opNorm φ).trans (mul_le_mul_of_nonneg_left
      ((le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 1)).trans (Real.add_one_le_exp _))
      (norm_nonneg _))
  · rw [norm_iteratedFDeriv_one, F.fderiv]
    exact le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp (norm_nonneg _))
  · rw [clm_iteratedFDeriv_ge_two F _ (by omega), norm_zero]
    positivity

private theorem expNorm_hasExpGrowth {N : ℕ} [NeZero N] (a : ℝ) :
    HasExpGrowthDerivsThrough 0 (fun x : TorusField N => Real.exp (a * ‖x‖)) := by
  refine ⟨contDiff_zero.mpr (by fun_prop), fun j hj => ⟨1, a, fun x => ?_⟩⟩
  have he : j = 0 := Nat.eq_zero_of_le_zero hj
  rw [he, norm_iteratedFDeriv_zero, Real.norm_of_nonneg (Real.exp_nonneg _), one_mul]

/-- At each step with the interpolation and covariance inputs, a linear
observable has a smooth posterior mean and its third derivative is bounded
by the covariance envelope. -/
public theorem exports_linear_response_of_interp {b N : ℕ} [NeZero b] [NeZero N] (m : ℕ)
    (ν t : ℝ) (H : TorusField (b * N) → ℝ) (F : TorusField (b * N) →L[ℝ] ℝ) (r K : ℝ)
    (hK : 0 ≤ K)
    (hD : HasGibbsDensity (conditionalPotential b (interpEnergy b m (b * N) ν t H 1) 0))
    (hInterpolated :
      let μ := fun u (y : TorusField N) => conditionalLaw b (interpEnergy b m (b * N) ν t H u) y
      let V := stepV b m (b * N) ν t H
      ∀ P : TorusField (b * N) → ℝ, HasExpGrowthDerivsThrough 0 P → ∀ y,
        (∀ u ∈ Set.Icc (0 : ℝ) 1, HasJointMoments (μ u y) ![P, V, V]) ∧
        IntervalIntegrable (fun u => jointCumulant (μ u y) ![P, V]) volume 0 1 ∧
        ∫ x, P x ∂μ 1 y = (∫ x, P x ∂μ 0 y) - ∫ u in (0 : ℝ)..1, jointCumulant (μ u y) ![P, V])
    (hGaussian :
      let μ := fun y : TorusField N => conditionalLaw b (interpEnergy b m (b * N) ν t H 0) y
      ContDiff ℝ ∞ (fun y => ∫ x, F x ∂μ y) ∧
      ∀ ys : Fin 3 → TorusSite N, ∀ y,
        derivEntry 3 (fun y => ∫ x, F x ∂μ y) y ys =
          ∫ x, contractJ b m N ν t (derivEntry 3 F x) ys ∂μ y)
    (hCumulant :
      let μ := fun u (y : TorusField N) => conditionalLaw b (interpEnergy b m (b * N) ν t H u) y
      let V := stepV b m (b * N) ν t H
      let Cov := fun u y => jointCumulant (μ u y) ![F, V]
      ∀ u ∈ Set.Icc (0 : ℝ) 1, ContDiff ℝ 3 (Cov u) ∧
        ∀ j, 1 ≤ j → j ≤ 3 → DerivBound r j (Cov u) K) :
    ContDiff ℝ ∞ (fun y => ∫ x, F x ∂conditionalLaw b (interpEnergy b m (b * N) ν t H 1) y) ∧
      DerivBound r 3 (fun y => ∫ x, F x ∂conditionalLaw b (interpEnergy b m (b * N) ν t H 1) y) K := by
  let μ := fun u (y : TorusField N) => conditionalLaw b (interpEnergy b m (b * N) ν t H u) y
  let V := stepV b m (b * N) ν t H
  let Cov := fun u y => jointCumulant (μ u y) ![F, V]
  have hExp (a : ℝ) : Integrable (fun x => Real.exp (a * ‖x‖)) (μ 1 0) := by
    have hh := (hInterpolated _ (expNorm_hasExpGrowth a) 0).1 1 (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1)
      ({0} : Finset (Fin 3))
    simpa only [Finset.prod_singleton, Matrix.cons_val_zero] using hh
  have hF : ∃ K a : ℝ, 0 ≤ K ∧ ∀ x, ‖F x‖ ≤ K * Real.exp (a * ‖x‖) := by
    refine ⟨‖F‖, 1, norm_nonneg _, fun x => (F.le_opNorm x).trans ?_⟩
    rw [one_mul]
    exact mul_le_mul_of_nonneg_left
      ((le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 1)).trans (Real.add_one_le_exp _))
      (norm_nonneg _)
  have hc : ContDiff ℝ ∞ (fun y => ∫ x, F x ∂μ 1 y) :=
    exports_conditional_mean_contDiff hD hExp F F.continuous hF
  have hG₀ (y : TorusField N) (ys : Fin 3 → TorusSite N) :
      derivEntry 3 (fun y => ∫ x, F x ∂μ 0 y) y ys = 0 := by
    rw [hGaussian.2 ys y]
    simp only [derivEntry, clm_iteratedFDeriv_ge_two F 3 (by decide), zero_apply, contractJ, contract, zero_mul,
      Finset.sum_const_zero, integral_zero]
  have hi (y : TorusField N) := (hInterpolated F (clm_hasExpGrowthDerivsThrough F 0) y).2
  exact ⟨hc, exports_interpolated_linear_mean_bound hK (hGaussian.1.of_le (by simp))
    (hc.of_le (by simp)) hG₀ (fun u hu => (hCumulant u hu).1) (fun y => (hi y).1)
    (fun y => (hi y).2) (fun j hj₀ hj u hu => (hCumulant u hu).2 j hj₀ hj)⟩

/-- The window estimates of Lemmas 8.6 and 8.8 give both smoothness and the
third-derivative envelope for a linear observable of the fine field. -/
public theorem exports_linear_step_third_bound
    (hI : InterpolatedStep.Stmt) (hC : PerturbationCumulants.Stmt) :
    ∀ᶠ ϱ in 𝓝[>] (0 : ℝ), ∀ᶠ κ in 𝓝[>] (0 : ℝ), ∀ᶠ δ in 𝓝[>] (0 : ℝ),
    ∀ᶠ Λ in atTop, ∀ᶠ ϱ' in 𝓝[>] (0 : ℝ),
    ∀ᶠ (b : ℕ) in atTop, ∀ [NeZero b], Odd b →
    ∀ᶠ θ in 𝓝[>] (0 : ℝ), ∀ᶠ Λ' in atTop, ∀ᶠ ς in 𝓝[>] (0 : ℝ),
    ∀ (Q : ℕ) [NeZero Q], IsDepthRatio b θ Q →
    ∀ A : ℝ, 1 ≤ A → ∃ C > (0 : ℝ),
    ∀ K > (0 : ℝ), ∀ K' > (0 : ℝ), ∀ᶠ g in 𝓝[>] (0 : ℝ),
    ∀ (M : ℕ) (s : Stop b θ M) (m : ℕ), m < s.n →
    ∀ (H : TorusField (b * levelSide Q b M (m + 1)) → ℝ) (ν r gm a : ℝ), 0 ≤ a → a ≤ A * gm →
      InWindow b m (b * levelSide Q b M (m + 1)) ⟨ϱ, ϱ', κ * δ, δ, Λ, Λ', ς, θ⟩
        (s.sched m) K K' g a H ν r gm →
      ∀ (F : TorusField (b * levelSide Q b M (m + 1)) →L[ℝ] ℝ) (D : ℝ), 0 ≤ D →
        DerivBound ϱ' 1 F D → DerivBound ϱ' 2 F D →
        (∀ y, Integrable F (conditionalLaw b H y)) ∧
        ContDiff ℝ ∞ (fun y => ∫ x, F x ∂conditionalLaw b H y) ∧
        DerivBound (2 * ϱ') 3 (fun y => ∫ x, F x ∂conditionalLaw b H y) (C * D * gm) := by
  filter_upwards [hI, hC] with ϱ hi hc
  filter_upwards [hi, hc] with κ hi hc
  filter_upwards [hi, hc] with δ hi hc
  filter_upwards [hi, hc] with Λ hi hc
  filter_upwards [hi, hc] with ϱ' hi hc
  filter_upwards [hi, hc] with b hi hc
  intro _ ho
  specialize hi ho
  specialize hc ho
  filter_upwards [hi, hc] with θ hi hc
  filter_upwards [hi, hc] with Λ' hi hc
  filter_upwards [hi, hc] with ς hi hc
  intro Q _ hQ A hA
  obtain ⟨C, hC, hc⟩ := hc Q hQ
  obtain ⟨C_A, hC_A, hc⟩ := hc A hA
  refine ⟨C * C_A, mul_pos hC hC_A, ?_⟩
  intro K hK K' hK'
  filter_upwards [hi Q hQ K hK A hA K' hK', hc K hK K' hK'] with g hi hc
  intro M s m hm H ν r gm a ha hag hw F D hD hF₁ hF₂
  let N := levelSide Q b M (m + 1)
  let t := s.sched m
  let μ := fun u (y : TorusField N) => conditionalLaw b (interpEnergy b m (b * N) ν t H u) y
  let V := stepV b m (b * N) ν t H
  obtain ⟨hiDomain, _, hiInterp, hiGauss⟩ := hi M s m hm H ν r gm a ha hag hw
  obtain ⟨hcCov, hcV⟩ := hc M s m hm H ν r gm a ha hag hw
  let L : Fin 2 → TorusField (b * N) → ℝ := ![F, V]
  let Kpair : Fin 2 → ℝ := ![D, C_A * gm]
  have hVdiff : Differentiable ℝ V ∧ Differentiable ℝ (fderiv ℝ V) := by
    have hV : ContDiff ℝ ∞ V := by
      unfold V stepV refQuad Matrix.mulVec dotProduct
      have hh : ContDiff ℝ ∞ H := hw.2.1.2.1.1
      fun_prop
    exact ⟨hV.differentiable (by simp), (hV.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero⟩
  have hd : ∀ j, Differentiable ℝ (L j) ∧ Differentiable ℝ (fderiv ℝ (L j)) := by
    intro j
    fin_cases j
    · change Differentiable ℝ F ∧ Differentiable ℝ (fderiv ℝ F)
      have hd' : fderiv ℝ F = fun _ => F := funext fun _ => F.fderiv
      rw [hd']
      exact ⟨F.differentiable, differentiable_const _⟩
    · exact hVdiff
  have hB (j : ℕ) (hj : j ∈ ({1, 2} : Finset ℕ)) (h : DerivBound ϱ' j F D) :
      ∀ i, DerivBound ϱ' j (L i) (Kpair i) := by
    intro i
    fin_cases i
    · exact h
    · exact (hcV j hj).2.2.2.2
  have hprod : C * ∏ j, Kpair j = C * C_A * D * gm := by
    simp only [Fin.prod_univ_two, Kpair, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hCumulant (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
      ContDiff ℝ 3 (fun y => jointCumulant (μ u y) L) ∧
        ∀ j, 1 ≤ j → j ≤ 3 →
          DerivBound (2 * ϱ') j (fun y => jointCumulant (μ u y) L) (C * C_A * D * gm) := by
    have h (j : ℕ) (h₁ : 1 ≤ j) (h₈ : j ≤ 8) :=
      hcCov 2 (by simp) j h₁ h₈ u hu L Kpair hd
        (hB 1 (by simp) hF₁) (hB 2 (by simp) hF₂)
    refine ⟨(h 1 le_rfl (by decide)).2.1.of_le (by norm_num), ?_⟩
    intro j h₁ hj
    have hh := (h j h₁ (hj.trans (by decide))).2.2
    exact hprod ▸ hh
  have hEnd := hiDomain.2.2.2 1 (by norm_num) (0 : TorusField N) |>.1
  have hInterp (P : TorusField (b * N) → ℝ) (hP : HasExpGrowthDerivsThrough 0 P)
      (y : TorusField N) :=
    let h := hiInterp.2.2 P hP y
    And.intro (fun u hu => (h.1 u hu).1) (And.intro h.2.1 h.2.2.1)
  obtain ⟨_, hGs, _, hGj⟩ := hiGauss 3 F (clm_hasExpGrowthDerivsThrough F 3)
  have hgm : 0 < gm := hw.2.2.2.2.1
  have hStep := exports_linear_response_of_interp m ν t H F (2 * ϱ') (C * C_A * D * gm)
    (by positivity) hEnd hInterp ⟨hGs, fun ys y => (hGj ys).1 y |>.2⟩ hCumulant
  have hFi (y : TorusField N) : Integrable F (conditionalLaw b H y) := by
    have hh := (hInterp F (clm_hasExpGrowthDerivsThrough F 0) y).1 1
      (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1) ({0} : Finset (Fin 3))
    simpa only [μ, Finset.prod_singleton, Matrix.cons_val_zero, zstep_interp_one_law] using hh
  exact ⟨hFi, by simpa only [zstep_interp_one_law] using hStep⟩

private noncomputable def exports_waveCLM {N : ℕ} [NeZero N] (p : TorusSite N) :
    TorusField N →L[ℝ] ℂ :=
  ∑ x, waveCoeff p x • Complex.ofRealCLM.comp (ContinuousLinearMap.proj x)

private theorem exports_waveCLM_apply {N : ℕ} [NeZero N] (p : TorusSite N) (φ : TorusField N) :
    exports_waveCLM p φ = wave p φ := by
  simp only [exports_waveCLM, wave, sum_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
    Complex.ofRealCLM_apply, ContinuousLinearMap.proj_apply]

private theorem exports_waveCLM_single {N : ℕ} [NeZero N] (p x : TorusSite N) :
    exports_waveCLM p (Pi.single x 1) = waveCoeff p x := by
  rw [exports_waveCLM_apply]
  simp [wave, Pi.single_apply, apply_ite Complex.ofReal]

private theorem component_wave_bounds {N : ℕ} [NeZero N] (p : TorusSite N)
    (L : ℂ →L[ℝ] ℝ) (hL : ∀ z, |L z| ≤ ‖z‖) (r : ℝ) :
    let F := L.comp (exports_waveCLM p)
    DerivBound r 1 F (((N : ℝ) ^ 2)⁻¹) ∧ DerivBound r 2 F (((N : ℝ) ^ 2)⁻¹) := by
  intro F
  constructor
  · intro φ xs
    rw [derivEntry, iteratedFDeriv_one_apply, F.fderiv]
    change |L (exports_waveCLM p (Pi.single (xs 0) 1))| ≤ _
    rw [exports_waveCLM_single]
    have hc : ‖waveCoeff p (xs 0)‖ = ((N : ℝ) ^ 2)⁻¹ := by
      simp only [waveCoeff, norm_mul, norm_inv, norm_pow, Complex.norm_natCast,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    rw [← hc]
    apply (hL _).trans
    apply le_mul_of_one_le_right (norm_nonneg _)
    let z := xs 0
    have hz : torusDist z z = 0 := by simp [z, torusDist, cdist]
    unfold envGrowth
    refine le_trans ?_ (Finset.single_le_sum (f := fun x => (1 : TorusField N) x *
      Real.exp (-r * ∑ i, torusDist x (xs i)) * ∑ u, Real.exp (-r * torusDist x u + |φ u|))
      (fun x _ => by simp only [Pi.one_apply, one_mul]; positivity) (Finset.mem_univ z))
    simp only [Pi.one_apply, one_mul, Fin.sum_univ_one, ← show z = xs 0 from rfl, hz, mul_zero,
      Real.exp_zero]
    refine le_trans ?_ (Finset.single_le_sum (f := fun u => Real.exp (-r * torusDist z u + |φ u|))
      (fun _ _ => Real.exp_nonneg _) (Finset.mem_univ z))
    simp only [hz, mul_zero, zero_add]
    exact Real.one_le_exp (abs_nonneg _)
  · intro φ xs
    rw [derivEntry, clm_iteratedFDeriv_ge_two F 2 le_rfl, zero_apply, abs_zero]
    exact mul_nonneg (by positivity) (zstep_envGrowth_nonneg xs φ)

/-- The third derivative of the one-step conditional mean of a wave has
the factor of the running coupling required at paper line 2668. -/
public theorem exports_wave_step_third_bound
    (hI : InterpolatedStep.Stmt) (hC : PerturbationCumulants.Stmt) :
    ∀ᶠ ϱ in 𝓝[>] (0 : ℝ), ∀ᶠ κ in 𝓝[>] (0 : ℝ), ∀ᶠ δ in 𝓝[>] (0 : ℝ),
    ∀ᶠ Λ in atTop, ∀ᶠ ϱ' in 𝓝[>] (0 : ℝ),
    ∀ᶠ (b : ℕ) in atTop, ∀ [NeZero b], Odd b →
    ∀ᶠ θ in 𝓝[>] (0 : ℝ), ∀ᶠ Λ' in atTop, ∀ᶠ ς in 𝓝[>] (0 : ℝ),
    ∀ (Q : ℕ) [NeZero Q], IsDepthRatio b θ Q →
    ∀ A : ℝ, 1 ≤ A → ∃ C > (0 : ℝ),
    ∀ K > (0 : ℝ), ∀ K' > (0 : ℝ), ∀ᶠ g in 𝓝[>] (0 : ℝ),
    ∀ (M : ℕ) (s : Stop b θ M) (m : ℕ), m < s.n →
    ∀ (H : TorusField (b * levelSide Q b M (m + 1)) → ℝ) (ν r gm a : ℝ), 0 ≤ a → a ≤ A * gm →
      InWindow b m (b * levelSide Q b M (m + 1)) ⟨ϱ, ϱ', κ * δ, δ, Λ, Λ', ς, θ⟩
        (s.sched m) K K' g a H ν r gm →
      ∀ (p : TorusSite (b * levelSide Q b M (m + 1))),
        ContDiff ℝ ∞ (condExpStep b H (wave p)) ∧
        ∀ y ys, ‖derivEntryC 3 (condExpStep b H (wave p)) y ys‖ ≤
          C * gm * (((b * levelSide Q b M (m + 1) : ℕ) : ℝ) ^ 2)⁻¹ *
            envGrowth (2 * ϱ') 1 ys y := by
  have h := exports_linear_step_third_bound hI hC
  filter_upwards [h] with ϱ h
  filter_upwards [h] with κ h
  filter_upwards [h] with δ h
  filter_upwards [h] with Λ h
  filter_upwards [h] with ϱ' h
  filter_upwards [h] with b h
  intro _ ho
  specialize h ho
  filter_upwards [h] with θ h
  filter_upwards [h] with Λ' h
  filter_upwards [h] with ς h
  intro Q _ hQ A hA
  obtain ⟨C, hC, h⟩ := h Q hQ A hA
  refine ⟨2 * C, by positivity, ?_⟩
  intro K hK K' hK'
  filter_upwards [h K hK K' hK'] with g h
  intro M s m hm H ν r gm a ha hag hw p
  let N := levelSide Q b M (m + 1)
  let D := (((b * N : ℕ) : ℝ) ^ 2)⁻¹
  let Fr := Complex.reCLM.comp (exports_waveCLM p)
  let Fi := Complex.imCLM.comp (exports_waveCLM p)
  let R (y : TorusField N) := ∫ x, Fr x ∂conditionalLaw b H y
  let I (y : TorusField N) := ∫ x, Fi x ∂conditionalLaw b H y
  let Lr := Complex.ofRealCLM
  let Li := Complex.I • Complex.ofRealCLM
  obtain ⟨hr₁, hr₂⟩ := component_wave_bounds p Complex.reCLM Complex.abs_re_le_norm ϱ'
  obtain ⟨hi₁, hi₂⟩ := component_wave_bounds p Complex.imCLM Complex.abs_im_le_norm ϱ'
  specialize h M s m hm H ν r gm a ha hag hw
  obtain ⟨hri, hr, hr₃⟩ := h Fr D (by positivity) hr₁ hr₂
  obtain ⟨hii, hi, hi₃⟩ := h Fi D (by positivity) hi₁ hi₂
  have he (x : TorusField (b * N)) : wave p x = Lr (Fr x) + Li (Fi x) := by
    simp only [Lr, Li, Fr, Fi, ContinuousLinearMap.comp_apply, exports_waveCLM_apply,
      Complex.reCLM_apply, Complex.imCLM_apply, Complex.ofRealCLM_apply, smul_apply, smul_eq_mul]
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  have hwave : condExpStep b H (wave p) = fun y => Lr (R y) + Li (I y) := by
    funext y
    unfold condExpStep
    simp_rw [he]
    rw [integral_add (Lr.integrable_comp (hri y)) (Li.integrable_comp (hii y))]
    exact congrArg₂ (· + ·) (Lr.integral_comp_comm (hri y)) (Li.integral_comp_comm (hii y))
  have hr' : ContDiff ℝ 3 R := hr.of_le (by simp)
  have hi' : ContDiff ℝ 3 I := hi.of_le (by simp)
  rw [hwave]
  refine ⟨(Lr.contDiff.comp hr).add (Li.contDiff.comp hi), ?_⟩
  intro y ys
  have hd : derivEntryC 3 (fun y => Lr (R y) + Li (I y)) y ys =
      Lr (derivEntry 3 R y ys) + Li (derivEntry 3 I y ys) := by
    unfold derivEntryC derivEntry
    change (iteratedFDeriv ℝ 3 (fun x => (Lr ∘ R) x + (Li ∘ I) x) y) _ = _
    rw [fun_iteratedFDeriv_add_apply (Lr.contDiff.comp hr').contDiffAt (Li.contDiff.comp hi').contDiffAt,
      add_apply]
    change (iteratedFDeriv ℝ 3 (Lr ∘ R) y _) + (iteratedFDeriv ℝ 3 (Li ∘ I) y _) = _
    rw [Lr.iteratedFDeriv_comp_left hr'.contDiffAt le_rfl,
      Li.iteratedFDeriv_comp_left hi'.contDiffAt le_rfl]
    rfl
  have hLr (s : ℝ) : ‖Lr s‖ = |s| := by
    simp only [Lr, Complex.ofRealCLM_apply, Complex.norm_real, Real.norm_eq_abs]
  have hLi (s : ℝ) : ‖Li s‖ = |s| := by
    simp only [Li, smul_apply, smul_eq_mul, Complex.ofRealCLM_apply, norm_mul,
      Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  rw [hd]
  calc
    _ ≤ ‖Lr (derivEntry 3 R y ys)‖ + ‖Li (derivEntry 3 I y ys)‖ := norm_add_le _ _
    _ ≤ (C * D * gm) * envGrowth (2 * ϱ') 1 ys y + (C * D * gm) * envGrowth (2 * ϱ') 1 ys y := by
      rw [hLr, hLi]
      exact add_le_add (hr₃ y ys) (hi₃ y ys)
    _ = _ := by change _ = (2 * C) * gm * D * _; ring

end Phi44.Proofs
