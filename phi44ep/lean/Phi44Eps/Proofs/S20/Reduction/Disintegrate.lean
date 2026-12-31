module

public import Phi44Eps.Proofs.S20.Reduction.Version
import Phi44Eps.Proofs.S20.Chain.Disintegration
import Phi44Eps.Proofs.S20.Chain.Functional
import Phi44Eps.Proofs.S20.Free.Law
import Phi44Eps.Proofs.S20.Free.Moments
import Phi44Eps.Proofs.S20.Identity.Decomp
import Phi44Eps.Proofs.S20.Identity.Flow
import Phi44Eps.Proofs.S20.Identity.Mean
import Phi44Eps.Proofs.S20.Identity.Psi
import Phi44Eps.Proofs.S20.Kernels.Levels
import Phi44Eps.Proofs.S20.Tangent.Driver
import Phi44Eps.Proofs.S9.ChainEquation.Unique
import Phi44Eps.Proofs.S16.Laws.Joint

/-!
# The mean of the time integrals given `h_0`

Paper `paper/phi44eps.tex`, line 9072 ("`E[σ_t u_t(x)² β_{s,t}(x) | h_0]`"). Let `J(k)(x)` be the mean of `total B p x` for the chains with the base `(r_0,k)`.

* `chain_total`: for such a chain the mean of the integral over `t` is the integral of the means (Fubini).
* `exists_mean_total`: there is one measurable function `J` for all chains with the bases `(r_0,k)`.
* `disintegrate`: for the chain without cutoff, `E[∑ₓ c(h_0)(x) total(x)] = E[∑ₓ c(h_0)(x) J(h_0)(x)]`.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace Phi44Eps.Proofs.LowerReduction

open LowerTangent Reversible.Wiener

variable {B : LowerBlock} (hε : 0 < B.ε) (hε1 : B.ε ≤ 1 / 5) (hr : 0 < B.r₀) (hg : IsFerroParam B.g (-B.lam))

/-! ### A chain with the base `(r_0,k)` -/

section Base

variable {k : B.Fld} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {φ : Ω → B.Fld} {H : ℝ → Ω → B.Fld}

private theorem measurable_obsPath {R : ℝ≥0∞} {h : B.Fld} (hch : IsTorusChain B.N B.ε B.g B.lam R h φ H P) (hR : ENNReal.ofReal (B.len 0) ≤ R) :
    Measurable (obsPath H (Ioc 0 (B.len 0))) :=
  Measurable.of_eval fun s => hch.measurable_obs s ⟨s.2.1, (ENNReal.ofReal_le_ofReal s.2.2).trans hR⟩

/-- The version of the path, as a measurable function of the level and of `ω`. -/
private theorem measurable_version {R : ℝ≥0∞} {h : B.Fld} (hch : IsTorusChain B.N B.ε B.g B.lam R h φ H P) (hR : ENNReal.ofReal (B.len 0) ≤ R) :
    Measurable (Function.uncurry fun (s : ℝ) (ω : Ω) => readPath hr s (obsPath H (Ioc 0 (B.len 0)) ω)) :=
  (measurable_readPath hr).comp (measurable_fst.prodMk ((measurable_obsPath hch hR).comp measurable_snd))

include hε hε1 hr hg

/-- The second moment of `h_t` is bounded for `0 ≤ t ≤ K-1`. -/
private theorem exists_sq_bound (hch : B.IsChainFrom 0 k φ H P) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t ∈ Icc 0 B.last, Integrable (fun ω => ‖B.path H ω t‖ ^ 2) P ∧ ∫ ω, ‖B.path H ω t‖ ^ 2 ∂P ≤ A := by
  have hl := LowerIdentity.last_nonneg (B := B) hε
  obtain ⟨A, hA, h⟩ := LowerIdentity.exists_moment_bound (N := B.N) hε.le hε1 hg (B.len_pos hr 0) ⟨B.len_pos hr B.last, LowerKernel.len_anti hr hl⟩ k 2
  refine ⟨A, hA, fun t ht => ?_⟩
  obtain ⟨hm, hlaw⟩ := LowerFree.map_path hε hε1 hg hr hch ht.1
  obtain ⟨h1, h2⟩ := h (B.len t) ⟨LowerKernel.len_anti hr ht.2, LowerKernel.len_anti hr ht.1⟩
  have hc : Continuous fun x : B.Fld => (1 + ‖x‖) ^ 2 := by fun_prop
  change P.map (H (B.len t)) = torusObsLaw B.N B.ε B.g B.lam (B.len t) (.ofReal (B.len 0)) k at hlaw
  rw [← hlaw] at h1 h2
  rw [integral_map hm.aemeasurable hc.aestronglyMeasurable] at h2
  have h3 : Integrable (fun ω => (1 + ‖B.path H ω t‖) ^ 2) P := (integrable_map_measure hc.aestronglyMeasurable hm.aemeasurable).1 h1
  have h4 (ω : Ω) : ‖B.path H ω t‖ ^ 2 ≤ (1 + ‖B.path H ω t‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (by linarith [norm_nonneg (B.path H ω t)]) 2
  have h5 : Integrable (fun ω => ‖B.path H ω t‖ ^ 2) P := h3.mono' (hm.norm.pow_const 2).aestronglyMeasurable (.of_forall fun ω => by rw [Real.norm_of_nonneg (by positivity)]; exact h4 ω)
  exact ⟨h5, (integral_mono h5 h3 h4).trans h2⟩

/-- **Fubini's theorem for a chain with the base `(r_0,k)`.** -/
theorem chain_total (hch : B.IsChainFrom 0 k φ H P) (x : TorusSite B.N) :
    (∀ t ∈ Icc 0 B.last, Integrable (fun ω => rate B t (B.path H ω) x) P) ∧ IntervalIntegrable (fun t => ∫ ω, rate B t (B.path H ω) x ∂P) volume 0 B.last ∧
      Integrable (fun ω => total B (B.path H ω) x) P ∧ ∫ ω, total B (B.path H ω) x ∂P = ∫ t in (0 : ℝ)..B.last, ∫ ω, rate B t (B.path H ω) x ∂P := by
  have hP : IsProbabilityMeasure P := hch.isProbabilityMeasure
  have hl := LowerIdentity.last_nonneg (B := B) hε
  obtain ⟨_, -, hrep⟩ := LowerFree.exists_representation hε hε1 hg hr hch
  obtain ⟨A, hA, hsq⟩ := exists_sq_bound hε hε1 hr hg hch
  obtain ⟨C, hC, hb⟩ := exists_rate_bound hε hε1 hr hg x
  have hv := measurable_version hr hch le_rfl
  set q : ℝ → Ω → B.Fld := fun s ω => readPath hr s (obsPath H (Ioc 0 (B.len 0)) ω) with hq
  have he : ∀ᵐ ω ∂P, ∀ s ∈ Icc 0 B.last, q s ω = B.path H ω s := hrep.mono fun ω hω s hs => readPath_eq hr (hω.1.mono Icc_subset_Ici_self) hs
  have hrate : Measurable fun z : ℝ × Ω => rate B z.1 (fun s => q s z.2) x := measurable_rate hε hε1 hr hg hv x
  have e1 (t : ℝ) (ht : t ∈ Icc 0 B.last) : (fun ω => rate B t (fun s => q s ω) x) =ᵐ[P] fun ω => rate B t (B.path H ω) x :=
    he.mono fun ω hω => rate_congr ht.1 (fun s hs => hω s ⟨hs.1, hs.2.trans ht.2⟩) x
  have e2 : (fun ω => total B (fun s => q s ω) x) =ᵐ[P] fun ω => total B (B.path H ω) x := he.mono fun ω hω => total_congr hε hω x
  have h1 (t : ℝ) (ht : t ∈ Icc 0 B.last) : Integrable (fun ω => rate B t (fun s => q s ω) x) P := by
    refine ((hsq t ht).1.const_mul C).mono' (hrate.comp measurable_prodMk_left).aestronglyMeasurable ((e1 t ht).mono fun ω hω => ?_)
    exact (congrArg norm hω).trans_le (hb t ht _)
  have h2 : Integrable (Function.uncurry fun (t : ℝ) (ω : Ω) => rate B t (fun s => q s ω) x) ((volume.restrict (Ioc 0 B.last)).prod P) := by
    have hrate' : Measurable (Function.uncurry fun (t : ℝ) (ω : Ω) => rate B t (fun s => q s ω) x) := hrate
    rw [integrable_prod_iff hrate'.aestronglyMeasurable]
    refine ⟨(ae_restrict_mem measurableSet_Ioc).mono fun t ht => h1 t (Ioc_subset_Icc_self ht), (integrable_const (C * A)).mono' hrate'.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioc).mono fun t ht => ?_)⟩
    have ht' := Ioc_subset_Icc_self ht
    rw [Real.norm_of_nonneg (integral_nonneg fun ω => norm_nonneg _)]
    calc _ ≤ ∫ ω, C * ‖B.path H ω t‖ ^ 2 ∂P := integral_mono_ae (h1 t ht').norm ((hsq t ht').1.const_mul C) ((e1 t ht').mono fun ω hω =>
            (congrArg norm hω).trans_le (hb t ht' _))
      _ ≤ C * A := by
          rw [integral_const_mul]
          exact mul_le_mul_of_nonneg_left (hsq t ht').2 hC
  have h3 : ∫ ω, total B (fun s => q s ω) x ∂P = ∫ t in (0 : ℝ)..B.last, ∫ ω, rate B t (fun s => q s ω) x ∂P := by
    simp only [total, intervalIntegral.integral_of_le hl]
    exact (integral_integral_swap h2).symm
  have h4 : IntegrableOn (fun t => ∫ ω, rate B t (fun s => q s ω) x ∂P) (Ioc 0 B.last) := h2.integral_prod_left
  have h5 : Integrable (fun ω => total B (fun s => q s ω) x) P := by
    simp only [total, intervalIntegral.integral_of_le hl]
    exact h2.integral_prod_right
  refine ⟨fun t ht => (h1 t ht).congr (e1 t ht), ?_, h5.congr e2, ?_⟩
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hl]
    exact h4.congr_fun (fun t ht => integral_congr_ae (e1 t (Ioc_subset_Icc_self ht))) measurableSet_Ioc
  · rw [← integral_congr_ae e2, h3]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hl] at ht
    exact integral_congr_ae (e1 t ht)

end Base

/-! ### The mean as a function of `k` -/

include hε hε1 hr hg

/-- The mean of `total` for the chains with the base `(r_0,k)` is a measurable function of `k`. -/
theorem exists_mean_total : ∃ J : B.Fld → B.Fld, Measurable J ∧
    ∀ (k : B.Fld) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (φ : Ω → B.Fld) (H : ℝ → Ω → B.Fld), B.IsChainFrom 0 k φ H P → ∀ x, ∫ ω, total B (B.path H ω) x ∂P = J k x := by
  have hl := LowerIdentity.last_nonneg (B := B) hε
  have hR := B.len_pos hr 0
  have hmem : B.len B.last ∈ Ioc 0 (B.len 0) := ⟨B.len_pos hr B.last, LowerKernel.len_anti hr hl⟩
  choose F hF _ using fun (k : B.Fld) (z : WienerPath (TorusSite B.N)) => observationChainUnique B.N B.ε B.g B.lam (B.len 0) hε.le hε1 hg hR (pathOf z) (continuous_pathOf z) k
  obtain ⟨Λ, hΛ, hL⟩ := LowerIdentity.exists_lipschitz_flow (N := B.N) hε.le hε1 hg hR hmem
  have hproj (s : ℝ) : (projIcc 0 B.last hl s : ℝ) ∈ Icc 0 B.last := (projIcc 0 B.last hl s).2
  have hs1 (s : ℝ) : B.len (projIcc 0 B.last hl s) ∈ Ioc 0 (B.len 0) := ⟨B.len_pos hr _, LowerKernel.len_anti hr (hproj s).1⟩
  have hcs : Continuous fun s : ℝ => B.len (projIcc 0 B.last hl s) := (LowerIdentity.continuous_len B).comp (continuous_subtype_val.comp continuous_projIcc)
  -- the flow is measurable in the level, the Brownian path and the base point
  let U : ℝ → WienerPath (TorusSite B.N) × B.Fld → B.Fld := fun s p => F p.2 p.1 (B.len (projIcc 0 B.last hl s))
  have hU : Measurable (Function.uncurry U) := by
    refine measurable_uncurry_of_continuous_of_measurable (u := U) (fun p => ?_) fun s => ?_
    · exact (hF p.2 p.1).continuousOn |> continuousOn_pi.2 |>.comp_continuous hcs hs1
    · refine Continuous.measurable (continuous_prod_of_continuous_lipschitzWith' _ ⟨Λ, hΛ⟩ (fun z => LipschitzWith.of_dist_le_mul fun k k' => ?_) fun k => ?_)
      · rw [dist_eq_norm, dist_eq_norm]
        exact hL _ _ _ _ _ (hF k z) (hF k' z) _ ⟨LowerKernel.len_anti hr (hproj s).2, (hs1 s).2⟩
      · exact continuous_solution hε.le hε1 hg hR (hF k) (hs1 s)
  have hU' : Measurable (Function.uncurry fun (s : ℝ) (p : B.Fld × WienerPath (TorusSite B.N)) => U s p.swap) := hU.comp (measurable_fst.prodMk (measurable_swap.comp measurable_snd))
  refine ⟨fun k x => ∫ z, total B (fun s => U s (z, k)) x ∂wienerMeasure (TorusSite B.N), measurable_pi_iff.2 fun x => ?_, fun k Ω _ P φ H hch x => ?_⟩
  · exact ((measurable_total hε hε1 hr hg hU' x).stronglyMeasurable.integral_prod_right' (ν := wienerMeasure (TorusSite B.N))).measurable
  · obtain ⟨Z, hZ, hZl, hZe⟩ := ae_solution hε.le hε1 hg hR (hF k) hch
    have h1 : Measurable fun z => total B (fun s => U s (z, k)) x := (measurable_total hε hε1 hr hg hU x).comp measurable_prodMk_right
    change _ = ∫ z, total B (fun s => U s (z, k)) x ∂wienerMeasure (TorusSite B.N)
    rw [← hZl, integral_map hZ h1.aestronglyMeasurable]
    refine integral_congr_ae (hZe.mono fun ω hω => total_congr hε (fun s hs => ?_) x)
    change H (B.len s) ω = F k (Z ω) (B.len (projIcc 0 B.last hl s))
    rw [projIcc_of_mem hl hs]
    exact hω _ ⟨B.len_pos hr s, LowerKernel.len_anti hr hs.1⟩

/-! ### The chain without cutoff -/

/-- A chain with the base `(r_0,k)` starts at `k`. -/
private theorem ae_start {k : B.Fld} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {φ : Ω → B.Fld} {H : ℝ → Ω → B.Fld} (hch : B.IsChainFrom 0 k φ H P) : ∀ᵐ ω ∂P, B.path H ω 0 = k := by
  obtain ⟨hm, hlaw⟩ := LowerFree.map_path hε hε1 hg hr hch le_rfl
  rw [LowerBlock.stepLaw, ObsLaws.obsLaw_self hg.1 (B.len_pos hr 0) k] at hlaw
  have h2 : ∀ᵐ z ∂P.map (H (B.len 0)), z = k := by rw [hlaw, ae_dirac_iff (measurableSet_eq)]
  exact ae_of_ae_map hm.aemeasurable h2

/-- **The mean given `h_0`** (line 9072). -/
theorem disintegrate {J : B.Fld → B.Fld} (hJm : Measurable J)
    (hJ : ∀ (k : B.Fld) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (φ : Ω → B.Fld) (H : ℝ → Ω → B.Fld), B.IsChainFrom 0 k φ H P → ∀ x, ∫ ω, total B (B.path H ω) x ∂P = J k x)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {φ : Ω → B.Fld} {H : ℝ → Ω → B.Fld} (hch : B.IsChain φ H P) {c : B.Fld → B.Fld} (hc : Measurable c) {D : ℝ} {m : ℕ} (hD : 0 ≤ D)
    (hcb : ∀ k x, |c k x| ≤ D * (1 + ‖k‖) ^ m) :
    Integrable (fun ω => ∑ x, c (B.path H ω 0) x * total B (B.path H ω) x) P ∧ Integrable (fun k => ∑ x, c k x * J k x) (B.obsLaw 0) ∧
      ∫ ω, ∑ x, c (B.path H ω 0) x * total B (B.path H ω) x ∂P = ∫ k, ∑ x, c k x * J k x ∂B.obsLaw 0 := by
  have hP : IsProbabilityMeasure P := hch.isProbabilityMeasure
  have hl := LowerIdentity.last_nonneg (B := B) hε
  have h00 : (0 : ℝ) ∈ Icc 0 B.last := ⟨le_rfl, hl⟩
  have hR := B.len_pos hr 0
  obtain ⟨L, V, hd⟩ := LowerIdentity.exists_pathData hε hε1 hg hr hch
  let Φ : B.Fld × (Ioc (0 : ℝ) (B.len 0) → B.Fld) → ℝ := fun z => ∑ x, c (readPath hr 0 z.2) x * total B (fun s => readPath hr s z.2) x
  have hΦ : Measurable Φ := by
    have h1 : Measurable (Function.uncurry fun (s : ℝ) (z : B.Fld × (Ioc (0 : ℝ) (B.len 0) → B.Fld)) => readPath hr s z.2) :=
      (measurable_readPath hr).comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
    exact Finset.measurable_sum _ fun x _ => ((measurable_pi_apply x).comp (hc.comp (h1.comp measurable_prodMk_left))).mul (measurable_total hε hε1 hr hg h1 x)
  -- the version is the function
  have key {Ω' : Type} {H' : ℝ → Ω' → B.Fld} {ω : Ω'} {f : B.Fld} (hω : ContinuousOn (B.path H' ω) (Icc 0 B.last)) :
      Φ (f, obsPath H' (Ioc 0 (B.len 0)) ω) = ∑ x, c (B.path H' ω 0) x * total B (B.path H' ω) x := by
    refine Finset.sum_congr rfl fun x _ => ?_
    change c (readPath hr 0 (obsPath H' (Ioc 0 (B.len 0)) ω)) x * total B (fun s => readPath hr s (obsPath H' (Ioc 0 (B.len 0)) ω)) x = _
    rw [readPath_eq hr hω h00, total_congr hε (fun s hs => readPath_eq hr hω hs) x]
  have hpath : ∀ᵐ ω ∂P, ∀ s ∈ Icc 0 B.last, LowerIdentity.evalAt B s (L (H (B.len B.last) ω) + V ω) = B.path H ω s := hd.path.mono fun ω hω s hs => hω s ⟨by linarith [hs.1], hs.2⟩
  have hcont : ∀ᵐ ω ∂P, ContinuousOn (B.path H ω) (Icc 0 B.last) := hpath.mono fun ω hω =>
    ((LowerIdentity.continuous_evalAt.comp (continuous_id.prodMk (continuous_const (y := L (H (B.len B.last) ω) + V ω)))).continuousOn).congr fun s hs => (hω s hs).symm
  have e1 : (fun ω => Φ (φ ω, obsPath H (Ioc 0 (B.len 0)) ω)) =ᵐ[P] fun ω => ∑ x, c (B.path H ω 0) x * total B (B.path H ω) x := hcont.mono fun ω hω => key hω
  -- integrability
  have hi : Integrable (fun ω => Φ (φ ω, obsPath H (Ioc 0 (B.len 0)) ω)) P := by
    choose C hC hCb using fun x => exists_rate_bound hε hε1 hr hg x
    have hS : 0 ≤ ∑ x, C x := Finset.sum_nonneg fun x _ => hC x
    have h1 := hd.integrable (Ψ := fun q => D * (∑ x, C x) * B.last * (1 + ‖q‖) ^ (m + 2)) (by fun_prop) (C := D * (∑ x, C x) * B.last) (m := m + 2)
      fun q => (abs_of_nonneg (by positivity)).le
    refine h1.mono' (hΦ.comp (hch.measurable_field.prodMk (measurable_obsPath hch le_top))).aestronglyMeasurable ?_
    filter_upwards [e1, hpath] with ω h2 h3
    rw [h2]
    set a := ‖L (H (B.len B.last) ω) + V ω‖ with ha
    have ha0 : 0 ≤ a := norm_nonneg _
    have h4 (s : ℝ) (hs : s ∈ Icc 0 B.last) : ‖B.path H ω s‖ ≤ a := by
      rw [← h3 s hs, LowerIdentity.evalAt_apply]
      exact ContinuousMap.norm_coe_le_norm _ _
    have h5 (x : TorusSite B.N) : |total B (B.path H ω) x| ≤ C x * (1 + a) ^ 2 * B.last := by
      have h6 : ‖∫ t in (0 : ℝ)..B.last, rate B t (B.path H ω) x‖ ≤ C x * (1 + a) ^ 2 * |B.last - 0| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
        rw [uIoc_of_le hl] at ht
        have ht' := Ioc_subset_Icc_self ht
        exact (hCb x t ht' _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (by linarith [h4 t ht']) 2) (hC x))
      rwa [sub_zero, abs_of_nonneg hl] at h6
    calc _ ≤ ∑ x, D * (1 + a) ^ m * (C x * (1 + a) ^ 2 * B.last) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
          rw [abs_mul]
          refine mul_le_mul ((hcb _ x).trans ?_) (h5 x) (abs_nonneg _) (by positivity)
          have := h4 0 h00
          gcongr
      _ = _ := by
          rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
          exact Finset.sum_congr rfl fun x _ => by ring
  -- the conditional mean
  have h := (chainDisintegration B.N B.ε B.g B.lam ⊤ 0 hε.le hε1 hg (LowerIdentity.isChainBase_top B.N) Ω P φ H hch (B.len 0) ⟨hR, le_top⟩).2
    Φ (fun k => ∑ x, c k x * J k x) hΦ hi fun k Ω' _ P' φ' H' hch' => ?_
  · have hm : Measurable fun k => ∑ x, c k x * J k x := Finset.measurable_sum _ fun x _ => ((measurable_pi_apply x).comp hc).mul ((measurable_pi_apply x).comp hJm)
    have h0m := hch.measurable_obs (B.len 0) ⟨hR, le_top⟩
    have hle : obsSigma H (coarseLengths (B.len 0) ⊤) ≤ (inferInstance : MeasurableSpace Ω) :=
      (Measurable.of_eval fun s => hch.measurable_obs s ⟨hR.trans_le s.2.1, le_top⟩ : Measurable (obsPath H (coarseLengths (B.len 0) ⊤))).comap_le
    have h1 : Integrable (fun ω => ∑ x, c (H (B.len 0) ω) x * J (H (B.len 0) ω) x) P := integrable_condExp.congr h
    rw [← LowerIdentity.map_obs hε hε1 hg hr hch 0]
    refine ⟨hi.congr e1, (integrable_map_measure hm.aestronglyMeasurable h0m.aemeasurable).2 h1, ?_⟩
    rw [integral_map h0m.aemeasurable hm.aestronglyMeasurable, ← integral_congr_ae e1, ← integral_condExp hle]
    exact integral_congr_ae h
  · obtain ⟨_, -, hrep⟩ := LowerFree.exists_representation hε hε1 hg hr hch'
    have h1 : (fun ω => Φ (φ' ω, obsPath H' (Ioc 0 (B.len 0)) ω)) =ᵐ[P'] fun ω => ∑ x, c k x * total B (B.path H' ω) x := by
      filter_upwards [hrep, ae_start hε hε1 hr hg hch'] with ω h2 h3
      rw [key (h2.1.mono Icc_subset_Ici_self), h3]
    rw [integral_congr_ae h1, integral_finsetSum _ fun x _ => ((chain_total hε hε1 hr hg hch' x).2.2.1).const_mul _]
    exact Finset.sum_congr rfl fun x _ => by rw [integral_const_mul, hJ k Ω' P' φ' H' hch' x]

end Phi44Eps.Proofs.LowerReduction
