module

public import Phi44Eps.Defs.S20.Trial
import Phi44Eps.Proofs.S15.Fluctuations.Size
import Phi44Eps.Proofs.S20.Chain.Coarse
import Phi44Eps.Proofs.S20.Chain.Disintegration
import Phi44Eps.Proofs.S20.Identity.Cond
import Phi44Eps.Proofs.S20.Identity.Decomp
import Phi44Eps.Proofs.S20.Identity.PsiBar
import Phi44Eps.Proofs.S20.Kernels.Levels
import Phi44Eps.Proofs.S20.Weights.Means

/-!
# Conditional means of functions of the observations of a block

Paper `paper/phi44eps.tex`, lines 8681 and 8714–8721. For `s ≤ t` the function `back s t f` gives the mean of `f(h_s)` given all `h_u` with `u ≥ t` (`condExp_fine`) and given `h_t` (`condExp_obs`). For `s ≤ t ≤ u` the mean of `a(h_s) b(h_t)` given
`h_u` is `back t u (back s t a · b)` (`condExp_two`). For `0 ≤ t ≤ K-1` the mean of `u_t(x)³` given `h_0` is its integral over `stepLaw 0 t` (`condExp_cube`), and so `ψ̄` is the mean of `ψ` (`condExp_psi`).
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.LowerIdentity

variable {B : LowerBlock} (hε : 0 < B.ε) (hε1 : B.ε ≤ 1 / 5) (hg : IsFerroParam B.g (-B.lam)) (hr : 0 < B.r₀) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {φ : Ω → B.Fld} {H : ℝ → Ω → B.Fld}
  (hch : B.IsChain φ H P)

omit [MeasurableSpace Ω] in
private theorem measurable_eval {R u : ℝ} (hu : u ∈ Ioc 0 R) : Measurable[MeasurableSpace.comap (obsPath H (Ioc 0 R)) inferInstance] (H u) :=
  ((measurable_pi_apply (⟨u, hu⟩ : Ioc 0 R)).comp (comap_measurable (obsPath H (Ioc 0 R))) : _)

omit [MeasurableSpace Ω] in
private theorem fine_le_pair (R : ℝ) : MeasurableSpace.comap (obsPath H (Ioc 0 R)) inferInstance ≤ MeasurableSpace.comap (fun ω => (φ ω, obsPath H (Ioc 0 R) ω)) inferInstance :=
  (measurable_snd.comp (comap_measurable fun ω => (φ ω, obsPath H (Ioc 0 R) ω)) : Measurable[MeasurableSpace.comap (fun ω => (φ ω, obsPath H (Ioc 0 R) ω)) inferInstance]
    (obsPath H (Ioc 0 R))).comap_le

omit [MeasurableSpace Ω] in
include hr in
/-- `h_u` is a function of the observations at the levels `≥ t`, for `u ≥ t`. -/
theorem obs_le_fine {t u : ℝ} (htu : t ≤ u) : MeasurableSpace.comap (H (B.len u)) inferInstance ≤ MeasurableSpace.comap (obsPath H (Ioc 0 (B.len t))) inferInstance :=
  (measurable_eval ⟨B.len_pos hr u, LowerKernel.len_anti hr htu⟩).comap_le

include hch in
theorem fine_le (t : ℝ) : MeasurableSpace.comap (obsPath H (Ioc 0 (B.len t))) inferInstance ≤ (inferInstance : MeasurableSpace Ω) :=
  (Measurable.of_eval fun s => hch.measurable_obs s ⟨s.2.1, le_top⟩ : Measurable (obsPath H (Ioc 0 (B.len t)))).comap_le

include hch in
private theorem pair_le (t : ℝ) : MeasurableSpace.comap (fun ω => (φ ω, obsPath H (Ioc 0 (B.len t)) ω)) inferInstance ≤ (inferInstance : MeasurableSpace Ω) :=
  (hch.measurable_field.prodMk (Measurable.of_eval fun s => hch.measurable_obs s ⟨s.2.1, le_top⟩ : Measurable (obsPath H (Ioc 0 (B.len t))))).comap_le

include hε hε1 hg hr hch

private theorem condExp_pair {s t : ℝ} (hst : s ≤ t) {f : B.Fld → ℝ} (hf : Measurable f) (hi : Integrable (fun ω => f (H (B.len s) ω)) P) :
    P[fun ω => f (H (B.len s) ω) | MeasurableSpace.comap (fun ω => (φ ω, obsPath H (Ioc 0 (B.len t)) ω)) inferInstance] =ᵐ[P] fun ω => B.back s t f (H (B.len t) ω) :=
  (coarseMeanGivenFine B.N B.ε B.g B.lam hε.le hε1 hg Ω P φ H hch _ _ (B.len_pos hr t) (LowerKernel.len_anti hr hst)).2.2 f hf hi

/-- The mean of `f(h_s)` given all `h_u` with `u ≥ t`. -/
theorem condExp_fine {s t : ℝ} (hst : s ≤ t) {f : B.Fld → ℝ} (hf : Measurable f) (hi : Integrable (fun ω => f (H (B.len s) ω)) P) :
    P[fun ω => f (H (B.len s) ω) | MeasurableSpace.comap (obsPath H (Ioc 0 (B.len t))) inferInstance] =ᵐ[P] fun ω => B.back s t f (H (B.len t) ω) := by
  have hP := hch.isProbabilityMeasure
  refine condExp_down (fine_le_pair (φ := φ) (B.len t)) (pair_le hch t) (condExp_pair hε hε1 hg hr hch hst hf hi) ?_
  exact ((MovingWeights.measurable_back s t hf).comp (measurable_eval ⟨B.len_pos hr t, le_rfl⟩)).stronglyMeasurable

/-- The mean of `f(h_s)` given `h_t`. -/
theorem condExp_obs {s t : ℝ} (hst : s ≤ t) {f : B.Fld → ℝ} (hf : Measurable f) (hi : Integrable (fun ω => f (H (B.len s) ω)) P) :
    P[fun ω => f (H (B.len s) ω) | MeasurableSpace.comap (H (B.len t)) inferInstance] =ᵐ[P] fun ω => B.back s t f (H (B.len t) ω) := by
  have hP := hch.isProbabilityMeasure
  refine condExp_down (obs_le_fine hr le_rfl) (fine_le hch t) (condExp_fine hε hε1 hg hr hch hst hf hi) ?_
  exact ((MovingWeights.measurable_back s t hf).comp (comap_measurable (H (B.len t)))).stronglyMeasurable

/-- The mean of `a(h_s) b(h_t)` given `h_u`, for `s ≤ t ≤ u`. -/
theorem condExp_two {s t u : ℝ} (hst : s ≤ t) (htu : t ≤ u) {a b : B.Fld → ℝ} (ha : Measurable a) (hb : Measurable b) (hia : Integrable (fun ω => a (H (B.len s) ω)) P)
    (hi : Integrable (fun ω => a (H (B.len s) ω) * b (H (B.len t) ω)) P) :
    P[fun ω => a (H (B.len s) ω) * b (H (B.len t) ω) | MeasurableSpace.comap (H (B.len u)) inferInstance] =ᵐ[P] fun ω => B.back t u (fun k => B.back s t a k * b k) (H (B.len u) ω) := by
  have hP := hch.isProbabilityMeasure
  have h1 : P[fun ω => a (H (B.len s) ω) * b (H (B.len t) ω) | MeasurableSpace.comap (obsPath H (Ioc 0 (B.len t))) inferInstance] =ᵐ[P]
      fun ω => B.back s t a (H (B.len t) ω) * b (H (B.len t) ω) := by
    refine (condExp_mul_of_stronglyMeasurable_right (hb.comp (measurable_eval ⟨B.len_pos hr t, le_rfl⟩)).stronglyMeasurable hi hia).trans ?_
    filter_upwards [condExp_fine hε hε1 hg hr hch hst ha hia] with ω hω
    rw [Pi.mul_apply, hω]
    rfl
  refine (condExp_tower (obs_le_fine hr htu) (fine_le hch t) h1).trans ?_
  exact condExp_obs hε hε1 hg hr hch htu (f := fun k => B.back s t a k * b k) ((MovingWeights.measurable_back s t ha).mul hb) (integrable_condExp.congr h1)

/-- The mean of `σ_t u_t(x)³` given `h_0`, for `0 ≤ t`. -/
theorem condExp_cube {t : ℝ} (ht : 0 ≤ t) (x : TorusSite B.N) (hi : Integrable (fun ω => B.σ t * B.u t (H (B.len t) ω) x ^ 3) P)
    (hm : Measurable fun k : B.Fld => ∫ k', B.u t k' x ^ 3 ∂B.stepLaw 0 t k) (hu : Measurable fun k : B.Fld => B.u t k x) :
    P[fun ω => B.σ t * B.u t (H (B.len t) ω) x ^ 3 | MeasurableSpace.comap (H (B.len 0)) inferInstance] =ᵐ[P] fun ω => B.σ t * ∫ k', B.u t k' x ^ 3 ∂B.stepLaw 0 t (H (B.len 0) ω) := by
  have hP := hch.isProbabilityMeasure
  have h0 := B.len_pos hr 0
  have hmem : B.len t ∈ Ioc 0 (B.len 0) := ⟨B.len_pos hr t, LowerKernel.len_anti hr ht⟩
  have hΦ : Measurable fun p : TorusField B.N × (Ioc 0 (B.len 0) → TorusField B.N) => B.σ t * B.u t (p.2 ⟨B.len t, hmem⟩) x ^ 3 :=
    ((hu.comp ((measurable_pi_apply (⟨B.len t, hmem⟩ : Ioc 0 (B.len 0))).comp measurable_snd)).pow_const 3).const_mul _
  have h := (chainDisintegration B.N B.ε B.g B.lam ⊤ 0 hε.le hε1 hg (isChainBase_top B.N) Ω P φ H hch (B.len 0) ⟨h0, le_top⟩).2
    (fun p => B.σ t * B.u t (p.2 ⟨B.len t, hmem⟩) x ^ 3) (fun k => B.σ t * ∫ k', B.u t k' x ^ 3 ∂B.stepLaw 0 t k)
    hΦ hi fun k Ω' _ P' φ' H' hch' => ?_
  · have hle : MeasurableSpace.comap (H (B.len 0)) inferInstance ≤ obsSigma H (coarseLengths (B.len 0) ⊤) :=
      ((measurable_pi_apply (⟨B.len 0, le_rfl, le_top⟩ : coarseLengths (B.len 0) ⊤)).comp (comap_measurable (obsPath H (coarseLengths (B.len 0) ⊤))) :
        Measurable[MeasurableSpace.comap (obsPath H (coarseLengths (B.len 0) ⊤)) inferInstance] (H (B.len 0))).comap_le
    have hle' : obsSigma H (coarseLengths (B.len 0) ⊤) ≤ (inferInstance : MeasurableSpace Ω) :=
      (Measurable.of_eval fun s => hch.measurable_obs s ⟨h0.trans_le s.2.1, le_top⟩ : Measurable (obsPath H (coarseLengths (B.len 0) ⊤))).comap_le
    exact condExp_down hle hle' h ((hm.const_mul _).comp (comap_measurable (H (B.len 0)))).stronglyMeasurable
  · have hb : IsChainBase (ENNReal.ofReal (B.len 0)) k := ⟨ENNReal.ofReal_pos.2 h0, fun h => absurd h ENNReal.ofReal_ne_top⟩
    have hl : B.len t ∈ chainLengths (ENNReal.ofReal (B.len 0)) := ⟨hmem.1, ENNReal.ofReal_le_ofReal hmem.2⟩
    rw [LowerBlock.stepLaw, ← Fluctuations.chain_map_obs hε.le hε1 hg hb hch' hl, integral_map (hch'.measurable_obs _ hl).aemeasurable (hu.pow_const 3).aestronglyMeasurable,
      ← integral_const_mul]
    rfl

/-- `ψ̄(x)` is the mean of `ψ(x)` given `h_0` (line 8719). -/
theorem condExp_psi (x : TorusSite B.N) : Integrable (fun ω => B.psi (B.path H ω) x) P ∧
    P[fun ω => B.psi (B.path H ω) x | MeasurableSpace.comap (H (B.len 0)) inferInstance] =ᵐ[P] fun ω => B.psiBar (H (B.len 0) ω) x := by
  have hP := hch.isProbabilityMeasure
  have hl := last_nonneg (B := B) hε
  obtain ⟨L, V, hd⟩ := exists_pathData hε hε1 hg hr hch
  obtain ⟨K, hK, hu⟩ := exists_u_bound hε hε1 hr 0 B.last x
  have hσ := continuous_sigma (B := B) hε hr
  obtain ⟨S, hS⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := B.last)).exists_bound_of_continuousOn hσ.continuousOn
  have hS0 : 0 ≤ S := (norm_nonneg _).trans (hS 0 ⟨le_rfl, hl⟩)
  obtain ⟨y, hy, hye⟩ := exists_measurable_cube hε hε1 hg hr x
  set Q : Ω → C(unitInterval, TorusSite B.N → ℝ) := fun ω => L (H (B.len B.last) ω) + V ω with hQ
  have hQm : Measurable Q := hd.measurable_sum
  have hG : Continuous fun p : ℝ × C(unitInterval, TorusSite B.N → ℝ) => B.σ p.1 * B.u p.1 (evalAt B p.1 p.2) x ^ 3 :=
    (hσ.comp continuous_fst).mul (((continuous_u hε hε1 hr x).comp (continuous_fst.prodMk continuous_evalAt)).pow 3)
  have hZ : Integrable (fun ω => S * K ^ 3 * ‖Q ω‖ ^ 3) P :=
    hd.integrable (Ψ := fun q => S * K ^ 3 * ‖q‖ ^ 3) (by fun_prop : Continuous fun q : C(unitInterval, TorusSite B.N → ℝ) => S * K ^ 3 * ‖q‖ ^ 3).measurable (C := S * K ^ 3) (m := 3) fun q => by
      rw [abs_of_nonneg (by positivity)]
      gcongr
      linarith
  have hb (t : ℝ) (ht : t ∈ Ioc 0 B.last) (ω : Ω) : |B.σ t * B.u t (evalAt B t (Q ω)) x ^ 3| ≤ S * K ^ 3 * ‖Q ω‖ ^ 3 := by
    have ht' := Ioc_subset_Icc_self ht
    rw [abs_mul, abs_pow, mul_assoc, ← mul_pow]
    refine mul_le_mul (hS t ht') (pow_le_pow_left₀ (abs_nonneg _) ((hu t ht' _).trans (mul_le_mul_of_nonneg_left ?_ hK)) 3) (by positivity) hS0
    rw [evalAt_apply]
    exact (Q ω).norm_coe_le_norm _
  have he : (fun ω => ∫ t in (0 : ℝ)..B.last, B.σ t * B.u t (evalAt B t (Q ω)) x ^ 3) =ᵐ[P] fun ω => ∫ t in (0 : ℝ)..B.last, B.σ t * B.u t (B.path H ω t) x ^ 3 := by
    filter_upwards [hd.path] with ω hω
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hl] at ht
    beta_reduce
    rw [hω t ⟨by linarith [ht.1], ht.2⟩]
  have hce (t : ℝ) (ht : t ∈ Ioc 0 B.last) : P[fun ω => B.σ t * B.u t (evalAt B t (Q ω)) x ^ 3 | MeasurableSpace.comap (H (B.len 0)) inferInstance] =ᵐ[P] fun ω => B.σ t * y t (H (B.len 0) ω) := by
    have ht' := Ioc_subset_Icc_self ht
    have h3 : (fun ω => B.σ t * B.u t (evalAt B t (Q ω)) x ^ 3) =ᵐ[P] fun ω => B.σ t * B.u t (H (B.len t) ω) x ^ 3 := by
      filter_upwards [hd.path] with ω hω
      rw [hω t ⟨by linarith [ht.1], ht.2⟩]
      rfl
    have h4 : (fun k => y t k) = fun k => ∫ k', B.u t k' x ^ 3 ∂B.stepLaw 0 t k := funext fun k => hye t ht' k
    have hi : Integrable (fun ω => B.σ t * B.u t (evalAt B t (Q ω)) x ^ 3) P := hZ.mono' ((hG.measurable.comp measurable_prodMk_left).comp hQm).aestronglyMeasurable (.of_forall fun ω => hb t ht ω)
    refine (condExp_congr_ae h3).trans ((condExp_cube hε hε1 hg hr hch ht.1.le x (hi.congr h3) (h4 ▸ hy.comp measurable_prodMk_left)
      ((continuous_u hε hε1 hr x).comp (continuous_const.prodMk continuous_id)).measurable).trans (.of_forall fun ω => ?_))
    beta_reduce
    rw [hye t ht']
  obtain ⟨h1, h2⟩ := condExp_intervalIntegral (P := P) (W := H (B.len 0)) (hd.obs_meas 0) hl (X := fun t ω => B.σ t * B.u t (evalAt B t (Q ω)) x ^ 3)
    (hG.measurable.comp (measurable_fst.prodMk (hQm.comp measurable_snd))) (y := fun t k => B.σ t * y t k) ((hσ.measurable.comp measurable_fst).mul hy) hZ hb hce
  refine ⟨(h1.congr he).const_mul _, ?_⟩
  refine (condExp_congr_ae (g := (-(1 / 3) : ℝ) • fun ω => ∫ t in (0 : ℝ)..B.last, B.σ t * B.u t (evalAt B t (Q ω)) x ^ 3) ?_).trans ((condExp_smul _ _ _).trans ?_)
  · filter_upwards [he] with ω hω
    rw [Pi.smul_apply, hω]
    rfl
  · filter_upwards [h2] with ω hω
    rw [Pi.smul_apply, hω, LowerBlock.psiBar, smul_eq_mul]
    congr 1
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hl] at ht
    rw [hye t ht]

end Phi44Eps.Proofs.LowerIdentity
