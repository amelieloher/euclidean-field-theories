module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.Sequences

/-!
# Compactness for the analytic functions in Lemma 13.8

Cauchy's estimate on complex lines gives local equicontinuity, and
Arzelà–Ascoli yields a subsequence converging locally uniformly.
-/

public section

open Set Filter Metric MeasureTheory
open scoped Topology NNReal

namespace Phi44.Proofs

private theorem norm_deriv_le_of_closedBall
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (f : ℂ → F) {r : ℝ≥0} (hr : 0 < r) {B : ℝ}
    (hf : DifferentiableOn ℂ f (closedBall 0 r))
    (hB : ∀ z ∈ closedBall 0 r, ‖f z‖ ≤ B) :
    ‖deriv f 0‖ ≤ B / r := by
  have hr' : 0 < (r : ℝ) := hr
  have hπ : 0 < 2 * Real.pi := by positivity
  have hcircle : ∀ θ, circleMap 0 r θ ∈ closedBall 0 r :=
    fun θ => sphere_subset_closedBall (circleMap_mem_sphere _ hr'.le θ)
  have hc : Continuous (fun θ => ‖f (circleMap 0 r θ)‖) :=
    (hf.continuousOn.comp_continuous (continuous_circleMap _ _) hcircle).norm
  have hint : (∫ θ : ℝ in 0..2 * Real.pi, ‖f (circleMap 0 r θ)‖) ≤ 2 * Real.pi * B := by
    simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] using
      intervalIntegral.integral_mono_on hπ.le (hc.intervalIntegrable (μ := volume) _ _)
        (intervalIntegrable_const (c := B)) (fun θ _ => hB _ (hcircle θ))
  rw [(hf.hasFPowerSeriesOnBall hr).hasFPowerSeriesAt.deriv]
  calc
    ‖cauchyPowerSeries f 0 r 1 (fun _ => 1)‖ ≤
        ‖cauchyPowerSeries f 0 r 1‖ := by
      simpa only [norm_one, Finset.prod_const_one, mul_one] using
        (cauchyPowerSeries f 0 r 1).le_opNorm (fun _ => 1)
    _ ≤ ((2 * Real.pi)⁻¹ * (∫ θ : ℝ in 0..2 * Real.pi, ‖f (circleMap 0 r θ)‖)) *
          |(r : ℝ)|⁻¹ ^ 1 := norm_cauchyPowerSeries_le _ _ _ _
    _ ≤ B / r := by
      rw [abs_of_pos hr', pow_one, div_eq_mul_inv]
      apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr hr'.le)
      exact (inv_mul_le_iff₀ hπ).mpr (by simpa only [mul_comm B] using hint)

/-- Cauchy's derivative estimate on a ball in a complex normed space, obtained
by restricting to one complex line at a time. -/
theorem norm_fderiv_le_of_complex_closedBall
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (f : E → F) (x : E) {r : ℝ≥0} (hr : 0 < r) {B : ℝ}
    (hf : ∀ z ∈ closedBall x r, DifferentiableAt ℂ f z)
    (hB : ∀ z ∈ closedBall x r, ‖f z‖ ≤ B) :
    ‖fderiv ℂ f x‖ ≤ B / r := by
  have hx : x ∈ closedBall x r := mem_closedBall_self r.coe_nonneg
  have hnonneg : 0 ≤ B := (norm_nonneg _).trans (hB _ hx)
  apply ContinuousLinearMap.opNorm_le_bound _ (div_nonneg hnonneg r.coe_nonneg)
  intro v
  by_cases hv : v = 0
  · simp [hv]
  let w := ((‖v‖⁻¹ : ℝ) : ℂ) • v
  have hv' : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hw : ‖w‖ = 1 := by
    dsimp [w]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hv'.le),
      inv_mul_cancel₀ hv'.ne']
  have hvw : (‖v‖ : ℂ) • w = v := by
    dsimp [w]
    rw [smul_smul, mul_inv_cancel₀ hv'.ne', one_smul]
  let l := ContinuousLinearMap.toSpanSingleton ℂ w
  let G (t : ℂ) := f (x + l t)
  have hline (z : ℂ) (hz : z ∈ closedBall 0 r) : x + l z ∈ closedBall x r := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    change ‖z • w‖ ≤ r
    rw [norm_smul, hw, mul_one]
    simpa [Metric.mem_closedBall, dist_zero_right] using hz
  have hdiff : DifferentiableOn ℂ G (closedBall 0 r) := by
    intro z hz
    exact ((hf _ (hline z hz)).comp z
      (show DifferentiableAt ℂ (fun t => x + l t) z by fun_prop)).differentiableWithinAt
  have hG := norm_deriv_le_of_closedBall G hr hdiff fun z hz => hB _ (hline z hz)
  have hderiv : deriv G 0 = fderiv ℂ f x w := by
    have hfx : HasFDerivAt f (fderiv ℂ f x) (x + l 0) := by simpa using (hf x hx).hasFDerivAt
    have hder := hfx.comp_hasDerivAt 0
      ((l.hasFDerivAt.hasDerivAt).const_add x)
    simpa [G, l, Function.comp_def] using hder.deriv
  rw [hderiv] at hG
  calc
    ‖fderiv ℂ f x v‖ = ‖v‖ * ‖fderiv ℂ f x w‖ := by
      calc
        _ = ‖fderiv ℂ f x ((‖v‖ : ℂ) • w)‖ := congrArg (fun y => ‖fderiv ℂ f x y‖) hvw.symm
        _ = _ := by rw [map_smul, norm_smul, Complex.norm_real, norm_norm]
    _ ≤ (B / r) * ‖v‖ := (mul_le_mul_of_nonneg_left hG (norm_nonneg _)).trans_eq (mul_comm _ _)

private theorem equicontinuous_restrict_of_analytic_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {U : Set E} (hU : IsOpen U)
    (f : ℕ → E → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ n, AnalyticOnNhd ℂ (f n) U) (hb : ∀ n x, x ∈ U → ‖f n x‖ ≤ B) :
    Equicontinuous (fun n (x : U) => f n x) := by
  intro x
  rw [Metric.equicontinuousAt_iff]
  obtain ⟨d, hd, hdU⟩ := Metric.isOpen_iff.mp hU x x.property
  let r : ℝ≥0 := ⟨d / 2, by positivity⟩
  have hr : 0 < r := by change 0 < d / 2; positivity
  have hr' : 0 < (r : ℝ) := hr
  have hrU : ball (x : E) r ⊆ U :=
    (ball_subset_ball (show (r : ℝ) ≤ d by change d / 2 ≤ d; linarith)).trans hdU
  have hclosed (y : E) (hy : y ∈ ball (x : E) r) : closedBall y r ⊆ U := by
    apply (closedBall_subset_ball' ?_).trans hdU
    have hy' : dist y x < d / 2 := Metric.mem_ball.mp hy
    change d / 2 + dist y x < d
    linarith
  have hder n (y : E) (hy : y ∈ ball (x : E) r) : ‖fderiv ℂ (f n) y‖ ≤ B / r :=
    norm_fderiv_le_of_complex_closedBall (f n) y hr
      (fun z hz => (hf n z (hclosed y hy hz)).differentiableAt)
      (fun z hz => hb n z (hclosed y hy hz))
  intro ε hε
  let C := B / (r : ℝ) + 1
  have hC : 0 < C := add_pos_of_nonneg_of_pos (div_nonneg hB hr'.le) zero_lt_one
  refine ⟨min r (ε / C), lt_min hr' (div_pos hε hC), ?_⟩
  intro y hy n
  have hy' : (y : E) ∈ ball (x : E) r := (lt_min_iff.mp hy).1
  have hdist : dist (y : E) x < ε / C := (lt_min_iff.mp hy).2
  have hmean := (convex_ball (x : E) (r : ℝ)).norm_image_sub_le_of_norm_fderiv_le
    (𝕜 := ℂ) (fun z hz => (hf n z (hrU hz)).differentiableAt) (hder n) (mem_ball_self hr') hy'
  rw [dist_comm, dist_eq_norm]
  calc
    _ ≤ (B / (r : ℝ)) * dist (y : E) x := by simpa only [dist_eq_norm] using hmean
    _ ≤ C * dist (y : E) x := by
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) dist_nonneg
    _ < ε := by linarith [(lt_div_iff₀ hC).mp hdist]

/-- A uniformly bounded sequence analytic on an open subset of a proper
complex normed space has a subsequence converging locally uniformly there. -/
theorem exists_tendstoLocallyUniformlyOn_subseq_of_analytic_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [ProperSpace E]
    [SecondCountableTopology E] {U : Set E} (hU : IsOpen U)
    (f : ℕ → E → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ n, AnalyticOnNhd ℂ (f n) U) (hb : ∀ n x, x ∈ U → ‖f n x‖ ≤ B) :
    ∃ (g : E → ℂ) (φ : ℕ → ℕ), StrictMono φ ∧
      TendstoLocallyUniformlyOn (fun n => f (φ n)) g atTop U ∧ ∀ x ∈ U, ‖g x‖ ≤ B := by
  classical
  have : LocallyCompactSpace U := hU.locallyCompactSpace
  have : T2Space (UniformOnFun U ℂ {K | IsCompact K}) :=
    UniformOnFun.t2Space_of_covering (Set.eq_univ_iff_forall.mpr fun x =>
      Set.mem_sUnion_of_mem (Set.mem_singleton x) isCompact_singleton)
  let F (n : ℕ) : C(U, ℂ) :=
    ⟨fun x => f n x, (hf n).continuousOn.domRestrict⟩
  have heq := equicontinuous_restrict_of_analytic_bound hU f hB hf hb
  have hcompact : IsCompact (closure (Set.range F)) := by
    apply ArzelaAscoli.isCompact_closure_of_isClosedEmbedding
      (𝔖 := {K : Set U | IsCompact K}) (F := fun u : C(U, ℂ) => (u : U → ℂ))
    · exact fun _ hK => hK
    · exact ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isClosedEmbedding
    · intro K _
      have hh : Equicontinuous (fun i : Set.range F => ((i : C(U, ℂ)) : U → ℂ)) := by
        convert heq.comp (fun i : Set.range F => i.property.choose) using 1
        funext i
        exact congrArg (fun u : C(U, ℂ) => (u : U → ℂ)) i.property.choose_spec.symm
      exact hh.equicontinuousOn K
    · intro K _ x _
      exact ⟨closedBall 0 B, isCompact_closedBall _ _, fun u hu => by
        obtain ⟨n, rfl⟩ := hu
        change dist (f n x) 0 ≤ B
        rw [dist_zero_right]
        exact hb n x x.property⟩
  obtain ⟨G, _, φ, hφ, hlim⟩ := hcompact.tendsto_subseq
    (x := F) (fun n => subset_closure (mem_range_self n))
  let g (x : E) := if hx : x ∈ U then G ⟨x, hx⟩ else 0
  have hg (x : U) : g x = G x := by simp [g, x.property]
  have hloc := ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp hlim
  have hglim : TendstoLocallyUniformlyOn (fun n => f (φ n)) g atTop U := by
    rw [tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe]
    have hfun : g ∘ ((↑) : U → E) = G := funext hg
    rw [hfun]
    exact hloc
  refine ⟨g, φ, hφ, hglim, fun x hx => ?_⟩
  exact le_of_tendsto ((hglim.tendsto_at hx).norm) (Eventually.of_forall fun n => hb (φ n) x hx)

/-- Cauchy's estimate makes differentiation continuous for local uniform
convergence of complex analytic functions. -/
theorem tendstoLocallyUniformlyOn_fderiv_of_complex
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {U : Set E} (hU : IsOpen U) (f : ℕ → E → F) (g : E → F)
    (hf : ∀ n z, z ∈ U → DifferentiableAt ℂ (f n) z)
    (hg : TendstoLocallyUniformlyOn f g atTop U) :
    TendstoLocallyUniformlyOn (fun n => fderiv ℂ (f n)) (fderiv ℂ g) atTop U := by
  have hcauchy (x : E) (hx : x ∈ U) (ε : ℝ) (hε : 0 < ε) :
      ∃ V ∈ 𝓝 x, V ⊆ U ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, ∀ z ∈ V,
        dist (fderiv ℂ (f n) z) (fderiv ℂ (f m) z) ≤ ε := by
    obtain ⟨d, hd, hdU⟩ := Metric.isOpen_iff.mp hU x hx
    let r : ℝ≥0 := ⟨d / 3, by positivity⟩
    have hr : 0 < r := by change 0 < d / 3; positivity
    have hr' : 0 < (r : ℝ) := hr
    have hrd : (r : ℝ) ≤ d := by change d / 3 ≤ d; linarith
    have h2r : 2 * (r : ℝ) < d := by change 2 * (d / 3) < d; linarith
    have hKU : closedBall x (2 * (r : ℝ)) ⊆ U := (closedBall_subset_ball h2r).trans hdU
    have hunif := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
      (isCompact_closedBall x (2 * (r : ℝ)))).mp (hg.mono hKU)
    have hsub {z : E} (hz : z ∈ ball x r) : closedBall z r ⊆ closedBall x (2 * (r : ℝ)) := by
      intro y hy
      exact Metric.mem_closedBall.mpr ((dist_triangle y z x).trans
        (by linarith [Metric.mem_closedBall.mp hy, Metric.mem_ball.mp hz]))
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (Metric.tendstoUniformlyOn_iff.mp hunif (ε * r / 2) (by positivity))
    refine ⟨ball x r, ball_mem_nhds _ hr', (ball_subset_ball hrd).trans hdU, N, ?_⟩
    intro n hn m hm z hz
    have hDz (y : E) (hy : y ∈ closedBall z r) : y ∈ U := hKU (hsub hz hy)
    have hB (y : E) (hy : y ∈ closedBall z r) : ‖f n y - f m y‖ ≤ ε * r := by
      have h₁ := hN n hn y (hsub hz hy)
      have h₂ := hN m hm y (hsub hz hy)
      rw [← dist_eq_norm]
      have htri := dist_triangle (f n y) (g y) (f m y)
      rw [dist_comm (f n y) (g y)] at htri
      linarith
    have h := norm_fderiv_le_of_complex_closedBall (fun y => f n y - f m y) z hr
      (fun y hy => (hf n y (hDz y hy)).sub (hf m y (hDz y hy))) hB
    have hzU := hDz z (mem_closedBall_self hr'.le)
    change ‖fderiv ℂ (f n - f m) z‖ ≤ ε * (r : ℝ) / r at h
    rw [fderiv_sub (hf n z hzU) (hf m z hzU), mul_div_cancel_right₀ _ hr'.ne'] at h
    simpa only [dist_eq_norm] using h
  have hpt (x : U) : ∃ v, Tendsto (fun n => fderiv ℂ (f n) x) atTop (𝓝 v) := by
    apply cauchySeq_tendsto_of_complete
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨V, hV, _, N, hN⟩ := hcauchy x x.property (ε / 2) (half_pos hε)
    exact ⟨N, fun n hn m hm => (hN n hn m hm x (mem_of_mem_nhds hV)).trans_lt (half_lt_self hε)⟩
  classical
  let G (x : E) := if hx : x ∈ U then (hpt ⟨x, hx⟩).choose else 0
  have hG (x : E) (hx : x ∈ U) : Tendsto (fun n => fderiv ℂ (f n) x) atTop (𝓝 (G x)) := by
    simpa only [G, dite_eq_left hx] using (hpt ⟨x, hx⟩).choose_spec
  have hloc : TendstoLocallyUniformlyOn (fun n => fderiv ℂ (f n)) G atTop U := by
    apply Metric.tendstoLocallyUniformlyOn_iff.mpr
    intro ε hε x hx
    obtain ⟨V, hV, hVU, N, hN⟩ := hcauchy x hx (ε / 2) (half_pos hε)
    refine ⟨V, mem_nhdsWithin_of_mem_nhds hV, eventually_atTop.mpr ⟨N, ?_⟩⟩
    intro n hn z hz
    have hd : Tendsto (fun m => dist (fderiv ℂ (f m) z) (fderiv ℂ (f n) z))
        atTop (𝓝 (dist (G z) (fderiv ℂ (f n) z))) :=
      (hG z (hVU hz)).dist tendsto_const_nhds
    exact (le_of_tendsto hd (eventually_atTop.mpr ⟨N, fun m hm => hN m hm n hn z hz⟩)).trans_lt
      (half_lt_self hε)
  apply hloc.congr_right
  intro x hx
  exact (hasFDerivAt_of_tendstoLocallyUniformlyOn hU hloc
    (fun n z hz => (hf n z hz).hasFDerivAt) (fun z hz => hg.tendsto_at hz) hx).fderiv.symm

private theorem tendstoLocallyUniformlyOn_iteratedFDeriv_of_analytic
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [ProperSpace E]
    {U : Set E} (hU : IsOpen U) (f : ℕ → E → ℂ) (g : E → ℂ)
    (hf : ∀ n, AnalyticOnNhd ℂ (f n) U)
    (hg : TendstoLocallyUniformlyOn f g atTop U) (n : ℕ) :
    TendstoLocallyUniformlyOn (fun k => iteratedFDeriv ℂ n (f k)) (iteratedFDeriv ℂ n g) atTop U := by
  induction n with
  | zero =>
    rw [iteratedFDeriv_zero_eq_comp]
    simpa only [iteratedFDeriv_zero_eq_comp] using
      (continuousMultilinearCurryFin0 ℂ E ℂ).symm.isometry.uniformContinuous.comp_tendstoLocallyUniformlyOn hg
  | succ n ih =>
    have h := tendstoLocallyUniformlyOn_fderiv_of_complex hU
      (fun k => iteratedFDeriv ℂ n (f k)) (iteratedFDeriv ℂ n g)
      (fun k z hz => ((hf k).iteratedFDeriv n z hz).differentiableAt) ih
    let L := (continuousMultilinearCurryLeftEquiv ℂ (fun _ : Fin (n + 1) => E) ℂ).symm
    exact L.isometry.uniformContinuous.comp_tendstoLocallyUniformlyOn h

private theorem norm_iteratedFDeriv_le_of_analytic_closedBall
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : E → ℂ) (x : E) {r : ℝ≥0} (hr : 0 < r) {B : ℝ}
    (n : ℕ) (t : ℝ)
    (hf : AnalyticOnNhd ℂ f (closedBall x (t + n * (r : ℝ))))
    (hB : ∀ z ∈ closedBall x (t + n * (r : ℝ)), ‖f z‖ ≤ B) :
    ∀ z ∈ closedBall x t, ‖iteratedFDeriv ℂ n f z‖ ≤ B / (r : ℝ) ^ n := by
  induction n generalizing t with
  | zero =>
    intro z hz
    simpa only [norm_iteratedFDeriv_zero, pow_zero, div_one] using
      hB z (by simpa only [Nat.cast_zero, zero_mul, add_zero] using hz)
  | succ n ih =>
    intro z hz
    have hh : t + (n + 1 : ℕ) * (r : ℝ) = (t + r) + n * (r : ℝ) := by
      push_cast
      ring
    rw [hh] at hf hB
    have hsub : closedBall z r ⊆ closedBall x (t + r) := by
      intro y hy
      exact Metric.mem_closedBall.mpr ((dist_triangle y z x).trans
        (by linarith [Metric.mem_closedBall.mp hy, Metric.mem_closedBall.mp hz]))
    have hder := norm_fderiv_le_of_complex_closedBall (iteratedFDeriv ℂ n f) z hr
      (fun y hy => (hf.iteratedFDeriv n y
        (closedBall_subset_closedBall (le_add_of_nonneg_right (by positivity : 0 ≤ (n : ℝ) * r))
          (hsub hy))).differentiableAt)
      (fun y hy => ih (t + r) hf hB y (hsub hy))
    rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, LinearIsometryEquiv.norm_map,
      pow_succ, ← div_div]
    exact hder

/-- Locally uniform limits of bounded analytic functions on an open set in
a proper complex normed space are analytic. The norm of the Taylor series
is controlled by repeated Cauchy estimates on concentric balls. -/
theorem analyticOnNhd_of_locallyUniformlyOn_of_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [ProperSpace E]
    {U : Set E} (hU : IsOpen U) (f : ℕ → E → ℂ) (g : E → ℂ)
    {B : ℝ} (hB : 0 ≤ B) (hf : ∀ n, AnalyticOnNhd ℂ (f n) U)
    (hb : ∀ n x, x ∈ U → ‖f n x‖ ≤ B)
    (hg : TendstoLocallyUniformlyOn f g atTop U) : AnalyticOnNhd ℂ g U := by
  have hlim n := tendstoLocallyUniformlyOn_iteratedFDeriv_of_analytic hU f g hf hg n
  have hdg n z (hz : z ∈ U) : DifferentiableAt ℂ (iteratedFDeriv ℂ n g) z := by
    have hda k y (hy : y ∈ U) := ((hf k).iteratedFDeriv n y hy).differentiableAt
    have hc := tendstoLocallyUniformlyOn_fderiv_of_complex hU _ _ hda (hlim n)
    exact (hasFDerivAt_of_tendstoLocallyUniformlyOn hU hc
      (fun k y hy => (hda k y hy).hasFDerivAt)
      (fun y hy => (hlim n).tendsto_at hy) hz).differentiableAt
  have hdiff (n : ℕ) : ContDiffOn ℂ n g U := by
    apply contDiffOn_of_differentiableOn
    intro m _
    have hh : DifferentiableOn ℂ (iteratedFDeriv ℂ m g) U :=
      fun z hz => (hdg m z hz).differentiableWithinAt
    exact hh.congr (iteratedFDerivWithin_of_isOpen m hU)
  intro x hx
  obtain ⟨d, hd, hdU⟩ := Metric.isOpen_iff.mp hU x hx
  let r : ℝ≥0 := ⟨d / 2, by positivity⟩
  have hr : 0 < (r : ℝ) := by change 0 < d / 2; positivity
  have hR : closedBall x r ⊆ U := (closedBall_subset_ball (by change d / 2 < d; linarith)).trans hdU
  let p : FormalMultilinearSeries ℂ E ℂ :=
    fun n => ((n.factorial : ℂ)⁻¹) • iteratedFDeriv ℂ n g x
  let ρ : ℝ≥0 := ⟨(r : ℝ) / (2 * Real.exp 1), by positivity⟩
  have hρ : 0 < (ρ : ℝ) := by change 0 < (r : ℝ) / (2 * Real.exp 1); positivity
  have hρr : 2 * (ρ : ℝ) ≤ r := by
    change 2 * ((r : ℝ) / (2 * Real.exp 1)) ≤ r
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg hr.le (sub_nonneg.mpr (Real.one_le_exp_iff.mpr zero_le_one))]
  have hbound (n : ℕ) : ‖p n‖ * (ρ : ℝ) ^ n ≤ B * Real.exp 1 := by
    let a : ℝ≥0 := ⟨(r : ℝ) / (n + 1), by positivity⟩
    have ha : 0 < (a : ℝ) := by change 0 < (r : ℝ) / (n + 1); positivity
    have ha' : 0 < a := ha
    have ht : 0 + (n : ℝ) * (a : ℝ) ≤ r := by
      change 0 + (n : ℝ) * ((r : ℝ) / (n + 1)) ≤ r
      rw [zero_add, ← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith only [hr.le]
    have hn (k : ℕ) : ‖iteratedFDeriv ℂ n (f k) x‖ ≤ B / (a : ℝ) ^ n :=
      norm_iteratedFDeriv_le_of_analytic_closedBall (f k) x ha' n 0
        ((hf k).mono ((closedBall_subset_closedBall ht).trans hR))
        (fun z hz => hb k z (hR (closedBall_subset_closedBall ht hz))) x
        (mem_closedBall_self le_rfl)
    have hgn := le_of_tendsto (((hlim n).tendsto_at hx).norm) (Eventually.of_forall hn)
    have hfact : 0 < (n.factorial : ℝ) := by exact_mod_cast n.factorial_pos
    have hexp : ((n : ℝ) + 1) ^ n / n.factorial ≤ Real.exp 1 * (Real.exp 1) ^ n := by
      have hh := Real.pow_div_factorial_le_exp ((n : ℝ) + 1) (by positivity) n
      have he : Real.exp (n : ℝ) = (Real.exp 1) ^ n := by
        simpa only [mul_one] using Real.exp_nat_mul 1 n
      rw [Real.exp_add, he, mul_comm] at hh
      exact hh
    have hρa : (ρ : ℝ) / a ≤ ((n : ℝ) + 1) / Real.exp 1 := by
      change ((r : ℝ) / (2 * Real.exp 1)) / ((r : ℝ) / (n + 1)) ≤
        ((n : ℝ) + 1) / Real.exp 1
      calc
        _ = ((n : ℝ) + 1) / (2 * Real.exp 1) := by field_simp
        _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (Real.exp_pos _)
          (by linarith [Real.exp_pos 1])
    calc
      ‖p n‖ * (ρ : ℝ) ^ n =
          ‖iteratedFDeriv ℂ n g x‖ * ((ρ : ℝ) ^ n / n.factorial) := by
        simp only [p, norm_smul, norm_inv, Complex.norm_natCast]
        ring
      _ ≤ (B / (a : ℝ) ^ n) * ((ρ : ℝ) ^ n / n.factorial) :=
        mul_le_mul_of_nonneg_right hgn (by positivity)
      _ = B * (((ρ : ℝ) / a) ^ n / n.factorial) := by rw [div_pow]; ring
      _ ≤ B * ((((n : ℝ) + 1) / Real.exp 1) ^ n / n.factorial) := by
        gcongr
      _ = B * ((((n : ℝ) + 1) ^ n / n.factorial) / (Real.exp 1) ^ n) := by
        rw [div_pow]
        ring
      _ ≤ B * Real.exp 1 := by
        gcongr
        exact (div_le_iff₀ (pow_pos (Real.exp_pos 1) n)).mpr hexp
  refine ⟨p, ρ, p.le_radius_of_bound (B * Real.exp 1) hbound, ENNReal.coe_pos.mpr hρ, ?_⟩
  intro y hy
  have hy' : ‖y‖ < (ρ : ℝ) := by simpa [Metric.eball_coe, Metric.mem_ball, dist_zero_right] using hy
  let l := ContinuousLinearMap.toSpanSingleton ℂ y
  let G (w : ℂ) := g (x + l w)
  have hline (w : ℂ) (hw : w ∈ closedBall (0 : ℂ) 2) : x + l w ∈ U := by
    apply hR
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    change ‖w • y‖ ≤ r
    rw [norm_smul]
    have hw' : ‖w‖ ≤ 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
    exact (mul_le_mul hw' hy'.le (norm_nonneg _) zero_le_two).trans hρr
  have hG : DifferentiableOn ℂ G (closedBall 0 (2 : ℝ≥0)) := by
    intro w hw
    have hd' : DifferentiableAt ℂ g (x + l w) :=
      (((hdiff 1).differentiableOn (by norm_num)) _ (hline w hw)).differentiableAt
        (hU.mem_nhds (hline w hw))
    exact (hd'.comp w (show DifferentiableAt ℂ (fun u => x + l u) w by fun_prop)).differentiableWithinAt
  have hseries := hG.hasFPowerSeriesOnBall (show 0 < (2 : ℝ≥0) by norm_num)
  have hs := hseries.hasSum (y := (1 : ℂ)) (by norm_num [Metric.eball_coe, Metric.mem_ball, dist_zero_right])
  have hcoef n : iteratedFDeriv ℂ n G 0 (fun _ => 1) = iteratedFDeriv ℂ n g x (fun _ => y) := by
    let S := (fun z : E => x + z) ⁻¹' U
    have hS : IsOpen S := hU.preimage (by fun_prop)
    have hxS : (0 : E) ∈ S := by simpa [S] using hx
    have h0 : (0 : ℂ) ∈ l ⁻¹' S := by simpa using hxS
    have hSc : IsOpen (l ⁻¹' S) := hS.preimage l.continuous
    have hdiffS : ContDiffOn ℂ n (fun z : E => g (x + z)) S :=
      (hdiff n).comp (by fun_prop) (fun _ hz => hz)
    have hc := l.iteratedFDerivWithin_comp_right hdiffS hS.uniqueDiffOn hSc.uniqueDiffOn h0 le_rfl
    rw [iteratedFDerivWithin_of_isOpen n hSc h0] at hc
    rw [show l 0 = 0 from l.map_zero, iteratedFDerivWithin_of_isOpen n hS hxS,
      iteratedFDeriv_comp_add_left, add_zero] at hc
    simpa [G, Function.comp_def, l] using congrArg (fun q => q (fun _ => 1)) hc
  have hcauchy n := hseries.iteratedFDeriv_eq_sum_of_completeSpace (n := n) (fun _ => (1 : ℂ))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul] at hcauchy
  have heq n : p n (fun _ => y) = cauchyPowerSeries G 0 ((2 : ℝ≥0) : ℝ) n (fun _ => 1) := by
    simp only [p, smul_apply, smul_eq_mul, ← hcoef n, hcauchy]
    rw [← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast n.factorial_ne_zero), one_mul]
  simpa only [heq, G, zero_add, ContinuousLinearMap.toSpanSingleton_apply, l, one_smul] using hs

/-- Montel compactness for bounded analytic families on an open subset of
a finite-dimensional complex normed space. -/
theorem exists_analytic_limit_subseq_of_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [ProperSpace E]
    [SecondCountableTopology E] {U : Set E} (hU : IsOpen U)
    (f : ℕ → E → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ n, AnalyticOnNhd ℂ (f n) U) (hb : ∀ n x, x ∈ U → ‖f n x‖ ≤ B) :
    ∃ (g : E → ℂ) (φ : ℕ → ℕ), StrictMono φ ∧
      TendstoLocallyUniformlyOn (fun n => f (φ n)) g atTop U ∧
      AnalyticOnNhd ℂ g U ∧ ∀ x ∈ U, ‖g x‖ ≤ B := by
  obtain ⟨g, φ, hφ, hlim, hgb⟩ :=
    exists_tendstoLocallyUniformlyOn_subseq_of_analytic_bound hU f hB hf hb
  exact ⟨g, φ, hφ, hlim, analyticOnNhd_of_locallyUniformlyOn_of_bound hU
    (fun n => f (φ n)) g hB (fun n => hf (φ n)) (fun n => hb (φ n)) hlim, hgb⟩

end Phi44.Proofs
