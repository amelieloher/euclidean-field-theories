module

public import Phi44Eps.Proofs.S20.Mixed.Bounds
public import Phi44Eps.Proofs.S20.Reduction.Version
import Phi44Eps.Proofs.S20.Free.Law
import Phi44Eps.Proofs.S20.Free.Moments
import Phi44Eps.Proofs.S20.Identity.Psi
import Phi44Eps.Proofs.S20.Kernels.Levels
import Phi44Eps.Proofs.S20.Mixed.Diagram
import Phi44Eps.Proofs.S20.Mixed.Fibre
import Phi44Eps.Proofs.S20.Reduction.Disintegrate
import Phi44Eps.Proofs.S20.Reduction.Response
import Phi44Eps.Proofs.S20.Weights.Covariance
import Phi44Eps.Proofs.S20.Weights.Size

/-!
# The mean of the time integral given `h_0`

Paper `paper/phi44eps.tex`, lines 9113–9120, the end of the proof of Lemma 20.11. For the chain that starts at `(r_0,k)`, Fubini's theorem over the levels, the bound at two levels (`fibre_le`) and Step 4 give
`E[∫ α ∫₀ᵗ σ_t u_t(x)² β_{s,t}(x) ds dt] = 𝓘₁ + O(Ξ^C ε² ρ_0(x)^{36})` (`total_le`).
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace Phi44Eps.Proofs.LongWave

open LowerReduction MovingWeights LowerKernel

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {B : LowerBlock} {F : ℝ} {k : B.Fld} {φ : Ω → B.Fld} {H : ℝ → Ω → B.Fld}

/-- The mean at two levels. -/
private noncomputable def twoMean (P : Measure Ω) (B : LowerBlock) (H : ℝ → Ω → B.Fld) (x : TorusSite B.N) (t s : ℝ) : ℝ :=
  ∫ ω, B.σ t * (B.u t (B.path H ω t) x ^ 2 * B.responseRow s t (B.path H ω s) x) ∂P

/-- **Fubini's theorem over the lower level.** -/
private theorem rate_mean (h : Bounds B F) (hch : B.IsChainFrom 0 k φ H P) {t : ℝ} (ht : t ∈ Icc 0 B.last) (x : TorusSite B.N) :
    IntervalIntegrable (twoMean P B H x t) volume 0 t ∧ ∫ ω, rate B t (B.path H ω) x ∂P = B.α * ∫ s in (0 : ℝ)..t, twoMean P B H x t s := by
  have hP : IsProbabilityMeasure P := hch.isProbabilityMeasure
  have hε := h.ε_pos
  have hε1 : B.ε ≤ 1 / 5 := h.ε_le.trans (by norm_num)
  have hr := h.r_pos
  obtain ⟨_, -, hrep⟩ := LowerFree.exists_representation hε hε1 h.param hr hch
  obtain ⟨K, hK, hβ⟩ := exists_responseRow_bound hε hε1 hr h.param B.last x
  obtain ⟨hmt, hlaw⟩ := LowerFree.map_path hε hε1 h.param hr hch ht.1
  -- a version of the path that is measurable in the level
  let q : ℝ → Ω → B.Fld := fun s ω => readPath hr s (obsPath H (Ioc 0 (B.len 0)) ω)
  have hq : Measurable (Function.uncurry q) := (measurable_readPath hr).comp (measurable_fst.prodMk
    ((Measurable.of_eval fun s => hch.measurable_obs s ⟨s.2.1, ENNReal.ofReal_le_ofReal s.2.2⟩ : Measurable (obsPath H (Ioc 0 (B.len 0)))).comp measurable_snd))
  have he : ∀ᵐ ω ∂P, ∀ s ∈ Icc 0 B.last, q s ω = B.path H ω s := hrep.mono fun ω hω s hs => readPath_eq hr (hω.1.mono Icc_subset_Ici_self) hs
  let g : ℝ → Ω → ℝ := fun s ω => B.σ t * (B.u t (B.path H ω t) x ^ 2 * B.responseRow s t (q s ω) x)
  have hu : Measurable fun ω => B.u t (B.path H ω t) x := ((LowerIdentity.continuous_u hε hε1 hr x).comp (by fun_prop : Continuous fun k' : B.Fld => ((t, k') : ℝ × B.Fld))).measurable.comp hmt
  have hg : Measurable (Function.uncurry g) :=
    (((hu.comp measurable_snd).pow_const 2).mul ((continuous_responseRow hε hε1 hr h.param x).measurable.comp (measurable_fst.prodMk (measurable_const.prodMk hq)))).const_mul _
  -- the bound
  have hu2 : Integrable (fun ω => B.u t (B.path H ω t) x ^ 2) P := by
    have hm : Measurable fun k' : B.Fld => B.ρ t k' x ^ 18 := (measurable_rho B t x).pow_const 18
    have h1 := (h.size t ht k x).1
    rw [← hlaw] at h1
    have h2 : Integrable (fun ω => B.ρ t (B.path H ω t) x ^ 18) P := (integrable_map_measure hm.aestronglyMeasurable hmt.aemeasurable).1 h1
    refine (h2.const_mul ((F * B.len t ^ (-((3 - B.α) / 2))) ^ 2)).mono' (hu.pow_const 2).aestronglyMeasurable (.of_forall fun ω => ?_)
    have h3 := one_le_rho hr t (B.path H ω t) x
    have h4 := pow_le_pow_left₀ (abs_nonneg _) (h.usize t ht (B.path H ω t) x) 2
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    refine (h4.trans_eq (mul_pow _ _ 2)).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h3 (by norm_num)) (sq_nonneg _))
  have hb (s : ℝ) (hs : s ∈ Ioc 0 t) (ω : Ω) : ‖g s ω‖ ≤ |B.σ t| * (B.u t (B.path H ω t) x ^ 2 * K) := by
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (B.u t (B.path H ω t) x))]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hβ s ⟨hs.1.le, hs.2.trans ht.2⟩ t ht _) (sq_nonneg _)) (abs_nonneg _)
  have hi : Integrable (Function.uncurry g) ((volume.restrict (Ioc 0 t)).prod P) := by
    refine (((hu2.mul_const K).const_mul |B.σ t|).comp_snd (volume.restrict (Ioc 0 t))).mono' hg.aestronglyMeasurable ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)] with p hp
    exact hb p.1 hp p.2
  have e1 (s : ℝ) (hs : s ∈ Ioc 0 t) : ∫ ω, g s ω ∂P = twoMean P B H x t s :=
    integral_congr_ae (he.mono fun ω hω => by simp only [g, hω s ⟨hs.1.le, hs.2.trans ht.2⟩])
  refine ⟨?_, ?_⟩
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1]
    exact IntegrableOn.congr_fun hi.integral_prod_left e1 measurableSet_Ioc
  · have e2 : ∀ᵐ ω ∂P, rate B t (B.path H ω) x = B.α * ∫ s in Ioc 0 t, g s ω := by
      filter_upwards [he] with ω hω
      rw [rate, intervalIntegral.integral_of_le ht.1]
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
      simp only [g, hω s ⟨hs.1.le, hs.2.trans ht.2⟩, mul_assoc]
    rw [integral_congr_ae e2, integral_const_mul, intervalIntegral.integral_of_le ht.1, ← integral_integral_swap hi]
    congr 1
    exact setIntegral_congr_fun measurableSet_Ioc e1

/-- The mean of the inner integral (line 9114). -/
private theorem rate_le (h : Bounds B F) (hch : B.IsChainFrom 0 k φ H P) {t : ℝ} (ht : t ∈ Icc 0 B.last) (x : TorusSite B.N) :
    |∫ ω, rate B t (B.path H ω) x ∂P - 2 * B.gStar * (B.σ t * B.len t ^ (-B.ε) * ∑ z, B.op (B.symPsi t t) z ^ 3)| ≤
      600 * F ^ 6 * B.ε ^ 2 * B.ρ 0 k x ^ 36 * (B.ε + 2 * Real.exp (-(t / 2))) := by
  have hε := h.ε_pos
  have hε1 : B.ε ≤ 1 / 5 := h.ε_le.trans (by norm_num)
  have hr := h.r_pos
  have hα := alpha_bounds hε hε1
  have hF := one_pos.trans_le h.one_le
  have hρ := one_pos.trans_le (one_le_rho hr 0 k x)
  obtain ⟨i1, e1⟩ := rate_mean h hch ht x
  set c : ℝ := 6 * B.gStar * B.σ t * B.len t ^ (-B.ε) with hc
  have hcc : Continuous fun s => c * cubicSum B s t := continuous_const.mul (continuous_cubicSum hε hε1 hr t)
  have e2 : 2 * B.gStar * (B.σ t * B.len t ^ (-B.ε) * ∑ z, B.op (B.symPsi t t) z ^ 3) = B.α * ∫ s in (0 : ℝ)..t, c * cubicSum B s t := by
    rw [intervalIntegral.integral_const_mul, mul_left_comm B.α c, integral_cubicSum hε hε1 hr t, hc]
    ring
  rw [e1, e2, ← mul_sub, ← intervalIntegral.integral_sub i1 (hcc.intervalIntegrable _ _), abs_mul, abs_of_pos (by linarith : 0 < B.α)]
  set M := 300 * F ^ 6 * B.ε ^ 2 * B.ρ 0 k x ^ 36 with hM
  have hM0 : 0 < M := by positivity
  have h1 : ‖∫ s in (0 : ℝ)..t, (twoMean P B H x t s - c * cubicSum B s t)‖ ≤ ∫ s in (0 : ℝ)..t, M * (Real.exp (-(t - s)) * (B.ε + Real.exp (-((3 - B.α) * s / 2)))) := by
    refine intervalIntegral.norm_integral_le_of_norm_le ht.1 (.of_forall fun s hs => ?_) ((by fun_prop : Continuous fun s => M * (Real.exp (-(t - s)) * (B.ε + Real.exp (-((3 - B.α) * s / 2))))).intervalIntegrable _ _)
    refine ((fibre_le h hch hs.1.le hs.2 ht.2 x).2).trans_eq ?_
    rw [hM]
    ring
  rw [intervalIntegral.integral_const_mul] at h1
  have h2 := mul_le_mul_of_nonneg_left (inner_error_le hε.le (by linarith : 1 ≤ 3 - B.α) ht.1) hM0.le
  have h3 : 0 ≤ M * (B.ε + 2 * Real.exp (-(t / 2))) := by positivity
  calc _ ≤ B.α * (M * (B.ε + 2 * Real.exp (-(t / 2)))) := mul_le_mul_of_nonneg_left (h1.trans h2) (by linarith)
    _ ≤ 2 * (M * (B.ε + 2 * Real.exp (-(t / 2)))) := mul_le_mul_of_nonneg_right (by linarith) h3
    _ = _ := by rw [hM]; ring

/-- **The mean of the time integral given `h_0 = k`** (line 9120). -/
theorem total_le (h : Bounds B F) (hch : B.IsChainFrom 0 k φ H P) (x : TorusSite B.N) :
    |∫ ω, total B (B.path H ω) x ∂P - B.I₁| ≤ 3000 * F ^ 6 * B.ε ^ 2 * B.ρ 0 k x ^ 36 := by
  have hε := h.ε_pos
  have hε1 : B.ε ≤ 1 / 5 := h.ε_le.trans (by norm_num)
  have hr := h.r_pos
  have hF := one_pos.trans_le h.one_le
  have hρ := one_pos.trans_le (one_le_rho hr 0 k x)
  obtain ⟨-, i1, -, e1⟩ := chain_total hε hε1 hr h.param hch x
  have hm := continuous_main hε hε1 hr
  have e2 : B.I₁ = ∫ t in (0 : ℝ)..B.last, 2 * B.gStar * (B.σ t * B.len t ^ (-B.ε) * ∑ z, B.op (B.symPsi t t) z ^ 3) := by
    rw [LowerBlock.I₁, intervalIntegral.integral_const_mul]
  rw [e1, e2, ← intervalIntegral.integral_sub i1 (hm.intervalIntegrable _ _)]
  set M := 600 * F ^ 6 * B.ε ^ 2 * B.ρ 0 k x ^ 36 with hM
  have hM0 : 0 < M := by positivity
  have h1 : ‖∫ t in (0 : ℝ)..B.last, (∫ ω, rate B t (B.path H ω) x ∂P - 2 * B.gStar * (B.σ t * B.len t ^ (-B.ε) * ∑ z, B.op (B.symPsi t t) z ^ 3))‖ ≤ ∫ t in (0 : ℝ)..B.last, M * (B.ε + 2 * Real.exp (-(t / 2))) :=
    intervalIntegral.norm_integral_le_of_norm_le (LowerIdentity.last_nonneg hε) (.of_forall fun t ht => rate_le h hch (Ioc_subset_Icc_self ht) x) ((by fun_prop : Continuous fun t => M * (B.ε + 2 * Real.exp (-(t / 2)))).intervalIntegrable _ _)
  refine h1.trans ?_
  rw [intervalIntegral.integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (outer_error_le hε (by linarith)) hM0.le).trans_eq ?_
  rw [hM]
  ring

end Phi44Eps.Proofs.LongWave
