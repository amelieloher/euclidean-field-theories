module

public import Phi44Eps.Proofs.Foundations.ScaleCalculus.Means
import Phi44Eps.Proofs.Foundations.ScaleCalculus.Smooth
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# The limit of the means `f_r` at the length of the function

Background for `ScaleFourthMoment.Stmt` (paper `paper/phi44eps.tex`, line 9212). For a measurable function `G` of `h_s` the means `f_r(h_r) = 𝔼[G(h_s) | h_r]` tend to `G(h_s)` as `r ↓ s`, in the
form `𝔼[ψ(h_r) f_r(h_r)] → 𝔼[ψ(h_s) G(h_s)]` for continuous `ψ` with compact support (`tendsto_test`). The difference is the mean of `(ψ(h_r) - ψ(h_s)) G(h_s)`, and `h_s - h_r → 0`.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Matrix ENNReal Topology

public section

namespace Phi44Eps.Proofs.Scale

open GaussianParts

/-- One integrable bound for a function of two independent noises. -/
private theorem bound_two {X T : Type*} [Fintype X] {I : Set T} {H : (X → ℝ) → ℝ} (sH : Small (univ : Set Unit) fun _ => H) {B B' : T → Matrix X X ℝ} {M M' : ℝ} (hB : MatBdd I B M)
    (hB' : MatBdd I B' M') (h : X → ℝ) : ∃ g : (X → ℝ) → ℝ, Integrable g (stdG X) ∧ ∀ t ∈ I, ∀ w w', |H (h + B t *ᵥ w + B' t *ᵥ w')| ≤ g w * g w' := by
  obtain ⟨c, hc, hi⟩ := exists_integrable_exp_sq X
  set δ := c / (3 * (M ^ 2 + M' ^ 2 + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨C, h0, hC⟩ := sH δ hδ0
  set D := (C + 1) * Real.exp (3 * δ * ‖h‖ ^ 2) with hD
  have hD1 : 1 ≤ D := one_le_mul_of_one_le_of_one_le (by linarith) (Real.one_le_exp (by positivity))
  refine ⟨fun w => D * Real.exp (c * ‖w‖ ^ 2), hi.const_mul D, fun t ht w w' => (hC () (mem_univ _) _).trans ?_⟩
  have h1 : ‖h + B t *ᵥ w + B' t *ᵥ w'‖ ^ 2 ≤ 3 * ‖h‖ ^ 2 + 3 * (M ^ 2 * ‖w‖ ^ 2) + 3 * (M' ^ 2 * ‖w'‖ ^ 2) := by
    have h2 : ‖h + B t *ᵥ w + B' t *ᵥ w'‖ ≤ ‖h‖ + M * ‖w‖ + M' * ‖w'‖ := norm_add₃_le.trans (add_le_add (add_le_add_right (hB.2 t ht w) _) (hB'.2 t ht w'))
    refine (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans ?_
    nlinarith [sq_nonneg (‖h‖ - M * ‖w‖), sq_nonneg (‖h‖ - M' * ‖w'‖), sq_nonneg (M * ‖w‖ - M' * ‖w'‖)]
  have h3 (m a : ℝ) (hm : m ^ 2 ≤ M ^ 2 + M' ^ 2 + 1) : δ * (3 * (m ^ 2 * a ^ 2)) ≤ c * a ^ 2 := by
    have e : c * a ^ 2 = δ * (3 * ((M ^ 2 + M' ^ 2 + 1) * a ^ 2)) := by
      rw [hδ]
      field_simp
    rw [e]
    gcongr
  have h4 := h3 M ‖w‖ (by nlinarith [sq_nonneg M'])
  have h5 := h3 M' ‖w'‖ (by nlinarith [sq_nonneg M])
  have h6 : δ * ‖h + B t *ᵥ w + B' t *ᵥ w'‖ ^ 2 ≤ 3 * δ * ‖h‖ ^ 2 + (c * ‖w‖ ^ 2 + c * ‖w'‖ ^ 2) := by
    have := mul_le_mul_of_nonneg_left h1 hδ0.le
    linarith
  calc C * Real.exp (δ * ‖h + B t *ᵥ w + B' t *ᵥ w'‖ ^ 2) ≤ (C + 1) * Real.exp (3 * δ * ‖h‖ ^ 2 + (c * ‖w‖ ^ 2 + c * ‖w'‖ ^ 2)) :=
        mul_le_mul (by linarith) (Real.exp_le_exp.2 h6) (Real.exp_pos _).le (by linarith)
    _ = D * (Real.exp (c * ‖w‖ ^ 2) * Real.exp (c * ‖w'‖ ^ 2)) := by
        rw [Real.exp_add, Real.exp_add, hD]
        ring
    _ ≤ D * D * (Real.exp (c * ‖w‖ ^ 2) * Real.exp (c * ‖w'‖ ^ 2)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        nlinarith
    _ = _ := by ring

variable {N : ℕ} [NeZero N] {ε : ℝ} {g : ℝ≥0∞} {lam s : ℝ}

/-- **The means tend to the function**, tested against continuous functions with compact support. -/
theorem tendsto_test (hε : 0 ≤ ε) (hε1 : ε < 1) (hg : 0 < g) (hs : 0 < s) {R : ℝ} (hsR : s < R) (h : TorusField N) {G : TorusField N → ℝ} (hG : Measurable G)
    (sG : Small (univ : Set Unit) fun _ => G) {ψ : TorusField N → ℝ} (cψ : Continuous ψ) (hψ : HasCompactSupport ψ) :
    Tendsto (fun r => ∫ k, ψ k * scaleMean N ε g lam s (fun p => G p.2) r k ∂torusObsLaw N ε g lam r (.ofReal R) h) (𝓝[>] s)
      (𝓝 (∫ k, ψ k * G k ∂torusObsLaw N ε g lam s (.ofReal R) h)) := by
  have hF : Good fun p : TorusField N × TorusField N => G p.2 := good_snd hG sG
  set H := tilt g (-lam) (cutMatrix N ε lam (.ofReal s)) fun p : TorusField N × TorusField N => G p.2 with hHdef
  obtain ⟨mH, sH⟩ := tilt_data hg (-lam) (cutMatrix N ε lam (.ofReal s)) hF
  obtain ⟨A, hA⟩ := hψ.exists_bound_of_continuous cψ
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0)
  have sψ : Small (univ : Set Unit) fun _ => ψ := (Small.const A).of_le fun _ _ k => (hA k).trans (le_abs_self A)
  set c := (tilt g (-lam) (cutMatrix N ε lam (.ofReal R)) (fun _ => 1) h)⁻¹ with hc
  set B : ℝ → Matrix (TorusSite N) (TorusSite N) ℝ := fun r => windowRoot N ε r (.ofReal R) with hB
  set B' : ℝ → Matrix (TorusSite N) (TorusSite N) ℝ := fun r => windowRoot N ε s (.ofReal r) with hB'
  have hI : Icc s R ⊆ Ioi 0 := fun r hr => hs.trans_le hr.1
  have cB (x y : TorusSite N) : ContinuousOn (fun r => B r x y) (Icc s R) := ((lowerRoot hε hε1 (.ofReal R)).1 x y).mono hI
  have cB' (x y : TorusSite N) : ContinuousOn (fun r => B' r x y) (Icc s R) := ((upperRoot hε hε1 hs).1 x y).mono hI
  obtain ⟨M, hM⟩ := matBdd_of_continuousOn isCompact_Icc cB
  obtain ⟨M', hM'⟩ := matBdd_of_continuousOn isCompact_Icc cB'
  obtain ⟨q, hq, hb⟩ := bound_two sH hM hM' h
  have hqq : Integrable (fun p : TorusField N × TorusField N => q p.1 * q p.2) ((stdG _).prod (stdG _)) := hq.mul_prod hq
  have mp (r : ℝ) : Measurable fun p : TorusField N × TorusField N => h + B r *ᵥ p.1 := ((measurable_mulVec _).comp measurable_fst).const_add h
  have mv (r : ℝ) : Measurable fun p : TorusField N × TorusField N => h + B r *ᵥ p.1 + B' r *ᵥ p.2 := (mp r).add ((measurable_mulVec _).comp measurable_snd)
  have i1 (r : ℝ) (hr : r ∈ Icc s R) : Integrable (fun p : TorusField N × TorusField N => ψ (h + B r *ᵥ p.1) * H (h + B r *ᵥ p.1 + B' r *ᵥ p.2)) ((stdG _).prod (stdG _)) :=
    (hqq.const_mul A).mono' ((cψ.measurable.comp (mp r)).mul (mH.comp (mv r))).aestronglyMeasurable (ae_of_all _ fun p => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hA _) (hb r hr p.1 p.2) (abs_nonneg _) hA0)
  have i2 (r : ℝ) (hr : r ∈ Icc s R) : Integrable (fun p : TorusField N × TorusField N => ψ (h + B r *ᵥ p.1 + B' r *ᵥ p.2) * H (h + B r *ᵥ p.1 + B' r *ᵥ p.2)) ((stdG _).prod (stdG _)) :=
    (hqq.const_mul A).mono' ((cψ.measurable.comp (mv r)).mul (mH.comp (mv r))).aestronglyMeasurable (ae_of_all _ fun p => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hA _) (hb r hr p.1 p.2) (abs_nonneg _) hA0)
  -- the two means as integrals over two noises
  have e1 (r : ℝ) (hr : r ∈ Ioc s R) : ∫ k, ψ k * scaleMean N ε g lam s (fun p => G p.2) r k ∂torusObsLaw N ε g lam r (.ofReal R) h =
      c * ∫ p, ψ (h + B r *ᵥ p.1) * H (h + B r *ᵥ p.1 + B' r *ᵥ p.2) ∂(stdG (TorusSite N)).prod (stdG (TorusSite N)) := by
    have hr0 := hs.trans hr.1
    obtain ⟨⟨cf, sf⟩, -⟩ := scale_data (lam := lam) hε hε1 hg hs hr.1 le_rfl hF
    have mem : r ∈ Icc r r := left_mem_Icc.2 le_rfl
    have cft : Continuous (scaleMean N ε g lam s (fun p => G p.2) r) := (contDiff_scaleMean hε hε1 hg hs hr.1 hF).continuous
    rw [(integral_obsLaw hε hε1 hg lam hr0 (ENNReal.ofReal_le_ofReal hr.2) h (G := fun k => ψ k * scaleMean N ε g lam s (fun p => G p.2) r k) (cψ.mul cft).measurable (sψ.mul (sf.comp (fun _ => r) fun _ _ => mem))).2, integral_prod _ (i1 r ⟨hr.1.le, hr.2⟩)]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    have hz := tilt_one_pos (b := -lam) hg (cutMatrix N ε lam (.ofReal r)) (h + B r *ᵥ w)
    simp only [integral_const_mul]
    rw [scaleMean_eq hε hε1 hg hs hr.1.le hF, ratio, denom_eq hε hε1 hg hs hr.1.le, mul_assoc]
    congr 1
    exact div_mul_cancel₀ _ hz.ne'
  have e2 (r : ℝ) (hr : r ∈ Ioc s R) : ∫ k, ψ k * G k ∂torusObsLaw N ε g lam s (.ofReal R) h =
      c * ∫ p, ψ (h + B r *ᵥ p.1 + B' r *ᵥ p.2) * H (h + B r *ᵥ p.1 + B' r *ᵥ p.2) ∂(stdG (TorusSite N)).prod (stdG (TorusSite N)) := by
    have hr1 : ENNReal.ofReal s ≤ .ofReal r := ENNReal.ofReal_le_ofReal hr.1.le
    have hr2 : ENNReal.ofReal r ≤ .ofReal R := ENNReal.ofReal_le_ofReal hr.2
    have h1 := integral_mean_mean (f := fun k => ψ k * H k) (B₁ := B r) (B₂ := B' r) (C := B s) (by
      rw [hB, hB', windowRoot_mul hε hε1 (hs.trans hr.1) hr2, windowRoot_mul hε hε1 hs hr1, windowRoot_mul hε hε1 hs (hr1.trans hr2), windowMatrix_add (hs.trans hr.1)])
      (cψ.measurable.mul mH) (sψ.mul sH) h
    rw [(integral_obsLaw hε hε1 hg lam hs (hr1.trans hr2) h (G := fun k => ψ k * G k) (cψ.measurable.mul hG) (sψ.mul sG)).2, integral_prod _ (i2 r ⟨hr.1.le, hr.2⟩)]
    congr 1
    refine Eq.trans (integral_congr_ae (ae_of_all _ fun w => ?_)) h1.symm
    simp only [hHdef, tilt, one_mul, integral_const_mul, mul_assoc]
    rfl
  -- the difference tends to zero
  have hT : Tendsto (fun r => ∫ p, (ψ (h + B r *ᵥ p.1) - ψ (h + B r *ᵥ p.1 + B' r *ᵥ p.2)) * H (h + B r *ᵥ p.1 + B' r *ᵥ p.2) ∂(stdG (TorusSite N)).prod (stdG (TorusSite N)))
      (𝓝[>] s) (𝓝 0) := by
    have hev : ∀ᶠ r in 𝓝[>] s, r ∈ Icc s R := by filter_upwards [Ioc_mem_nhdsGT hsR] with r hr using ⟨hr.1.le, hr.2⟩
    rw [← integral_zero (TorusField N × TorusField N) ℝ (μ := (stdG (TorusSite N)).prod (stdG (TorusSite N)))]
    refine tendsto_integral_filter_of_dominated_convergence (fun p => 2 * A * (q p.1 * q p.2))
      (Eventually.of_forall fun r => (((cψ.measurable.comp (mp r)).sub (cψ.measurable.comp (mv r))).mul (mH.comp (mv r))).aestronglyMeasurable) ?_ (hqq.const_mul _) (ae_of_all _ fun p => ?_)
    · filter_upwards [hev] with r hr
      refine ae_of_all _ fun p => ?_
      rw [Real.norm_eq_abs, abs_mul]
      refine mul_le_mul ((abs_sub _ _).trans ?_) (hb r hr p.1 p.2) (abs_nonneg _) (by positivity)
      have a1 := hA (h + B r *ᵥ p.1)
      have a2 := hA (h + B r *ᵥ p.1 + B' r *ᵥ p.2)
      rw [Real.norm_eq_abs] at a1 a2
      linarith
    · have hv : Tendsto (fun r => B' r *ᵥ p.2) (𝓝[>] s) (𝓝 0) := by
        refine tendsto_pi_nhds.2 fun x => ?_
        have h1 (y : TorusSite N) : Tendsto (fun r => B' r x y) (𝓝[>] s) (𝓝 0) := by
          have h2 := ((upperRoot (N := N) hε hε1 hs).1 x y s hs).tendsto
          rw [windowRoot_self ε hs, Matrix.zero_apply] at h2
          exact h2.mono_left (nhdsWithin_mono _ fun r hr => hs.trans hr)
        have h3 := tendsto_finsetSum Finset.univ fun y _ => (h1 y).mul_const (p.2 y)
        simpa [Matrix.mulVec, dotProduct] using h3
      have huc := hψ.uniformContinuous_of_continuous cψ
      have hd : Tendsto (fun r => |ψ (h + B r *ᵥ p.1) - ψ (h + B r *ᵥ p.1 + B' r *ᵥ p.2)|) (𝓝[>] s) (𝓝 0) := by
        rw [Metric.tendsto_nhds]
        intro e he
        obtain ⟨d, hd, hde⟩ := Metric.uniformContinuous_iff.1 huc e he
        filter_upwards [Metric.tendsto_nhds.1 hv d hd] with r hr
        have h1 : dist (h + B r *ᵥ p.1) (h + B r *ᵥ p.1 + B' r *ᵥ p.2) < d := by rwa [dist_self_add_right, ← dist_zero_right]
        simpa [Real.dist_eq] using hde h1
      refine squeeze_zero_norm' ?_ (by simpa using hd.mul_const (q p.1 * q p.2))
      filter_upwards [hev] with r hr
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (hb r hr p.1 p.2) (abs_nonneg _)
  have hT' := (hT.const_mul c).const_add (∫ k, ψ k * G k ∂torusObsLaw N ε g lam s (.ofReal R) h)
  rw [mul_zero, add_zero] at hT'
  refine hT'.congr' ?_
  filter_upwards [Ioc_mem_nhdsGT hsR] with r hr
  rw [e1 r hr, e2 r hr, ← mul_add]
  congr 1
  simp only [sub_mul]
  rw [integral_sub (i1 r ⟨hr.1.le, hr.2⟩) (i2 r ⟨hr.1.le, hr.2⟩)]
  ring

end Phi44Eps.Proofs.Scale
