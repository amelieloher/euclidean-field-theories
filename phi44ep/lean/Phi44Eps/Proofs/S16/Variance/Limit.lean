module

public import Phi44Eps.Statements.S16.Facts
public import Phi44Eps.Proofs.S16.Variance.Gradient
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Phi44Eps.Proofs.Foundations.FerroLaw.Probability
import Phi44Eps.Proofs.Foundations.ObservationEnergy.Law
import Phi44Eps.Proofs.Foundations.ScaleCalculus.Growth
import Phi44Eps.Proofs.Foundations.ScaleCalculus.Root
import Phi44Eps.Proofs.Foundations.ScaleCalculus.Smooth
import Phi44Eps.Proofs.Foundations.ScaleCalculus.Tilt
import Phi44Eps.Proofs.S16.Variance.Mixture
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# The observation at a very large length

Paper `paper/phi44eps.tex`, Lemma 16.7 for `R = ∞` (line 6474). As `t → ∞` the window `D_t` tends to zero, so under `E` the observation `h_t = D_t φ + D_t^{1/2} w` tends to zero for every field `φ` and every noise `w`. For a
bounded continuous function `F(φ,η)` the mean `E_{t,k}[F]` is continuous at `(t,k) = (∞,0)`. So `E_{t,h_t}[F] → E[F]`, and `var(E_{t,h_t}[F]) → 0` (`tendsto_meanVar`). This replaces the convergence in total variation in the
paper; the general `F ∈ L²` follows by approximation.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Matrix Topology BoundedContinuousFunction

namespace Phi44Eps.Proofs.ObsVariance

open GaussianParts Scale

/-! ### Roots of the windows -/

section Root

variable {N : ℕ} [NeZero N]

private theorem tendsto_kmat {T : Type*} {l : Filter T} {F : T → ℝ → ℝ} {G : ℝ → ℝ} (h : ∀ u, Tendsto (fun t => F t u) l (𝓝 (G u))) (x y : TorusSite N) :
    Tendsto (fun t => kmat N (F t) x y) l (𝓝 (kmat N G x y)) := by
  simp only [kmat, torusLaplaceKernel]
  exact (tendsto_finsetSum _ fun k _ => (h _).mul_const _).const_mul _

private theorem tendsto_cutSym (ε l : ℝ) : Tendsto (fun t => cutSym ε t l) atTop (𝓝 0) := by
  have h := (tendsto_integral_Ioi_zero (μ := volume) (f := fun u => Real.exp (-u * l) * u ^ (-1 - alphaExp ε / 2)) (tendsto_pow_atTop (α := ℝ) two_ne_zero)).const_mul (subordConst ε)
  rwa [mul_zero] at h

/-- The root of `D_{s,t}` tends to the root of `D_s`. -/
private theorem tendsto_upper (ε s : ℝ) (x y : TorusSite N) : Tendsto (fun t => windowRoot N ε s (.ofReal t) x y) atTop (𝓝 (windowRoot N ε s ⊤ x y)) := by
  refine tendsto_kmat (fun u => ?_) x y
  refine (Real.continuous_sqrt.tendsto _).comp (tendsto_const_nhds.sub ?_)
  have h : cutSymTop ε ⊤ u = 0 := by simp [cutSymTop]
  rw [h]
  refine (tendsto_cutSym ε u).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  simp [cutSymTop, ENNReal.toReal_ofReal ht]

/-- The root of `D_t` tends to zero. -/
private theorem tendsto_lower (ε : ℝ) (x y : TorusSite N) : Tendsto (fun t => windowRoot N ε t ⊤ x y) atTop (𝓝 0) := by
  have h : kmat N (fun _ => 0) x y = 0 := by simp [kmat, torusLaplaceKernel]
  rw [← h]
  refine tendsto_kmat (fun u => ?_) x y
  have h1 := (Real.continuous_sqrt.tendsto _).comp (tendsto_cutSym ε u)
  rw [Real.sqrt_zero] at h1
  refine h1.congr fun t => ?_
  simp [cutSymTop]

end Root

/-! ### Gaussian means -/

section Mean

variable {X : Type} [Fintype X]

/-- A Gaussian mean is continuous in the root of the covariance and in the point. -/
private theorem tendsto_mean {T : (X → ℝ) → ℝ} (hT : Small (univ : Set Unit) fun _ => T) (cT : Continuous T) {l : Filter ℝ} {B : ℝ → Matrix X X ℝ} {B₀ : Matrix X X ℝ}
    (hB : ∀ x y, Tendsto (fun t => B t x y) l (𝓝 (B₀ x y))) {k : ℝ → X → ℝ} {k₀ : X → ℝ} (hk : Tendsto k l (𝓝 k₀)) :
    Tendsto (fun t => ∫ w, T (k t + B t *ᵥ w) ∂stdG X) l (𝓝 (∫ w, T (k₀ + B₀ *ᵥ w) ∂stdG X)) := by
  let I : Set (X → X → ℝ) := Set.pi univ fun x => Set.pi univ fun y => Icc (B₀ x y - 1) (B₀ x y + 1)
  have hI : I ∈ 𝓝 (B₀ : X → X → ℝ) := set_pi_mem_nhds finite_univ fun x _ => set_pi_mem_nhds finite_univ fun y _ => Icc_mem_nhds (by linarith) (by linarith)
  have cI : IsCompact I := isCompact_univ_pi fun x => isCompact_univ_pi fun y => isCompact_Icc
  have cB (x y : X) : ContinuousOn (fun A : X → X → ℝ => (Matrix.of A) x y) I := ((continuous_apply y).comp (continuous_apply x)).continuousOn
  obtain ⟨M, hM⟩ := matBdd_of_continuousOn (B := fun A : X → X → ℝ => Matrix.of A) cI cB
  have h := continuousOn_mean (I := I) (u := fun _ => T) (hT.comp (fun _ => ()) fun _ _ => mem_univ _) (cT.comp continuous_snd).continuousOn hM cB
  have h1 := h.continuousAt (x := ((B₀ : X → X → ℝ), k₀)) (prod_mem_nhds hI univ_mem)
  have h2 : Tendsto (fun t => ((B t : X → X → ℝ), k t)) l (𝓝 ((B₀ : X → X → ℝ), k₀)) := (tendsto_pi_nhds.2 fun x => tendsto_pi_nhds.2 fun y => hB x y).prodMk_nhds hk
  exact h1.tendsto.comp h2

variable {g : ℝ≥0∞} {b : ℝ}

/-- The unnormalised mean of a continuous function is continuous in the source. -/
private theorem continuous_tilt (hg : 0 < g) (J : Matrix X X ℝ) {F : (X → ℝ) × (X → ℝ) → ℝ} (hF : Good F) (cF : Continuous F) : Continuous (tilt g b J F) := by
  have hG := hF.mul (good_exp J)
  obtain ⟨C, h0, hC⟩ := hG.2 1 one_pos
  have cG : Continuous fun p : (X → ℝ) × (X → ℝ) => F p * Real.exp (ferroExponent J p.2 p.1) := cF.mul (continuous_exponent J).rexp
  refine continuous_iff_continuousAt.2 fun k₀ => ?_
  refine continuousAt_of_dominated (bound := fun φ => C * Real.exp ((‖k₀‖ + 1) ^ 2) * Real.exp (C * quadWeight φ))
    (.of_forall fun k => (cG.comp (Continuous.prodMk_left k)).aestronglyMeasurable) ?_ ((integrable_exp_quadWeight hg b C).const_mul _)
    (.of_forall fun φ => (cG.comp (Continuous.prodMk_right φ)).continuousAt)
  have h1 : ∀ᶠ k : X → ℝ in 𝓝 k₀, ‖k‖ < ‖k₀‖ + 1 := (continuous_norm.tendsto k₀).eventually (gt_mem_nhds (by linarith))
  filter_upwards [h1] with k hk
  refine .of_forall fun φ => (hC (φ, k)).trans ?_
  rw [mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) h0
  have h2 : ‖k‖ ^ 2 ≤ (‖k₀‖ + 1) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hk.le 2
  change C * quadWeight φ + 1 * ‖k‖ ^ 2 ≤ _
  linarith

end Mean

/-! ### The conditional mean at a large length -/

variable {M : ObsModel}

private theorem good_boundedContinuous (F : M.Fld × M.Fld →ᵇ ℝ) : Good F :=
  good_of_expGrowth (C := ‖F‖) F.continuous.measurable fun p => (F.norm_coe_le_norm p).trans (le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp (by positivity)))

/-- `E_{t,k}[F]` is continuous at `(∞,0)`. -/
private theorem tendsto_condMean (hM : M.IsAdmissible) (F : M.Fld × M.Fld →ᵇ ℝ) {k : ℝ → M.Fld} (hk : Tendsto k atTop (𝓝 0)) :
    Tendsto (fun t => ∫ p, F p ∂M.fieldEtaLaw (.ofReal t) (k t)) atTop (𝓝 (∫ p, F p ∂M.fieldEtaLaw ⊤ 0)) := by
  have hε := hM.ε_nonneg
  have hε1 : M.ε < 1 := by linarith [hM.ε_le]
  have hg := hM.param.1
  have h0 := hM.s₀_pos
  have key {G : M.Fld × M.Fld → ℝ} (hG : Good G) (cG : Continuous G) :
      Tendsto (fun t => ∫ w, tilt M.g (-M.lam) (cutMatrix M.N M.ε M.lam (.ofReal M.s₀)) G (k t + windowRoot M.N M.ε M.s₀ (.ofReal t) *ᵥ w) ∂stdG (TorusSite M.N)) atTop
        (𝓝 (∫ w, tilt M.g (-M.lam) (cutMatrix M.N M.ε M.lam (.ofReal M.s₀)) G (0 + windowRoot M.N M.ε M.s₀ ⊤ *ᵥ w) ∂stdG (TorusSite M.N))) :=
    tendsto_mean (tilt_data hg (-M.lam) _ hG).2 (continuous_tilt hg _ hG cG) (tendsto_upper M.ε M.s₀) hk
  have h1 := key good_one continuous_const
  have h2 := key (good_boundedContinuous F) F.continuous
  rw [integral_tilt_one hε hε1 hg M.lam h0 le_top] at h1
  have h3 := (h1.inv₀ (tilt_one_pos hg _ _).ne').mul h2
  have e := (integral_pairLaw (N := M.N) hε hε1 hg M.lam h0 (R := ⊤) le_top 0 (good_boundedContinuous F)).2
  change Tendsto _ _ (𝓝 (∫ p, F p ∂torusObsPairLaw M.N M.ε M.g M.lam M.s₀ ⊤ 0))
  rw [e]
  refine h3.congr' ?_
  filter_upwards [eventually_ge_atTop M.s₀] with t ht
  have hR := ENNReal.ofReal_le_ofReal ht
  rw [integral_tilt_one hε hε1 hg M.lam h0 hR]
  exact (integral_pairLaw (N := M.N) hε hε1 hg M.lam h0 hR (k t) (good_boundedContinuous F)).2.symm

/-- **For a bounded continuous function the variance of the conditional mean tends to zero.** -/
theorem tendsto_meanVar (hM : M.IsAdmissible) (F : M.Fld × M.Fld →ᵇ ℝ) : Tendsto (meanVar M ⊤ 0 F) atTop (𝓝 0) := by
  have hε := hM.ε_nonneg
  have hε1 : M.ε < 1 := by linarith [hM.ε_le]
  have hg := hM.param.1
  set c := ∫ p, F p ∂M.fieldEtaLaw ⊤ 0 with hc
  let m : ℝ → M.Fld → ℝ := fun t k => ∫ p, F p ∂M.fieldEtaLaw (.ofReal t) k
  let P := (M.spinLaw ⊤ 0).prod (stdG (TorusSite M.N))
  let H : ℝ → M.Fld × M.Fld → M.Fld := fun t p => M.window t ⊤ *ᵥ p.1 + windowRoot M.N M.ε t ⊤ *ᵥ p.2
  have hμ : IsProbabilityMeasure (M.spinLaw ⊤ 0) := isProbabilityMeasure_ferroLaw hg _ _ _
  have cH (t : ℝ) : Continuous (H t) := by fun_prop
  -- the law of `h_t`
  have hlaw (t : ℝ) (ht : 0 < t) : M.obsLaw t ⊤ 0 = P.map (H t) := by
    have hS : windowRoot M.N M.ε t ⊤ * (windowRoot M.N M.ε t ⊤)ᵀ = M.window t ⊤ := windowRoot_mul hε hε1 ht le_top
    have h1 : (M.spinLaw ⊤ 0).prod ((stdG (TorusSite M.N)).map fun w => windowRoot M.N M.ε t ⊤ *ᵥ w) = P.map fun p => (p.1, windowRoot M.N M.ε t ⊤ *ᵥ p.2) := by
      have h := Measure.map_prod_map (M.spinLaw ⊤ 0) (stdG (TorusSite M.N)) measurable_id (measurable_mulVec (windowRoot M.N M.ε t ⊤))
      rw [Measure.map_id] at h
      exact h
    have h2 := ObsEnergy.torusObsLaw_eq_map (N := M.N) M.ε M.g M.lam t ⊤ 0
    refine h2.trans ?_
    change ((M.spinLaw ⊤ 0).prod (centredGaussian (M.window t ⊤))).map _ = _
    rw [centredGaussian_eq_map_root hS, h1, Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1
    funext p
    simp only [Function.comp_apply, zero_add]
    rfl
  have mm (t : ℝ) (ht : M.s₀ ≤ t) : Measurable (m t) := by
    obtain ⟨κ, _, e, -⟩ := exists_fieldEtaKernel hM ht
    simp only [m, ← e]
    exact (F.continuous.stronglyMeasurable.integral_kernel (κ := κ)).measurable
  have hm (t : ℝ) (k : M.Fld) : |m t k| ≤ ‖F‖ := by
    have := isProbabilityMeasure_fieldEtaLaw hM (.ofReal t) k
    exact (norm_integral_le_of_norm_le_const (.of_forall fun p => F.norm_coe_le_norm p)).trans_eq (by simp)
  have hcF : |c| ≤ ‖F‖ := by
    have := isProbabilityMeasure_fieldEtaLaw hM ⊤ 0
    exact (norm_integral_le_of_norm_le_const (.of_forall fun p => F.norm_coe_le_norm p)).trans_eq (by simp)
  -- the observation tends to zero
  have hH (p : M.Fld × M.Fld) : Tendsto (fun t => H t p) atTop (𝓝 0) := by
    have r := tendsto_lower (N := M.N) M.ε
    have w (x y : TorusSite M.N) : Tendsto (fun t => M.window t ⊤ x y) atTop (𝓝 0) := by
      have h1 : Tendsto (fun t => ∑ z, windowRoot M.N M.ε t ⊤ x z * windowRoot M.N M.ε t ⊤ y z) atTop (𝓝 (∑ _z : TorusSite M.N, (0 : ℝ) * 0)) :=
        tendsto_finsetSum _ fun z _ => (r x z).mul (r y z)
      simp only [mul_zero, Finset.sum_const_zero] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with t ht
      exact congrFun (congrFun (windowRoot_mul (N := M.N) hε hε1 ht (R := ⊤) le_top) x) y
    refine tendsto_pi_nhds.2 fun x => ?_
    have h1 : Tendsto (fun t => ∑ y, M.window t ⊤ x y * p.1 y + ∑ y, windowRoot M.N M.ε t ⊤ x y * p.2 y) atTop (𝓝 (∑ y, 0 * p.1 y + ∑ y, 0 * p.2 y)) :=
      (tendsto_finsetSum _ fun y _ => (w x y).mul_const _).add (tendsto_finsetSum _ fun y _ => (r x y).mul_const _)
    simp only [zero_mul, Finset.sum_const_zero, add_zero] at h1
    exact h1
  have hlim : Tendsto (fun t => ∫ p, (m t (H t p) - c) ^ 2 ∂P) atTop (𝓝 (∫ _p, (0 : ℝ) ∂P)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => (2 * ‖F‖) ^ 2) ?_ (.of_forall fun t => .of_forall fun p => ?_) (integrable_const _) (.of_forall fun p => ?_)
    · filter_upwards [eventually_ge_atTop M.s₀] with t ht
      exact (((mm t ht).comp (cH t).measurable).sub_const c |>.pow_const 2).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (by linarith [hm t (H t p)])) 2
    · have h1 := ((tendsto_condMean hM F (hH p)).sub_const c).pow 2
      rwa [← hc, sub_self, zero_pow two_ne_zero] at h1
  rw [integral_zero] at hlim
  refine squeeze_zero' (.of_forall fun t => meanVar_nonneg F) ?_ hlim
  filter_upwards [eventually_ge_atTop M.s₀] with t ht
  have hP := isProbabilityMeasure_obsLaw hM t ⊤ 0
  have h1 : meanVar M ⊤ 0 F t = Var[fun k => m t k - c; M.obsLaw t ⊤ 0] := (variance_sub_const (mm t ht).aestronglyMeasurable c).symm
  rw [h1]
  refine (variance_le_expectation_sq ((mm t ht).sub_const c).aestronglyMeasurable).trans_eq ?_
  rw [hlaw t (hM.s₀_pos.trans_le ht)]
  exact integral_map (cH t).aemeasurable (((mm t ht).sub_const c).pow_const 2).aestronglyMeasurable

end Phi44Eps.Proofs.ObsVariance
