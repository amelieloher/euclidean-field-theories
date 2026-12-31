module

public import Phi44.Statements.Foundations.S8b.FlowDomain
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Differentiating the step integral in the bare mass (paper line 2213)

The unnormalised densities are positive, decreasing, and convex as functions
of the bare mass. A secant bound supplies an integrable majorant for the
derivative of each conditional density.
-/

open Filter MeasureTheory
open scoped Topology Matrix

namespace Phi44.Proofs

private theorem zstep_convex_mul {f g : ℝ → ℝ}
    (hf : ConvexOn ℝ Set.univ f) (hg : ConvexOn ℝ Set.univ g)
    (hf₀ : ∀ l, 0 ≤ f l) (hg₀ : ∀ l, 0 ≤ g l)
    (hf₁ : Antitone f) (hg₁ : Antitone g) :
    ConvexOn ℝ Set.univ (fun l => f l * g l) := by
  refine ⟨convex_univ, ?_⟩
  intro x hx y hy a c ha hc hac
  simp only [smul_eq_mul] at *
  have hcov : 0 ≤ (f x - f y) * (g x - g y) := by
    rcases le_total x y with hxy | hyx
    · exact mul_nonneg (sub_nonneg.mpr (hf₁ hxy)) (sub_nonneg.mpr (hg₁ hxy))
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hf₁ hyx)) (sub_nonpos.mpr (hg₁ hyx))
  calc
    f (a * x + c * y) * g (a * x + c * y) ≤ (a * f x + c * f y) * (a * g x + c * g y) :=
      mul_le_mul (hf.2 hx hy ha hc hac) (hg.2 hx hy ha hc hac) (hg₀ _) (add_nonneg (mul_nonneg ha (hf₀ _)) (mul_nonneg hc (hf₀ _)))
    _ = a * (f x * g x) + c * (f y * g y) - a * c * ((f x - f y) * (g x - g y)) := by
      linear_combination (a * f x * g x + c * f y * g y) * hac
    _ ≤ _ := sub_le_self _ (mul_nonneg (mul_nonneg ha hc) hcov)

private theorem zstep_integral_mass_shape {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {F : ℝ → Ω → ℝ} (hi : ∀ l, Integrable (F l) μ)
    (hc : ∀ x, ConvexOn ℝ Set.univ (fun l => F l x))
    (ha : ∀ x, Antitone (fun l => F l x)) :
    ConvexOn ℝ Set.univ (fun l => ∫ x, F l x ∂μ) ∧ Antitone (fun l => ∫ x, F l x ∂μ) := by
  constructor
  · refine ⟨convex_univ, ?_⟩
    intro x hx y hy a c ha₀ hc₀ hac
    simp only [smul_eq_mul]
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add]
    · exact integral_mono (hi _) (((hi x).const_mul a).add ((hi y).const_mul c))
        (fun z => (hc z).2 hx hy ha₀ hc₀ hac)
    · exact (hi x).const_mul a
    · exact (hi y).const_mul c
  · intro l l' hll
    exact integral_mono (hi l') (hi l) (fun x => ha x hll)

private theorem zstep_site_mass_shape (u g : ℝ) (hg : 0 < g) :
    ConvexOn ℝ Set.univ (fun l => Real.exp (-singleSitePotential l g u)) ∧
      Antitone (fun l => Real.exp (-singleSitePotential l g u)) := by
  let F (l s : ℝ) := Real.exp (-32 * (s - u) ^ 2 - l / 2 * s ^ 2 - g / 4 * s ^ 4)
  have hi (l : ℝ) : Integrable (F l) := by
    let A := |l| / 2 + 1
    have major := (integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 by norm_num)).const_mul
      (Real.exp (A ^ 2 / g))
    apply major.mono' (by dsimp [F]; fun_prop)
    filter_upwards with s
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _), ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hsq : 0 ≤ (g * s ^ 2 / 2 - A) ^ 2 / g := div_nonneg (sq_nonneg _) hg.le
    have heq : (g * s ^ 2 / 2 - A) ^ 2 / g = g / 4 * s ^ 4 - A * s ^ 2 + A ^ 2 / g := by
      field_simp
      ring
    rw [heq] at hsq
    have hmass := mul_nonneg (neg_abs_le l |> sub_nonneg.mpr) (sq_nonneg s)
    dsimp [A] at hsq
    nlinarith only [hsq, hmass, sq_nonneg (s - u)]
  have heq (l : ℝ) : Real.exp (-singleSitePotential l g u) = ∫ s, F l s := by
    unfold singleSitePotential
    rw [neg_neg]
    exact Real.exp_log (integral_exp_pos (hi l))
  simp_rw [heq]
  apply zstep_integral_mass_shape hi
  · intro s
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ a c ha hc hac
    simp only [F, smul_eq_mul]
    have he :
        -32 * (s - u) ^ 2 - (a * x + c * y) / 2 * s ^ 2 - g / 4 * s ^ 4 =
          a * (-32 * (s - u) ^ 2 - x / 2 * s ^ 2 - g / 4 * s ^ 4) +
            c * (-32 * (s - u) ^ 2 - y / 2 * s ^ 2 - g / 4 * s ^ 4) := by
      linear_combination (32 * (s - u) ^ 2 + g / 4 * s ^ 4) * hac
    rw [he]
    exact convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) ha hc hac
  · intro s a c hac
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_nonneg (sub_nonneg.mpr hac) (sq_nonneg s)]

private theorem zstep_first_mass_shape (N : ℕ) [NeZero N] (g : ℝ) (hg : 0 < g) (φ : TorusField N) :
    ConvexOn ℝ Set.univ (fun l => Real.exp (-firstEnergy N l g φ)) ∧
      Antitone (fun l => Real.exp (-firstEnergy N l g φ)) := by
  classical
  let U (x : TorusSite N) (l : ℝ) := Real.exp (-singleSitePotential l g (φ x))
  have hs (s : Finset (TorusSite N)) :
      ConvexOn ℝ Set.univ (fun l => ∏ x ∈ s, U x l) ∧ Antitone (fun l => ∏ x ∈ s, U x l) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty]
      exact ⟨convexOn_const 1 convex_univ, fun _ _ _ => le_rfl⟩
    | insert x s hx ih =>
      have h := zstep_site_mass_shape (φ x) g hg
      simp only [Finset.prod_insert hx]
      exact ⟨zstep_convex_mul h.1 ih.1 (fun _ => Real.exp_nonneg _)
        (fun _ => Finset.prod_nonneg fun _ _ => Real.exp_nonneg _) h.2 ih.2,
        fun l l' hll => mul_le_mul (h.2 hll) (ih.2 hll) (Finset.prod_nonneg fun _ _ => Real.exp_nonneg _)
          (Real.exp_nonneg _)⟩
  have heq (l : ℝ) : Real.exp (-firstEnergy N l g φ) =
      Real.exp (-(1 / 2 * φ ⬝ᵥ ((-laplacian N * (smoothing N)⁻¹) *ᵥ φ))) * ∏ x, U x l := by
    unfold firstEnergy
    rw [neg_add, Real.exp_add, ← Finset.sum_neg_distrib, Real.exp_sum]
  simp_rw [heq]
  exact ⟨(hs Finset.univ).1.smul (Real.exp_nonneg _),
    fun _ _ hll => mul_le_mul_of_nonneg_left ((hs Finset.univ).2 hll) (Real.exp_nonneg _)⟩

private theorem zstep_kernel_mass_shape {b N : ℕ} [NeZero b] [NeZero N]
    {H : ℝ → TorusField (b * N) → ℝ} (φ' : TorusField N) (φ : TorusField (b * N))
    (hc : ConvexOn ℝ Set.univ (fun l => Real.exp (-H l φ)))
    (ha : Antitone (fun l => Real.exp (-H l φ))) :
    ConvexOn ℝ Set.univ (fun l => stepKernel b N (H l) φ' φ) ∧
      Antitone (fun l => stepKernel b N (H l) φ' φ) := by
  simp only [stepKernel, sub_eq_add_neg, Real.exp_add]
  let d := Real.exp (-(1 / 2 * ∑ y, ((blockAvg b N *ᵥ φ) y - φ' y) ^ 2))
  change ConvexOn ℝ Set.univ (fun l => Real.exp (-H l φ) * d) ∧
    Antitone (fun l => Real.exp (-H l φ) * d)
  simpa only [smul_eq_mul, mul_comm _ d] using
    And.intro (hc.smul (show 0 ≤ d from Real.exp_nonneg _))
      (show Antitone (fun l => d * Real.exp (-H l φ)) from
        fun _ _ hll => mul_le_mul_of_nonneg_left (ha hll) (Real.exp_nonneg _))

private theorem zstep_flow_mass_shape (h : FlowDomain.Stmt) (b Q M : ℕ) [NeZero b] [NeZero Q]
    (g : ℝ) (hg : 0 < g) (m : ℕ) (hm : m ≤ M) (φ : TorusField (levelSide Q b M m)) :
    ConvexOn ℝ Set.univ (fun l => Real.exp (-flowEnergy b Q M l g m φ)) ∧
      Antitone (fun l => Real.exp (-flowEnergy b Q M l g m φ)) := by
  induction m with
  | zero => exact zstep_first_mass_shape _ g hg φ
  | succ m ih =>
    let N := levelSide Q b M (m + 1)
    let H (l : ℝ) := stepEnergy b Q M l g m
    let F (l : ℝ) := stepKernel b N (H l) φ
    have hi (l : ℝ) : Integrable (F l) := (h b Q M l g hg).2.2.2 m hm φ
    have heq (l : ℝ) : Real.exp (-flowEnergy b Q M l g (m + 1) φ) = ∫ ψ, F l ψ := by
      rw [flowEnergy_succ b Q M l g m hm,
        rgStep_eq_neg_log_integral_stepKernel b N (H l) ((h b Q M l g hg).2.2.2 m hm) φ,
        neg_neg]
      exact Real.exp_log (integral_exp_pos (hi l))
    simp_rw [heq]
    have hshape ψ :
        ConvexOn ℝ Set.univ (fun l => F l ψ) ∧ Antitone (fun l => F l ψ) := by
      have hh := ih (Nat.le_of_succ_le hm) (ψ ∘ siteCast (levelSide_succ Q b M m hm))
      have he (l : ℝ) : H l ψ = flowEnergy b Q M l g m (ψ ∘ siteCast (levelSide_succ Q b M m hm)) :=
        congrFun (stepEnergy_eq b Q M l g m hm) ψ
      simp_rw [← he] at hh
      exact zstep_kernel_mass_shape φ ψ hh.1 hh.2
    exact zstep_integral_mass_shape hi (fun ψ => (hshape ψ).1) (fun ψ => (hshape ψ).2)

/-- The flow derivative and its finite remainder transfer to the fine side
of a step. -/
public theorem zstep_stepDerivative_domain (h : FlowBareDerivative.Stmt)
    (b Q M : ℕ) [NeZero b] [NeZero Q] {g : ℝ} (hg : 0 < g) (m : ℕ) (hm : m + 1 ≤ M)
    (mass ϱ' ν t : ℝ) (hϱ' : 0 < ϱ') (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2)
    (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    (∀ φ, DifferentiableAt ℝ (fun l => stepEnergy b Q M l g m φ) mass) ∧
    ∃ ε : ℝ, DerivRemainderLE b m (b * levelSide Q b M (m + 1)) ϱ' ν t
      (bareDeriv b m (fun l => stepEnergy b Q M l g m) mass) ε := by
  let H (l : ℝ) := flowEnergy b Q M l g m
  have hb := h b Q M mass g hg m (Nat.le_of_succ_le hm)
  let eqN := levelSide_succ Q b M m hm
  have he (l : ℝ) := stepEnergy_eq b Q M l g m hm
  constructor
  · intro φ
    simp_rw [he]
    exact hb.1 (φ ∘ siteCast eqN)
  · obtain ⟨ε, hε⟩ := hb.2 ϱ' hϱ' ν hν t ht
    refine ⟨ε, ?_⟩
    have heq : bareDeriv b m (fun l => stepEnergy b Q M l g m) mass =
        transportEnergy eqN (bareDeriv b m H mass) := by
      funext φ
      simp_rw [bareDeriv, transportEnergy, he]
      rfl
    rw [heq]
    have htransport : ∀ (K K' : ℕ) [NeZero K] [NeZero K'] (e : K = K')
        (F : TorusField K → ℝ), DerivRemainderLE b m K ϱ' ν t F ε →
        DerivRemainderLE b m K' ϱ' ν t (transportEnergy e F) ε := by
      intro K K' _ _ e F hF
      subst K'
      exact hF
    exact htransport _ _ eqN _ hε

/-- At every coarse field, the bare derivative of the next energy is the
conditional mean of the previous bare derivative, scaled by (b^{-2}). -/
public theorem zstep_bareDeriv_succ (h : FlowDomain.Stmt) (h' : FlowBareDerivative.Stmt)
    (b Q M : ℕ) [NeZero b] [NeZero Q] {g : ℝ} (hg : 0 < g)
    (m : ℕ) (hm : m + 1 ≤ M) (mass : ℝ) (φ' : TorusField (levelSide Q b M (m + 1))) :
    let H (l : ℝ) := stepEnergy b Q M l g m
    Integrable (bareDeriv b m H mass) (conditionalLaw b (H mass) φ') ∧
    bareDeriv b (m + 1) (fun l => flowEnergy b Q M l g (m + 1)) mass φ' =
      ((b : ℝ) ^ 2)⁻¹ * ∫ φ, bareDeriv b m H mass φ ∂conditionalLaw b (H mass) φ' := by
  dsimp only
  let N := levelSide Q b M (m + 1)
  let H (l : ℝ) := stepEnergy b Q M l g m
  let V (l : ℝ) := conditionalPotential b (H l) φ'
  let F (l : ℝ) := stepKernel b N (H l) φ'
  let F' (l : ℝ) (φ : TorusField (b * N)) := -(deriv (fun u => H u φ) l) * F l φ
  have hi (l : ℝ) : Integrable (F l) := (h b Q M l g hg).2.2.2 m hm φ'
  have hexp (l : ℝ) (φ : TorusField (b * N)) : F l φ = Real.exp (-V l φ) :=
    stepKernel_eq_exp_neg_conditionalPotential b (H l) φ' φ
  have hshape (φ : TorusField (b * N)) :
      ConvexOn ℝ Set.univ (fun l => F l φ) ∧ Antitone (fun l => F l φ) := by
    have hh := zstep_flow_mass_shape h b Q M g hg m (Nat.le_of_succ_le hm)
      (φ ∘ siteCast (levelSide_succ Q b M m hm))
    have he (l : ℝ) : H l φ = flowEnergy b Q M l g m (φ ∘ siteCast (levelSide_succ Q b M m hm)) :=
      congrFun (stepEnergy_eq b Q M l g m hm) φ
    simp_rw [← he] at hh
    exact zstep_kernel_mass_shape φ' φ hh.1 hh.2
  have hdom (l : ℝ) := zstep_stepDerivative_domain h' b Q M hg m hm l 1 1 1
    (by norm_num) (by norm_num [Set.mem_Icc]) (by norm_num [Set.mem_Ioc])
  have hd (l : ℝ) (φ : TorusField (b * N)) : HasDerivAt (fun u => F u φ) (F' l φ) l := by
    simp_rw [hexp]
    have hh : HasDerivAt (fun u => V u φ) (deriv (fun u => H u φ) l) l :=
      ((hdom l).1 φ).hasDerivAt.add_const
        (1 / 2 * ∑ y, ((blockAvg b N *ᵥ φ) y - φ' y) ^ 2)
    rw [show F' l φ = -(deriv (fun u => H u φ) l) * Real.exp (-V l φ) by
      rw [← hexp]]
    rw [mul_comm]
    exact hh.neg.exp
  have hb : (0 : ℝ) < b := by exact_mod_cast NeZero.pos b
  have hscale : ((b : ℝ) ^ m)⁻¹ ^ 2 ≠ 0 := by positivity
  have hmeas : AEStronglyMeasurable (F' mass) := by
    obtain ⟨ε, hε⟩ := (hdom mass).2
    have hs := (hε.contDiff (b := b) (m := m) (N := b * N)).continuous.aestronglyMeasurable (μ := volume)
    have hd' : AEStronglyMeasurable (fun φ => deriv (fun l => H l φ) mass) := by
      have heq : (((b : ℝ) ^ m)⁻¹ ^ 2)⁻¹ • bareDeriv b m H mass =
          (fun φ => deriv (fun l => H l φ) mass) := by
        funext φ
        simp only [Pi.smul_apply, smul_eq_mul, bareDeriv, ← mul_assoc, inv_mul_cancel₀ hscale, one_mul]
      exact heq ▸ hs.const_smul (((b : ℝ) ^ m)⁻¹ ^ 2)⁻¹
    exact hd'.neg.mul (hi mass).1
  have hbound (φ : TorusField (b * N)) (l : ℝ) (hl : l ∈ Set.Ioo (mass - 1) (mass + 1)) :
      ‖F' l φ‖ ≤ F (mass - 2) φ := by
    have hlt : mass - 2 < l := by linarith [hl.1]
    have hn := (hshape φ).2.deriv_nonpos (x := l)
    have hsec := (hshape φ).1.slope_le_deriv (Set.mem_univ _) (Set.mem_univ _) hlt
      (hd l φ).differentiableAt
    rw [(hd l φ).deriv] at hn hsec
    rw [slope_def_field] at hsec
    have hh := (div_le_iff₀ (sub_pos.mpr hlt)).1 hsec
    have hpos : 0 ≤ F l φ := Real.exp_nonneg _
    rw [Real.norm_eq_abs, abs_of_nonpos hn]
    nlinarith only [hh, hpos, mul_nonneg (neg_nonneg.mpr hn)
      (show 0 ≤ l - (mass - 2) - 1 by linarith [hl.1])]
  obtain ⟨hdi, hhas⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Ioo_mem_nhds (by linarith : mass - 1 < mass) (by linarith : mass < mass + 1))
    (Eventually.of_forall fun l => (hi l).1) (hi mass) hmeas
    (ae_of_all _ hbound) (hi (mass - 2)) (ae_of_all _ fun φ l _ => hd l φ)
  have hz : 0 < ∫ φ, F mass φ := integral_exp_pos (hi mass)
  have hrg (l : ℝ) : flowEnergy b Q M l g (m + 1) φ' = -Real.log (∫ φ, F l φ) := by
    rw [flowEnergy_succ b Q M l g m hm]
    rfl
  have ht := (hhas.log hz.ne').neg
  have hrgeq : (fun l : ℝ => flowEnergy b Q M l g (m + 1) φ') =
      (fun l : ℝ => -Real.log (∫ φ, F l φ)) := funext hrg
  have htd : HasDerivAt (fun l => flowEnergy b Q M l g (m + 1) φ')
      (-(∫ φ, F' mass φ) / (∫ φ, F mass φ)) mass := by
    rw [hrgeq]
    rw [neg_div]
    exact ht
  have he : ∫ φ, deriv (fun l => H l φ) mass ∂conditionalLaw b (H mass) φ' =
      -(∫ φ, F' mass φ) / (∫ φ, F mass φ) := by
    rw [conditionalLaw, gibbsLaw, integral_tilted, ← integral_neg, ← integral_div]
    apply integral_congr_ae
    filter_upwards with φ
    change (Real.exp (-V mass φ) / (∫ ψ, Real.exp (-V mass ψ))) *
      deriv (fun l => H l φ) mass = -(F' mass φ) / (∫ ψ, F mass ψ)
    simp_rw [← hexp]
    dsimp [F']
    ring
  have hint : Integrable (fun φ => deriv (fun l => H l φ) mass) (conditionalLaw b (H mass) φ') := by
    have hi' : Integrable (fun φ => Real.exp (-V mass φ)) := by simp_rw [← hexp]; exact hi mass
    apply (integrable_tilted_iff hi' _).2
    apply hdi.neg.congr
    filter_upwards with φ
    change -(F' mass φ) = Real.exp (-V mass φ) * deriv (fun l => H l φ) mass
    rw [← hexp]
    dsimp [F']
    ring
  refine ⟨hint.const_mul _, ?_⟩
  change ((b : ℝ) ^ (m + 1))⁻¹ ^ 2 *
      deriv (fun l => flowEnergy b Q M l g (m + 1) φ') mass =
    ((b : ℝ) ^ 2)⁻¹ * ∫ φ, ((b : ℝ) ^ m)⁻¹ ^ 2 *
      deriv (fun l => H l φ) mass ∂conditionalLaw b (H mass) φ'
  rw [htd.deriv, integral_const_mul, he, pow_succ' _ m, mul_inv]
  ring

end Phi44.Proofs
