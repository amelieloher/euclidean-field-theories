module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# GradNormalizedWallLimit: convergence of differentiated integrals (P2:L3188)

A dominated family of integrals which converges together with the derivatives of its integrands
converges with its derivative; and the bounds for a product of site factors.
-/

public section

open MeasureTheory Filter Metric Set
open scoped Topology

namespace SigmaModel.GradNormalizedWallLimit

variable {P Z : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [MeasurableSpace Z] {μ : Measure Z}

/-- The derivative in the parameter of a measurable family is measurable. -/
private theorem aesm_derivative {f : P → Z → ℝ} {f' : Z → P →L[ℝ] ℝ} {u : P} {U : Set P}
    (hU : U ∈ 𝓝 u) (hm : ∀ v ∈ U, AEStronglyMeasurable (f v) μ)
    (hd : ∀ z, HasFDerivAt (fun v => f v z) (f' z) u) : AEStronglyMeasurable f' μ := by
  have happ : ∀ e : P, AEStronglyMeasurable (fun z => f' z e) μ := by
    intro e
    have ht : Tendsto (fun n : ℕ => u + (n : ℝ)⁻¹ • e) atTop (𝓝 u) := by
      have h := (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const e
      rw [zero_smul] at h
      simpa only [add_zero] using tendsto_const_nhds.add h
    obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (ht.eventually hU)
    have hmk : ∀ n : ℕ, AEStronglyMeasurable
        (fun z => ((n + n₀ : ℕ) : ℝ) • (f (u + ((n + n₀ : ℕ) : ℝ)⁻¹ • e) z - f u z)) μ :=
      fun n => ((hm _ (hn₀ (n + n₀) (Nat.le_add_left _ _))).sub
        (hm u (mem_of_mem_nhds hU))).const_smul (((n + n₀ : ℕ) : ℝ))
    refine aestronglyMeasurable_of_tendsto_ae atTop hmk (Eventually.of_forall fun z => ?_)
    have hline : HasDerivAt (fun t : ℝ => f (u + t • e) z) (f' z e) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => u + t • e) e 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add u
      have h2 : HasFDerivAt (fun v => f v z) (f' z) (u + (0 : ℝ) • e) := by
        rw [zero_smul, add_zero]
        exact hd z
      exact h2.comp_hasDerivAt (0 : ℝ) h1
    have hs := hline.tendsto_slope_zero_right
    simp only [zero_add, zero_smul, add_zero] at hs
    have hn : Tendsto (fun n : ℕ => ((n + n₀ : ℕ) : ℝ)⁻¹) atTop (𝓝[>] 0) := by
      refine tendsto_inv_atTop_nhdsGT_zero.comp
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat n₀))
    have h3 := hs.comp hn
    refine h3.congr fun n => ?_
    simp only [Function.comp_apply, inv_inv]
  let B := Module.finBasis ℝ P
  have he : f' = fun z => ∑ i, f' z (B i) • (B.coord i).toContinuousLinearMap := by
    funext z
    ext v
    have h := congrArg (f' z) (B.sum_repr v)
    rw [map_sum] at h
    simp only [sum_apply, smul_apply, LinearMap.coe_toContinuousLinearMap',
      Module.Basis.coord_apply, smul_eq_mul]
    rw [← h]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]
  rw [he]
  exact Finset.aestronglyMeasurable_fun_sum _ fun i _ => (happ (B i)).smul_const _

/-- Values and derivatives of dominated integrals converge together. -/
theorem tendsto_integral_and_derivative {G : ℕ → P → Z → ℝ} {Gl : P → Z → ℝ}
    {D : ℕ → P → Z → P →L[ℝ] ℝ} {Dl : P → Z → P →L[ℝ] ℝ} {u₀ : P} {r : ℝ} (hr : 0 < r)
    {bound : Z → ℝ} (hbi : Integrable bound μ) {m₀ : ℕ}
    (hm : ∀ m ≥ m₀, ∀ u ∈ ball u₀ r, AEStronglyMeasurable (G m u) μ)
    (hml : ∀ u ∈ ball u₀ r, AEStronglyMeasurable (Gl u) μ)
    (hd : ∀ m ≥ m₀, ∀ u ∈ ball u₀ r, ∀ z, HasFDerivAt (fun v => G m v z) (D m u z) u)
    (hdl : ∀ u ∈ ball u₀ r, ∀ z, HasFDerivAt (fun v => Gl v z) (Dl u z) u)
    (hb : ∀ m ≥ m₀, ∀ u ∈ ball u₀ r, ∀ z, ‖G m u z‖ ≤ bound z ∧ ‖D m u z‖ ≤ bound z)
    (hbl : ∀ u ∈ ball u₀ r, ∀ z, ‖Gl u z‖ ≤ bound z ∧ ‖Dl u z‖ ≤ bound z)
    (hlim : ∀ z, Tendsto (fun m => G m u₀ z) atTop (𝓝 (Gl u₀ z)))
    (hdlim : ∀ z, Tendsto (fun m => D m u₀ z) atTop (𝓝 (Dl u₀ z))) :
    Tendsto (fun m => ∫ z, G m u₀ z ∂μ) atTop (𝓝 (∫ z, Gl u₀ z ∂μ)) ∧
      ∃ (L : ℕ → P →L[ℝ] ℝ) (Ll : P →L[ℝ] ℝ),
        (∀ m ≥ m₀, HasFDerivAt (fun u => ∫ z, G m u z ∂μ) (L m) u₀) ∧
        HasFDerivAt (fun u => ∫ z, Gl u z ∂μ) Ll u₀ ∧ Tendsto L atTop (𝓝 Ll) := by
  have h0 : u₀ ∈ ball u₀ r := mem_ball_self hr
  have hU : ball u₀ r ∈ 𝓝 u₀ := ball_mem_nhds _ hr
  have hint : ∀ (H : P → Z → ℝ), (∀ u ∈ ball u₀ r, AEStronglyMeasurable (H u) μ) →
      (∀ u ∈ ball u₀ r, ∀ z, ‖H u z‖ ≤ bound z) → ∀ (H' : P → Z → P →L[ℝ] ℝ),
      (∀ u ∈ ball u₀ r, ∀ z, HasFDerivAt (fun v => H v z) (H' u z) u) →
      (∀ u ∈ ball u₀ r, ∀ z, ‖H' u z‖ ≤ bound z) →
      HasFDerivAt (fun u => ∫ z, H u z ∂μ) (∫ z, H' u₀ z ∂μ) u₀ := by
    intro H h1 h2 H' h3 h4
    exact hasFDerivAt_integral_of_dominated_of_fderiv_le (bound := bound) hU
      (eventually_of_mem hU h1) (hbi.mono' (h1 u₀ h0) (Eventually.of_forall (h2 u₀ h0)))
      (aesm_derivative hU h1 (h3 u₀ h0))
      (Eventually.of_forall fun z u hu => h4 u hu z) hbi
      (Eventually.of_forall fun z u hu => h3 u hu z)
  refine ⟨?_, fun m => ∫ z, D m u₀ z ∂μ, ∫ z, Dl u₀ z ∂μ,
    fun m hmm => hint (G m) (hm m hmm) (fun u hu z => (hb m hmm u hu z).1) (D m) (hd m hmm)
      (fun u hu z => (hb m hmm u hu z).2),
    hint Gl hml (fun u hu z => (hbl u hu z).1) Dl hdl (fun u hu z => (hbl u hu z).2), ?_⟩
  · exact tendsto_integral_filter_of_dominated_convergence bound
      (eventually_atTop.2 ⟨m₀, fun m hmm => hm m hmm u₀ h0⟩)
      (eventually_atTop.2 ⟨m₀, fun m hmm => Eventually.of_forall fun z => (hb m hmm u₀ h0 z).1⟩)
      hbi (Eventually.of_forall hlim)
  · exact tendsto_integral_filter_of_dominated_convergence bound
      (eventually_atTop.2 ⟨m₀, fun m hmm => aesm_derivative hU (hm m hmm) (hd m hmm u₀ h0)⟩)
      (eventually_atTop.2 ⟨m₀, fun m hmm => Eventually.of_forall fun z => (hb m hmm u₀ h0 z).2⟩)
      hbi (Eventually.of_forall hdlim)

/-! ## Products of site factors -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The derivative of `A u * ∏ x, φ (s x u)`. -/
@[expose] noncomputable def productDerivative (φ : ℝ → ℝ) (a : ℝ) (A' : P →L[ℝ] ℝ)
    (s : ι → ℝ) (s' : ι → P →L[ℝ] ℝ) : P →L[ℝ] ℝ :=
  a • ∑ x, (∏ y ∈ Finset.univ.erase x, φ (s y)) • (deriv φ (s x) • s' x) +
    (∏ x, φ (s x)) • A'

omit [FiniteDimensional ℝ P] in
theorem hasFDerivAt_product {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ) {A : P → ℝ} {A' : P →L[ℝ] ℝ}
    {s : ι → P → ℝ} {s' : ι → P →L[ℝ] ℝ} {u : P} (hA : HasFDerivAt A A' u)
    (hs : ∀ x, HasFDerivAt (s x) (s' x) u) :
    HasFDerivAt (fun v => A v * ∏ x, φ (s x v))
      (productDerivative φ (A u) A' (fun x => s x u) s') u := by
  have h : ∀ x ∈ Finset.univ, HasFDerivAt (fun v => φ (s x v)) (deriv φ (s x u) • s' x) u :=
    fun x _ => (hφ (s x u)).hasDerivAt.comp_hasFDerivAt u (hs x)
  exact hA.mul (HasFDerivAt.finsetProd h)

omit [FiniteDimensional ℝ P] in
/-- The size of a product of decaying site factors and of its derivative. -/
theorem norm_product_le {φ : ℝ → ℝ} {C lam : ℝ} (hC : 0 ≤ C) (hlam : 0 ≤ lam)
    (hφ : ∀ t, |φ t| ≤ C * Real.exp (-(lam * t)) ∧ |deriv φ t| ≤ C * Real.exp (-(lam * t)))
    {a a₁ b₁ : ℝ} {A' : P →L[ℝ] ℝ} {s q : ι → ℝ} {s' : ι → P →L[ℝ] ℝ}
    (ha : |a| ≤ a₁) (hA : ‖A'‖ ≤ a₁) (hs : ∀ x, q x ≤ s x) (hs' : ∀ x, ‖s' x‖ ≤ b₁) :
    ‖a * ∏ x, φ (s x)‖ ≤ a₁ * (C ^ Fintype.card ι * Real.exp (-(lam * ∑ x, q x))) ∧
      ‖productDerivative φ a A' s s'‖ ≤ a₁ * (1 + Fintype.card ι * b₁) *
        (C ^ Fintype.card ι * Real.exp (-(lam * ∑ x, q x))) := by
  set E := C ^ Fintype.card ι * Real.exp (-(lam * ∑ x, q x)) with hE
  have ha₁ : 0 ≤ a₁ := (abs_nonneg _).trans ha
  have hE0 : 0 ≤ E := mul_nonneg (pow_nonneg hC _) (Real.exp_pos _).le
  have hprod : ∀ g : ι → ℝ, (∀ x, |g x| ≤ C * Real.exp (-(lam * s x))) → |∏ x, g x| ≤ E := by
    intro g hg
    rw [Finset.abs_prod]
    refine (Finset.prod_le_prod₀ (fun x _ => abs_nonneg _) fun x _ => hg x).trans ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← Real.exp_sum]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (pow_nonneg hC _)
    rw [Finset.sum_neg_distrib, ← Finset.mul_sum, neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hs x) hlam
  have h0 : |∏ x, φ (s x)| ≤ E := hprod _ fun x => (hφ _).1
  refine ⟨?_, ?_⟩
  · rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul ha h0 (abs_nonneg _) ha₁
  have h1 : ∀ x, ‖(∏ y ∈ Finset.univ.erase x, φ (s y)) • (deriv φ (s x) • s' x)‖ ≤ E * b₁ := by
    intro x
    rw [smul_smul, norm_smul, Real.norm_eq_abs]
    refine mul_le_mul ?_ (hs' x) (norm_nonneg _) hE0
    have h2 := hprod (Function.update (fun y => φ (s y)) x (deriv φ (s x))) fun y => by
      by_cases h : y = x
      · subst h
        rw [Function.update_self]
        exact (hφ _).2
      · rw [Function.update_of_ne h]
        exact (hφ _).1
    rwa [Finset.prod_update_of_mem (Finset.mem_univ x), mul_comm,
      Finset.sdiff_singleton_eq_erase] at h2
  refine (norm_add_le _ _).trans ?_
  have h3 : ‖a • ∑ x, (∏ y ∈ Finset.univ.erase x, φ (s y)) • (deriv φ (s x) • s' x)‖ ≤
      a₁ * (Fintype.card ι * (E * b₁)) := by
    rw [norm_smul, Real.norm_eq_abs]
    refine mul_le_mul ha ?_ (norm_nonneg _) ha₁
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun x _ => h1 x).trans_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h4 : ‖(∏ x, φ (s x)) • A'‖ ≤ E * a₁ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul h0 hA (norm_nonneg _) hE0
  refine (add_le_add h3 h4).trans_eq ?_
  ring

end SigmaModel.GradNormalizedWallLimit
