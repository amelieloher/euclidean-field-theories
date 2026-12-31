module

public import SigmaModel.Proofs.Bg.Sphere.Group.Uniform
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! # Integration by parts on one factor of a product of unit spheres

For a finite set of sites, a site `x₀`, a unit vector `e` and a function `W` which is `C¹` where
all spins are nonzero, the integral over the product of uniform measures of the derivative of `W`
along the tangential gradient of `q ↦ ⟪e, q x₀⟫` is `(n - 1)` times the integral of
`⟪e, q x₀⟫ W`.  Used for `CalCancelFirstDerivative`. -/

public section

namespace SigmaModel.CalCancelFirstDerivative

open MeasureTheory Set Metric
open scoped RealInnerProductSpace Topology

variable {n : ℕ}

/-- The configurations with all spins nonzero. -/
theorem isOpen_nonzero {X : Type*} [Finite X] :
    IsOpen {u : X → Amb n | ∀ x, u x ≠ 0} := by
  have : {u : X → Amb n | ∀ x, u x ≠ 0} = ⋂ x, {u | u x ≠ 0} := by
    ext u
    simp
  rw [this]
  exact isOpen_iInter_of_finite fun x => isOpen_ne_fun (continuous_apply x) continuous_const

/-- A sphere configuration in the ambient space has all spins nonzero. -/
theorem coe_nonzero {X : Type*} (q : Config X n) (x : X) : (q x : Amb n) ≠ 0 :=
  ne_zero_of_mem_unit_sphere (q x)

/-- A function continuous on the nonzero configurations is integrable over the spheres. -/
theorem integrable_sphere {X : Type*} [Fintype X] (hn : 0 < n) {E : Type*}
    [NormedAddCommGroup E] {F : (X → Amb n) → E}
    (hF : ContinuousOn F {u : X → Amb n | ∀ x, u x ≠ 0}) :
    Integrable (fun q : Config X n => F (fun x => (q x : Amb n))) (productUnif X n) := by
  have : IsProbabilityMeasure (sphUnif n) := isProbabilityMeasure_sphUnif hn
  have : IsProbabilityMeasure (productUnif X n) := by
    unfold productUnif
    infer_instance
  have hc : Continuous (fun q : Config X n => F (fun x => (q x : Amb n))) :=
    hF.comp_continuous (by fun_prop) fun q x => coe_nonzero q x
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The moving unit vector of the rotation. -/
private noncomputable def turnAxis (a b : Amb n) (θ : ℝ) : Amb n :=
  Real.cos (θ / 2) • a + Real.sin (θ / 2) • b

/-- The rotation by `θ` in the plane of `a` and `b`, as a composition of two reflections. -/
private noncomputable def turn (a b : Amb n) (θ : ℝ) : Amb n ≃ₗᵢ[ℝ] Amb n :=
  (ℝ ∙ a)ᗮ.reflection.trans ((ℝ ∙ turnAxis a b θ)ᗮ.reflection)

private theorem reflection_unit {u : Amb n} (hu : ‖u‖ = 1) (x : Amb n) :
    (ℝ ∙ u)ᗮ.reflection x = x - (2 * ⟪u, x⟫) • u := by
  rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply, hu]
  simp only [RCLike.ofReal_one, one_pow, div_one, neg_sub]
  rw [two_smul, two_mul, add_smul]

/-- The explicit formula for the rotated vector. -/
private noncomputable def turnFormula (a b x : Amb n) (θ : ℝ) : Amb n :=
  x + (((Real.cos θ - 1) * ⟪a, x⟫ - Real.sin θ * ⟪b, x⟫) • a
    + (Real.sin θ * ⟪a, x⟫ + (Real.cos θ - 1) * ⟪b, x⟫) • b)

private theorem turn_apply {a b : Amb n} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a, b⟫ = 0)
    (θ : ℝ) (x : Amb n) : turn a b θ x = turnFormula a b x θ := by
  have hba : ⟪b, a⟫ = 0 := by rw [real_inner_comm, hab]
  have haa : ⟪a, a⟫ = 1 := by rw [real_inner_self_eq_norm_sq, ha, one_pow]
  have hbb : ⟪b, b⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hb, one_pow]
  have hu : ‖turnAxis a b θ‖ = 1 := by
    have h : ‖turnAxis a b θ‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [turnAxis, inner_add_left, inner_add_right, real_inner_smul_left,
        real_inner_smul_right, haa, hbb, hab, hba]
      linear_combination Real.cos_sq_add_sin_sq (θ / 2)
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h
  have hc : Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 - 1 := by
    rw [← Real.cos_two_mul]
    ring_nf
  have hs : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    rw [← Real.sin_two_mul]
    ring_nf
  have h2 : Real.sin (θ / 2) ^ 2 = 1 - Real.cos (θ / 2) ^ 2 := by
    linear_combination Real.cos_sq_add_sin_sq (θ / 2)
  change (ℝ ∙ turnAxis a b θ)ᗮ.reflection ((ℝ ∙ a)ᗮ.reflection x) = _
  rw [reflection_unit ha, reflection_unit hu, turnFormula, hc, hs]
  simp only [turnAxis, inner_sub_right, inner_add_left, real_inner_smul_left,
    real_inner_smul_right, haa, hba]
  match_scalars
  · ring
  · ring
  · linear_combination (-2 * ⟪b, x⟫) * h2

private theorem turnFormula_zero (a b x : Amb n) : turnFormula a b x 0 = x := by
  simp [turnFormula]

/-- The velocity of the rotated vector. -/
private noncomputable def turnDeriv (a b x : Amb n) (θ : ℝ) : Amb n :=
  (-Real.sin θ * ⟪a, x⟫ - Real.cos θ * ⟪b, x⟫) • a
    + (Real.cos θ * ⟪a, x⟫ + -Real.sin θ * ⟪b, x⟫) • b

private theorem hasDerivAt_turnFormula (a b x : Amb n) (θ : ℝ) :
    HasDerivAt (turnFormula a b x) (turnDeriv a b x θ) θ := by
  have hc := (Real.hasDerivAt_cos θ).sub_const 1
  have hs := Real.hasDerivAt_sin θ
  exact (((hc.mul_const ⟪a, x⟫).sub (hs.mul_const ⟪b, x⟫)).smul_const a
    |>.add (((hs.mul_const ⟪a, x⟫).add (hc.mul_const ⟪b, x⟫)).smul_const b)).const_add x

section rotation

variable {X : Type*} [Fintype X] [DecidableEq X] (x₀ : X)

/-- Invariance: the integral of `F` does not change when one spin is rotated. -/
private theorem integral_turn (hn : 0 < n) {a b : Amb n} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hab : ⟪a, b⟫ = 0) {F : (X → Amb n) → ℝ}
    (hF : ContinuousOn F {u : X → Amb n | ∀ x, u x ≠ 0}) (θ : ℝ) :
    (∫ q : Config X n, F (Function.update (fun x => (q x : Amb n)) x₀
        (turnFormula a b (q x₀) θ)) ∂productUnif X n)
      = ∫ q : Config X n, F (fun x => (q x : Amb n)) ∂productUnif X n := by
  set g : X → Amb n ≃ₗᵢ[ℝ] Amb n :=
    fun x => if x = x₀ then turn a b θ else LinearIsometryEquiv.refl ℝ (Amb n) with hg
  have hmp : MeasurePreserving (fun (q : Config X n) x => rotSpin (g x) (q x))
      (productUnif X n) (productUnif X n) := Bg.ProductRotation.proof n g
  have hFi := (integrable_sphere (X := X) hn hF).aestronglyMeasurable
  have h := integral_map (μ := productUnif X n)
    (φ := fun (q : Config X n) x => rotSpin (g x) (q x))
    (f := fun q : Config X n => F (fun x => (q x : Amb n)))
    hmp.measurable.aemeasurable (by rw [hmp.map_eq]; exact hFi)
  rw [hmp.map_eq] at h
  rw [h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
  change F _ = F _
  congr 1
  funext x
  change _ = g x (q x)
  by_cases hx : x = x₀
  · subst hx
    simp only [Function.update_self, hg, ↓reduceIte]
    rw [turn_apply ha hb hab]
  · simp only [Function.update_of_ne hx, hg, hx, ↓reduceIte]
    rfl

/-- The derivative of the invariance identity: the integral of the derivative of `F` along the
infinitesimal rotation of one spin vanishes. -/
private theorem integral_rotation_deriv (hn : 0 < n) {a b : Amb n} (ha : ‖a‖ = 1)
    (hb : ‖b‖ = 1) (hab : ⟪a, b⟫ = 0) {F : (X → Amb n) → ℝ}
    (hF : ContDiffOn ℝ 1 F {u : X → Amb n | ∀ x, u x ≠ 0}) :
    (∫ q : Config X n, fderiv ℝ F (fun x => (q x : Amb n))
        (Pi.single x₀ (⟪a, (q x₀ : Amb n)⟫ • b - ⟪b, (q x₀ : Amb n)⟫ • a))
        ∂productUnif X n) = 0 := by
  have : IsProbabilityMeasure (sphUnif n) := isProbabilityMeasure_sphUnif hn
  have : IsProbabilityMeasure (productUnif X n) := by
    unfold productUnif
    infer_instance
  set U : Set (X → Amb n) := {u | ∀ x, u x ≠ 0} with hU
  have hUo : IsOpen U := isOpen_nonzero
  let c : ℝ → Config X n → X → Amb n := fun θ q =>
    Function.update (fun x => (q x : Amb n)) x₀ (turnFormula a b (q x₀) θ)
  let c' : ℝ → Config X n → X → Amb n := fun θ q => Pi.single x₀ (turnDeriv a b (q x₀) θ)
  let G' : ℝ → Config X n → ℝ := fun θ q => fderiv ℝ F (c θ q) (c' θ q)
  have hcU : ∀ θ q, c θ q ∈ U := by
    intro θ q x
    by_cases hx : x = x₀
    · subst hx
      simp only [c, Function.update_self]
      rw [← turn_apply ha hb hab]
      exact (turn a b θ).map_eq_zero_iff.not.2 (coe_nonzero q x)
    · simp only [c, Function.update_of_ne hx]
      exact coe_nonzero q x
  have hcc : Continuous (fun p : ℝ × Config X n => c p.1 p.2) := by
    refine Continuous.update (by fun_prop) x₀ ?_
    unfold turnFormula
    fun_prop
  have hcc' : Continuous (fun p : ℝ × Config X n => c' p.1 p.2) := by
    refine (continuous_single (A := fun _ : X => Amb n) x₀).comp ?_
    unfold turnDeriv
    fun_prop
  have hG' : Continuous (fun p : ℝ × Config X n => G' p.1 p.2) :=
    ((hF.continuousOn_fderiv_of_isOpen hUo le_rfl).comp_continuous hcc
      fun p => hcU p.1 p.2).clm_apply hcc'
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod
    (isCompact_univ (X := Config X n)) |>.exists_bound_of_continuousOn hG'.continuousOn
  have hmeas : ∀ θ, AEStronglyMeasurable (fun q => F (c θ q)) (productUnif X n) := by
    intro θ
    refine (hF.continuousOn.comp_continuous ?_
      fun q => hcU θ q).aestronglyMeasurable_of_compactSpace
    exact hcc.comp (Continuous.prodMk_right θ)
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := productUnif X n)
    (F := fun θ q => F (c θ q)) (F' := G') (x₀ := (0 : ℝ)) (s := Ioo (-1 : ℝ) 1)
    (bound := fun _ => C) (Ioo_mem_nhds (by norm_num) (by norm_num))
    (Filter.Eventually.of_forall hmeas)
    (by
      have h0 : (fun q : Config X n => F (c 0 q)) = fun q => F (fun x => (q x : Amb n)) := by
        funext q
        simp only [c, turnFormula_zero]
        rw [Function.update_eq_self x₀ (fun x => (q x : Amb n))]
      rw [h0]
      exact integrable_sphere hn hF.continuousOn)
    (hG'.comp (Continuous.prodMk_right (0 : ℝ))).aestronglyMeasurable_of_compactSpace
    (Filter.Eventually.of_forall fun q θ hθ =>
      hC (θ, q) ⟨Ioo_subset_Icc_self hθ, mem_univ _⟩)
    (integrable_const C)
    (Filter.Eventually.of_forall fun q θ _ => by
      have hF' : HasFDerivAt F (fderiv ℝ F (c θ q)) (c θ q) :=
        ((hF.contDiffAt (hUo.mem_nhds (hcU θ q))).differentiableAt one_ne_zero).hasFDerivAt
      have hcd : HasDerivAt (fun t => c t q) (c' θ q) θ := by
        refine hasDerivAt_pi.2 fun x => ?_
        by_cases hx : x = x₀
        · subst hx
          simp only [c, c', Function.update_self, Pi.single_eq_same]
          exact hasDerivAt_turnFormula a b (q x) θ
        · simp only [c, c', Function.update_of_ne hx, Pi.single_eq_of_ne hx]
          exact hasDerivAt_const θ (q x : Amb n)
      exact hF'.comp_hasDerivAt θ hcd)
  have hconst : (fun θ => ∫ q, F (c θ q) ∂productUnif X n)
      = fun _ => ∫ q : Config X n, F (fun x => (q x : Amb n)) ∂productUnif X n := by
    funext θ
    exact integral_turn x₀ hn ha hb hab hF.continuousOn θ
  have h0 := hd.2
  rw [hconst] at h0
  have h1 := h0.unique (hasDerivAt_const (0 : ℝ) _)
  rw [← h1]
  refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
  have h2 : c 0 q = fun x => (q x : Amb n) := by
    simp only [c, turnFormula_zero]
    exact Function.update_eq_self x₀ (fun x => (q x : Amb n))
  have h3 : c' 0 q = Pi.single x₀ (⟪a, (q x₀ : Amb n)⟫ • b - ⟪b, (q x₀ : Amb n)⟫ • a) := by
    simp only [c', turnDeriv, Real.sin_zero, Real.cos_zero, neg_zero, zero_mul, one_mul,
      zero_sub, add_zero, neg_smul]
    congr 1
    abel
  change _ = fderiv ℝ F (c 0 q) (c' 0 q)
  rw [h2, h3]

/-- The identity for one pair of orthogonal unit vectors `a = v`, `b = e`. -/
private theorem integral_pair (hn : 0 < n) {v e : Amb n} (hv : ‖v‖ = 1) (he : ‖e‖ = 1)
    (hve : ⟪v, e⟫ = 0) {W : (X → Amb n) → ℝ}
    (hW : ContDiffOn ℝ 1 W {u : X → Amb n | ∀ x, u x ≠ 0}) :
    (∫ q : Config X n, ⟪v, (q x₀ : Amb n)⟫ * fderiv ℝ W (fun x => (q x : Amb n))
        (Pi.single x₀ (⟪v, (q x₀ : Amb n)⟫ • e - ⟪e, (q x₀ : Amb n)⟫ • v))
        ∂productUnif X n)
      = ∫ q : Config X n, ⟪e, (q x₀ : Amb n)⟫ * W (fun x => q x) ∂productUnif X n := by
  set U : Set (X → Amb n) := {u | ∀ x, u x ≠ 0} with hU
  have hUo : IsOpen U := isOpen_nonzero
  let F : (X → Amb n) → ℝ := fun u => ⟪v, u x₀⟫ * W u
  let A : (X → Amb n) → X → Amb n := fun u => Pi.single x₀ (⟪v, u x₀⟫ • e - ⟪e, u x₀⟫ • v)
  have hl : ContDiff ℝ 1 (fun u : X → Amb n => ⟪v, u x₀⟫) :=
    ContDiff.inner ℝ contDiff_const (contDiff_apply ℝ (Amb n) x₀)
  have hF : ContDiffOn ℝ 1 F U := hl.contDiffOn.mul hW
  have h0 := integral_rotation_deriv x₀ hn hv he hve hF
  have hfd : ∀ q : Config X n,
      fderiv ℝ F (fun x => (q x : Amb n)) (A (fun x => q x))
        = ⟪v, (q x₀ : Amb n)⟫ * fderiv ℝ W (fun x => (q x : Amb n)) (A (fun x => q x))
          - ⟪e, (q x₀ : Amb n)⟫ * W (fun x => q x) := by
    intro q
    set u : X → Amb n := fun x => (q x : Amb n) with hu
    have huU : u ∈ U := fun x => coe_nonzero q x
    have hWd : HasFDerivAt W (fderiv ℝ W u) u :=
      ((hW.contDiffAt (hUo.mem_nhds huU)).differentiableAt one_ne_zero).hasFDerivAt
    have hld : HasFDerivAt (fun u : X → Amb n => ⟪v, u x₀⟫)
        ((innerSL ℝ v).comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X => Amb n) x₀)) u :=
      ((innerSL ℝ v).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X => Amb n) x₀)).hasFDerivAt
    have hm := hld.mul hWd
    have hm' : fderiv ℝ F u = _ := hm.fderiv
    rw [hm']
    have hAx : A u x₀ = ⟪v, u x₀⟫ • e - ⟪e, u x₀⟫ • v := Pi.single_eq_same _ _
    have hvv : ⟪v, v⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hv, one_pow]
    have h1 : ⟪v, A u x₀⟫ = -⟪e, u x₀⟫ := by
      rw [hAx, inner_sub_right, real_inner_smul_right, real_inner_smul_right, hve, hvv]
      ring
    change ⟪v, u x₀⟫ * fderiv ℝ W u (A u) + W u * ⟪v, A u x₀⟫
        = ⟪v, u x₀⟫ * fderiv ℝ W u (A u) - ⟪e, u x₀⟫ * W u
    rw [h1]
    ring
  have hi1 : Integrable (fun q : Config X n => ⟪v, (q x₀ : Amb n)⟫
      * fderiv ℝ W (fun x => (q x : Amb n)) (A (fun x => q x))) (productUnif X n) := by
    refine integrable_sphere (F := fun u => ⟪v, u x₀⟫ * fderiv ℝ W u (A u)) hn ?_
    refine hl.continuous.continuousOn.mul
      ((hW.continuousOn_fderiv_of_isOpen hUo le_rfl).clm_apply (Continuous.continuousOn ?_))
    exact (continuous_single (A := fun _ : X => Amb n) x₀).comp (by fun_prop)
  have hi2 : Integrable (fun q : Config X n => ⟪e, (q x₀ : Amb n)⟫ * W (fun x => q x))
      (productUnif X n) :=
    integrable_sphere (F := fun u => ⟪e, u x₀⟫ * W u) hn
      (((continuous_const.inner (continuous_apply x₀)).continuousOn).mul hW.continuousOn)
  have h3 : (∫ q : Config X n, fderiv ℝ F (fun x => (q x : Amb n)) (A (fun x => q x))
      ∂productUnif X n) = 0 := h0
  simp_rw [hfd] at h3
  rw [integral_sub hi1 hi2, sub_eq_zero] at h3
  exact h3

/-- **Integration by parts on the sphere at the site `x₀`.** -/
theorem sphere_ibp (hn : 0 < n) {W : (X → Amb n) → ℝ}
    (hW : ContDiffOn ℝ 1 W {u : X → Amb n | ∀ x, u x ≠ 0}) {e : Amb n} (he : ‖e‖ = 1) :
    (∫ q : Config X n, fderiv ℝ W (fun x => (q x : Amb n))
        (Pi.single x₀ (e - ⟪e, (q x₀ : Amb n)⟫ • (q x₀ : Amb n))) ∂productUnif X n)
      = ((n : ℝ) - 1)
        * ∫ q : Config X n, ⟪e, (q x₀ : Amb n)⟫ * W (fun x => q x) ∂productUnif X n := by
  set U : Set (X → Amb n) := {u | ∀ x, u x ≠ 0} with hU
  have hUo : IsOpen U := isOpen_nonzero
  let i₀ : Fin n := ⟨0, hn⟩
  have hon : Orthonormal ℝ (Set.domRestrict {i₀} fun _ : Fin n => e) := by
    refine ⟨fun _ => he, fun i j hij => (hij ?_).elim⟩
    exact Subtype.ext ((Set.mem_singleton_iff.1 i.2).trans (Set.mem_singleton_iff.1 j.2).symm)
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (𝕜 := ℝ) (E := Amb n) (ι := Fin n) (by simp) hon
  have hb0 : b i₀ = e := hb i₀ rfl
  set S : Finset (Fin n) := Finset.univ.erase i₀ with hS
  have hperp : ∀ k ∈ S, ⟪b k, e⟫ = 0 := fun k hk => by
    rw [← hb0]
    exact b.orthonormal.2 (Finset.ne_of_mem_erase hk)
  have hsum : ∀ k ∈ S,
      (∫ q : Config X n, ⟪b k, (q x₀ : Amb n)⟫ * fderiv ℝ W (fun x => (q x : Amb n))
          (Pi.single x₀ (⟪b k, (q x₀ : Amb n)⟫ • e - ⟪e, (q x₀ : Amb n)⟫ • b k))
          ∂productUnif X n)
        = ∫ q : Config X n, ⟪e, (q x₀ : Amb n)⟫ * W (fun x => q x) ∂productUnif X n :=
    fun k hk => integral_pair x₀ hn (b.orthonormal.1 k) he (hperp k hk) hW
  have hint : ∀ k ∈ S, Integrable (fun q : Config X n =>
      ⟪b k, (q x₀ : Amb n)⟫ * fderiv ℝ W (fun x => (q x : Amb n))
        (Pi.single x₀ (⟪b k, (q x₀ : Amb n)⟫ • e - ⟪e, (q x₀ : Amb n)⟫ • b k)))
      (productUnif X n) := by
    intro k _
    refine integrable_sphere (F := fun u => ⟪b k, u x₀⟫ * fderiv ℝ W u
      (Pi.single x₀ (⟪b k, u x₀⟫ • e - ⟪e, u x₀⟫ • b k))) hn ?_
    refine (continuous_const.inner (continuous_apply x₀)).continuousOn.mul
      ((hW.continuousOn_fderiv_of_isOpen hUo le_rfl).clm_apply (Continuous.continuousOn ?_))
    exact (continuous_single (A := fun _ : X => Amb n) x₀).comp (by fun_prop)
  have htot := Finset.sum_congr rfl hsum
  rw [← integral_finsetSum S hint, Finset.sum_const, hS,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_sub hn, Nat.cast_one] at htot
  rw [← htot]
  refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
  set u : X → Amb n := fun x => (q x : Amb n) with hu
  set w : Amb n := (q x₀ : Amb n) with hw
  set L : Amb n →L[ℝ] ℝ := (fderiv ℝ W u).comp
    (ContinuousLinearMap.single ℝ (fun _ : X => Amb n) x₀) with hL
  change L (e - ⟪e, w⟫ • w) = ∑ k ∈ S, ⟪b k, w⟫ * L (⟪b k, w⟫ • e - ⟪e, w⟫ • b k)
  have hw1 : ‖w‖ = 1 := norm_eq_of_mem_sphere (q x₀)
  have hz : ⟪b i₀, w⟫ • (⟪b i₀, w⟫ • e - ⟪e, w⟫ • b i₀) = 0 := by
    rw [hb0, sub_self, smul_zero]
  have hall : ∑ k ∈ S, ⟪b k, w⟫ • (⟪b k, w⟫ • e - ⟪e, w⟫ • b k) = e - ⟪e, w⟫ • w := by
    rw [hS, Finset.sum_erase
      (f := fun k => ⟪b k, w⟫ • (⟪b k, w⟫ • e - ⟪e, w⟫ • b k)) _ hz]
    have h1 : ∑ k, ⟪b k, w⟫ ^ 2 = 1 := by
      rw [b.sum_sq_inner_right, hw1, one_pow]
    have h2 : ∑ k, ⟪b k, w⟫ • b k = w := b.sum_repr' w
    calc ∑ k, ⟪b k, w⟫ • (⟪b k, w⟫ • e - ⟪e, w⟫ • b k)
        = ∑ k, (⟪b k, w⟫ ^ 2 • e - ⟪e, w⟫ • (⟪b k, w⟫ • b k)) :=
          Finset.sum_congr rfl fun k _ => by
            rw [smul_sub, smul_smul, ← pow_two, smul_comm]
      _ = e - ⟪e, w⟫ • w := by
          rw [Finset.sum_sub_distrib, ← Finset.sum_smul, h1, one_smul, ← Finset.smul_sum, h2]
  rw [← hall, map_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [map_smul, smul_eq_mul]

end rotation

end SigmaModel.CalCancelFirstDerivative
