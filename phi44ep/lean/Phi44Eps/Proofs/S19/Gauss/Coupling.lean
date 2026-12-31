module

public import Phi44Eps.Proofs.S19.Gauss.Energy
public import Phi44Eps.Proofs.S19.Gauss.Quadratic
import Phi44Eps.Proofs.Foundations.OrnsteinUhlenbeck.Main
import Phi44Eps.Proofs.Foundations.OrnsteinUhlenbeck.QuadraticLaw
import Phi44Eps.Proofs.Foundations.TwoSided.Main
import Phi44Eps.Proofs.S19.Gauss.QuadBound
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# The coupling of the observation with a Gaussian process

Paper `paper/phi44eps.tex`, lines 8395–8407: "Let `k(t)` and `h̄ + k̃(t)`, for `t ∈ ℝ`, be the stationary solutions of (e.upper.diffusion) and of the same equation without `m̃`, driven by one Brownian motion". `IsCoupling` lists
what is used of the two processes: their laws, the equation of their difference, and the conditional means given the past.
-/

public section

open Finset MeasureTheory ProbabilityTheory
open scoped Matrix ENNReal

namespace Phi44Eps.Proofs.GaussReduction

/-- The stationary solutions `k₀(t)` and `h̄ + Z(t)` on the whole time axis; `𝓕` is the σ-algebra of the past of the time zero. -/
structure IsCoupling (B : UpperBlock) (h : B.Fld) (b : B.Mat) {Ω : Type} (𝓕 : MeasurableSpace Ω) [m : MeasurableSpace Ω] (P : Measure Ω) (k₀ Z : ℝ → Ω → B.Fld) : Prop where
  prob : IsProbabilityMeasure P
  measurable_k : ∀ t, Measurable (k₀ t)
  measurable_Z : ∀ t, Measurable (Z t)
  law : ∀ t, HasLaw (k₀ t) (B.obs h) P
  law_free : ∀ t, HasLaw (fun ω => B.hbar h + Z t ω) (gibbsMeasure (freeEnergy B h)) P
  path : ∀ᵐ ω ∂P, (Continuous fun t => k₀ t ω - (B.hbar h + Z t ω)) ∧ (Continuous fun t => B.D *ᵥ meanDefect B (k₀ t ω)) ∧
    ∀ s t, s ≤ t → ∀ x, (k₀ t ω - (B.hbar h + Z t ω)) x = (k₀ s ω - (B.hbar h + Z s ω)) x +
      ∫ a in s..t, (-(k₀ a ω - (B.hbar h + Z a ω)) x + (((B.D * B.G 0) *ᵥ (k₀ a ω - (B.hbar h + Z a ω))) x - (B.D *ᵥ meanDefect B (k₀ a ω)) x))
  gaussian : IsGaussianProcess (fun (p : ℝ × TorusSite B.N) ω => Z p.1 ω p.2) P
  mean_zero : ∀ t x, ∫ ω, Z t ω x ∂P = 0
  covariance : ∀ s t, s ≤ t → ∀ x y, cov[fun ω => Z t ω x, fun ω => Z s ω y; P] = (NormedSpace.exp (-(t - s) • B.S) * (B.D * B.S⁻¹)) x y
  past_le : 𝓕 ≤ m
  condExp_k : ∀ t, 0 ≤ t → ∀ (f : B.Fld → ℝ) (hf : MemLp f 2 (B.obs h)), P[fun ω => f (k₀ t ω) | 𝓕] =ᵐ[P] fun ω => diffusionSemigroup b (B.obs h) t hf.toLp (k₀ 0 ω)
  condExp_free : ∀ t, 0 ≤ t → ∀ (f : B.Fld → ℝ) (hf : MemLp f 2 (gibbsMeasure (freeEnergy B h))),
    P[fun ω => f (B.hbar h + Z t ω) | 𝓕] =ᵐ[P] fun ω => diffusionSemigroup b (gibbsMeasure (freeEnergy B h)) t hf.toLp (B.hbar h + Z 0 ω)
  condExp_Z : ∀ t, 0 ≤ t → ∀ (c : TorusSite B.N → TorusSite B.N → ℝ) (a : B.Fld), P[fun ω => quad c (a + Z t ω) | 𝓕] =ᵐ[P]
    fun ω => quad c (a + NormedSpace.exp (-t • B.S) *ᵥ Z 0 ω) + (∫ ω, quad c (a + Z t ω) ∂P - ∫ ω, quad c (a + NormedSpace.exp (-t • B.S) *ᵥ Z 0 ω) ∂P)
  condExp_comap : ∀ t, 0 ≤ t → ∀ (c : TorusSite B.N → TorusSite B.N → ℝ) (a : B.Fld), P[fun ω => quad c (a + Z t ω) | MeasurableSpace.comap (Z 0) inferInstance] =ᵐ[P]
    fun ω => quad c (a + NormedSpace.exp (-t • B.S) *ᵥ Z 0 ω) + (∫ ω, quad c (a + Z t ω) ∂P - ∫ ω, quad c (a + NormedSpace.exp (-t • B.S) *ᵥ Z 0 ω) ∂P)

variable {B : UpperBlock} {C c : ℝ}

private theorem continuous_gradient_zero (H : BlockBds C c B) : Continuous (spinGradient (Transport.blockEnergy B 0)) :=
  continuous_pi fun _ => ((Transport.isPerturbation H.contractive 0).energy.contDiff.continuous_fderiv two_ne_zero).clm_apply continuous_const

theorem continuous_meanDefect (H : BlockBds C c B) : Continuous (meanDefect B) := by
  have h1 := continuous_gradient_zero H
  have e : meanDefect B = fun k => spinGradient (Transport.blockEnergy B 0) k - B.D⁻¹ *ᵥ k + B.G 0 *ᵥ k := by
    funext k
    rw [meanDefect, gradient_block H, sub_zero]
    abel
  rw [e]
  have h2 (M : B.Mat) : Continuous fun k : B.Fld => M *ᵥ k := Continuous.matrix_mulVec continuous_const continuous_id
  exact (h1.sub (h2 _)).add (h2 _)

/-- The covariance matrix of the second process is the one of e.upper.eta. -/
private theorem mobility_precision (H : BlockBds C c B) {b : B.Mat} (hb : bᵀ * b = B.D) : bᵀ * b * precision B = B.S := by rw [hb, D_mul_precision H]

private theorem isUnit_det_of_factor (H : BlockBds C c B) {b : B.Mat} (hb : bᵀ * b = B.D) : IsUnit b.det := by
  have h := Transport.isUnit_D H.contractive
  rw [← hb, Matrix.det_mul] at h
  exact isUnit_of_mul_isUnit_right h

/-- The difference of the two equations. -/
private theorem path_sub (H : BlockBds C c B) {b : B.Mat} (hb : bᵀ * b = B.D) (h : B.Fld) {k₀ k₁ : ℝ → B.Fld} {w : ℝ → ℝ → B.Fld}
    (h0 : Continuous k₀ ∧ ∀ s t : ℝ, s ≤ t → ∀ x, k₀ t x = k₀ s x + (∫ a in s..t, diffusionDrift b (Transport.blockEnergy B h) (k₀ a) x) + √2 * (bᵀ *ᵥ w s t) x)
    (h1 : Continuous k₁ ∧ ∀ s t : ℝ, s ≤ t → ∀ x, k₁ t x = k₁ s x + (∫ a in s..t, diffusionDrift b (freeEnergy B h) (k₁ a) x) + √2 * (bᵀ *ᵥ w s t) x) :
    (Continuous fun t => k₀ t - k₁ t) ∧ (Continuous fun t => B.D *ᵥ meanDefect B (k₀ t)) ∧ ∀ s t, s ≤ t → ∀ x, (k₀ t - k₁ t) x = (k₀ s - k₁ s) x +
      ∫ a in s..t, (-(k₀ a - k₁ a) x + (((B.D * B.G 0) *ᵥ (k₀ a - k₁ a)) x - (B.D *ᵥ meanDefect B (k₀ a)) x)) := by
  obtain ⟨c0, e0⟩ := h0
  obtain ⟨c1, e1⟩ := h1
  have cm : Continuous fun t => B.D *ᵥ meanDefect B (k₀ t) := Continuous.matrix_mulVec continuous_const ((continuous_meanDefect H).comp c0)
  refine ⟨c0.sub c1, cm, fun s t hst x => ?_⟩
  have hx (x : TorusSite B.N) : Continuous fun k : B.Fld => k x := continuous_apply x
  have d0 : Continuous fun a => diffusionDrift b (Transport.blockEnergy B h) (k₀ a) x := by
    simp only [drift_block H hb]
    exact (hx x).comp (((c0.neg.add (Continuous.matrix_mulVec continuous_const c0)).add continuous_const).sub cm)
  have d1 : Continuous fun a => diffusionDrift b (freeEnergy B h) (k₁ a) x := by
    simp only [drift_free H hb]
    exact (hx x).comp ((c1.neg.add (Continuous.matrix_mulVec continuous_const c1)).add continuous_const)
  have e2 : ∫ a in s..t, (-(k₀ a - k₁ a) x + (((B.D * B.G 0) *ᵥ (k₀ a - k₁ a)) x - (B.D *ᵥ meanDefect B (k₀ a)) x)) =
      (∫ a in s..t, diffusionDrift b (Transport.blockEnergy B h) (k₀ a) x) - ∫ a in s..t, diffusionDrift b (freeEnergy B h) (k₁ a) x := by
    rw [← intervalIntegral.integral_sub (d0.intervalIntegrable _ _) (d1.intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun a _ => ?_
    simp only [drift_block H hb, drift_free H hb, Matrix.mulVec_sub, Pi.sub_apply, Pi.add_apply, Pi.neg_apply]
    ring
  rw [e2, Pi.sub_apply, Pi.sub_apply, e0 s t hst x, e1 s t hst x]
  ring

/-- A conditional mean given a past which is a function of `Z₀` is the conditional mean given `Z₀`. -/
private theorem condExp_tower {Ω : Type} {𝓕 m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {X : Type} [Fintype X] (h𝓕 : 𝓕 ≤ m) {Z₀ : Ω → X → ℝ} (hZ : Measurable Z₀) (hZ𝓕 : Measurable[𝓕] Z₀)
    {f φ : Ω → ℝ} {F : (X → ℝ) → ℝ} (hF : StronglyMeasurable F) (h1 : P[f | 𝓕] =ᵐ[P] fun ω => F (Z₀ ω)) (h2 : P[f | MeasurableSpace.comap Z₀ inferInstance] =ᵐ[P] φ) : P[f | 𝓕] =ᵐ[P] φ := by
  have hle : MeasurableSpace.comap Z₀ inferInstance ≤ 𝓕 := hZ𝓕.comap_le
  have h3 : P[P[f | 𝓕] | MeasurableSpace.comap Z₀ inferInstance] =ᵐ[P] P[f | MeasurableSpace.comap Z₀ inferInstance] := condExp_condExp_of_le hle h𝓕
  have h4 : P[P[f | 𝓕] | MeasurableSpace.comap Z₀ inferInstance] =ᵐ[P] P[fun ω => F (Z₀ ω) | MeasurableSpace.comap Z₀ inferInstance] := condExp_congr_ae h1
  have h5 : P[fun ω => F (Z₀ ω) | MeasurableSpace.comap Z₀ inferInstance] = fun ω => F (Z₀ ω) :=
    condExp_of_stronglyMeasurable hZ.comap_le (hF.comp_measurable (comap_measurable Z₀)) (integrable_condExp.congr h1)
  rw [h5] at h4
  exact h1.trans (h4.symm.trans (h3.trans h2))

/-- The two processes. -/
theorem exists_coupling (H : BlockBds C c B) (h : B.Fld) {b : B.Mat} (hb : bᵀ * b = B.D) :
    ∃ (Ω : Type) (𝓕 : MeasurableSpace Ω) (_ : MeasurableSpace Ω) (P : Measure Ω) (k₀ Z : ℝ → Ω → B.Fld), IsCoupling B h b 𝓕 P k₀ Z := by
  have hB := H.contractive
  let U : Bool → B.Fld → ℝ := fun i => if i then freeEnergy B h else Transport.blockEnergy B h
  let G : Bool → B.Fld → B.Mat := fun i => if i then fun _ => B.G 0 else B.G
  have hU (i : Bool) : IsPositivePerturbation B.D (B.D * B.G 0) (G i) (U i) := by
    cases i
    · exact Transport.isPerturbation hB h
    · exact isPerturbation_free H h
  obtain ⟨Ω, mΩ, P, W, k, hP, hW, hkm, hkd, hkl, hind, hcond⟩ := twoSidedStationary (TorusSite B.N) Bool b B.D (B.D * B.G 0) G U hb hU
  have hP1 : IsProbabilityMeasure (gibbsMeasure (freeEnergy B h)) := (isPerturbation_free H h).energy.isProbabilityMeasure
  have hind1 (s : ℝ) : IndepFun (fun ω (p : Set.Iic s) => k true p ω) (fun ω (p : TorusSite B.N × NNReal) => W p.1 (s + p.2) ω - W p.1 s ω) P :=
    (hind s).comp (φ := fun (f : Bool × Set.Iic s → B.Fld) (p : Set.Iic s) => f (true, p)) (by fun_prop) measurable_id
  obtain ⟨g1, g2, g3⟩ := ornsteinUhlenbeck (TorusSite B.N) b (precision B) (B.hbar h) _ (isUnit_det_of_factor H hb) (precision_posDef H) hP1 Ω P W (k true) hW (hkd true) (hkl true) hind1
  rw [mobility_precision H hb, inv_precision H] at g3
  set Z : ℝ → Ω → B.Fld := fun t ω => k true t ω - B.hbar h with hZdef
  have hkZ (t : ℝ) (ω : Ω) : k true t ω = B.hbar h + Z t ω := (add_sub_cancel _ _).symm
  have hZm (t : ℝ) : Measurable (Z t) := (hkm true t).sub_const _
  have hint (t : ℝ) (x : TorusSite B.N) : Integrable (fun ω => k true t ω x) P := (g1.hasGaussianLaw_eval (t, x)).memLp_two.integrable one_le_two
  have hG : IsGaussianProcess (fun (p : ℝ × TorusSite B.N) ω => Z p.1 ω p.2) P := by
    refine ⟨fun I => ?_⟩
    have h1 := g1.hasGaussianLaw I
    have := h1.isGaussian_map
    let b₀ : I → ℝ := fun p => -B.hbar h p.1.2
    have e := AEMeasurable.map_map_of_aemeasurable (g := fun v : I → ℝ => v + b₀) (by fun_prop) h1.aemeasurable
    have e1 : (fun v : I → ℝ => v + b₀) ∘ (fun ω => I.restrict fun p : ℝ × TorusSite B.N => k true p.1 ω p.2) = fun ω => I.restrict fun p : ℝ × TorusSite B.N => Z p.1 ω p.2 := by
      funext ω p
      exact (sub_eq_add_neg _ _).symm
    rw [e1] at e
    refine ⟨?_, ?_⟩
    · rw [← e1]
      exact h1.aemeasurable.add_const _
    · rw [← e]
      infer_instance
  have hG0 (t : ℝ) (x : TorusSite B.N) : ∫ ω, Z t ω x ∂P = 0 := by
    change ∫ ω, (k true t ω x - B.hbar h x) ∂P = 0
    rw [integral_sub (hint t x) (integrable_const _), g2, integral_const, probReal_univ, one_smul, sub_self]
  have hGc (s t : ℝ) (hst : s ≤ t) (x y : TorusSite B.N) : cov[fun ω => Z t ω x, fun ω => Z s ω y; P] = (NormedSpace.exp (-(t - s) • B.S) * (B.D * B.S⁻¹)) x y := by
    rw [← g3 s t hst x y]
    exact (covariance_sub_const_left (hint t x) _).trans (covariance_sub_const_right (hint s y) _)
  have hpast : pastSigma k 0 ≤ mΩ := Measurable.comap_le (measurable_pi_iff.2 fun p : Bool × Set.Iic (0 : ℝ) => hkm p.1 p.2)
  have hcomap (t : ℝ) (ht : 0 ≤ t) (c : TorusSite B.N → TorusSite B.N → ℝ) (a : B.Fld) := by
    have hpair : HasGaussianLaw (fun ω => (Z 0 ω, Z t ω)) P := by
      let L : ((((Finset.univ : Finset (TorusSite B.N)).image fun x => ((0 : ℝ), x)) ∪ ((Finset.univ : Finset (TorusSite B.N)).image fun x => (t, x)) : Finset (ℝ × TorusSite B.N)) → ℝ) →L[ℝ] B.Fld × B.Fld :=
        (ContinuousLinearMap.pi fun x => ContinuousLinearMap.proj ⟨(0, x), mem_union_left _ (mem_image_of_mem _ (mem_univ x))⟩).prod
          (ContinuousLinearMap.pi fun x => ContinuousLinearMap.proj ⟨(t, x), mem_union_right _ (mem_image_of_mem _ (mem_univ x))⟩)
      exact (hG.hasGaussianLaw _).map L
    have h2 := condExp_quad (hZm 0) (hZm t) hpair (hG0 0) (hG0 t) (C := B.D * B.S⁻¹) (E := NormedSpace.exp (-t • B.S))
      (fun x y => by rw [hGc 0 0 le_rfl, sub_zero, neg_zero, zero_smul, NormedSpace.exp_zero, Matrix.one_mul]) (fun x y => by rw [hGc 0 t ht, sub_zero]) c a
    exact h2
  refine ⟨Ω, pastSigma k 0, mΩ, P, k false, Z, ⟨hP, hkm false, hZm, fun t => ?_, fun t => ?_, ?_, hG, hG0, hGc, hpast, fun t ht f hf => ?_, fun t ht f hf => ?_, fun t ht c a => ?_, hcomap⟩⟩
  · have h1 := hkl false t
    rwa [show U false = Transport.blockEnergy B h from rfl, ← Transport.obs_eq hB h] at h1
  · have h1 := hkl true t
    rwa [show k true t = fun ω => B.hbar h + Z t ω from funext (hkZ t)] at h1
  · filter_upwards [hkd false, hkd true] with ω h0 h1
    simp only [← hkZ]
    exact path_sub H hb h h0 h1
  · have key : ∀ μ : Measure B.Fld, μ = gibbsMeasure (Transport.blockEnergy B h) → ∀ hf : MemLp f 2 μ, P[fun ω => f (k false t ω) | pastSigma k 0] =ᵐ[P] fun ω => diffusionSemigroup b μ t hf.toLp (k false 0 ω) := by
      rintro μ rfl hf
      have h1 := hcond false 0 t ht f hf
      rwa [sub_zero] at h1
    exact key _ (Transport.obs_eq hB h) hf
  · have h1 := hcond true 0 t ht f hf
    simp only [hkZ] at h1
    rwa [sub_zero] at h1
  · have hL4 (x : TorusSite B.N) : MemLp (fun ω => (a + Z t ω) x) 4 P := (memLp_const (a x)).add ((hG.hasGaussianLaw_eval (t, x)).memLp (by simp))
    have hLf : MemLp (fun ω => quad c (a + Z t ω)) 2 P := memLp_quad c hL4
    let f : B.Fld → ℝ := fun k => quad c (a + (k - B.hbar h))
    have hfm : Continuous f := (continuous_quad c).comp (by fun_prop)
    have hf : MemLp f 2 (gibbsMeasure (freeEnergy B h)) := by
      have h0 : P.map (k true t) = gibbsMeasure (freeEnergy B h) := (hkl true t).map_eq
      rw [← h0, memLp_map_measure_iff hfm.aestronglyMeasurable (hkm true t).aemeasurable]
      exact hLf
    have h1 := hcond true 0 t ht f hf
    refine condExp_tower (F := fun q => diffusionSemigroup b (gibbsMeasure (freeEnergy B h)) (t - 0) hf.toLp (B.hbar h + q)) hpast (hZm 0) ?_
      ((Lp.stronglyMeasurable _).comp_measurable (measurable_id.const_add (B.hbar h))) ?_ ?_
    · have h2 : Measurable[pastSigma k 0] fun ω (p : Bool × Set.Iic (0 : ℝ)) => k p.1 p.2 ω := comap_measurable _
      exact ((measurable_pi_apply (true, (⟨0, Set.mem_Iic.2 le_rfl⟩ : Set.Iic (0 : ℝ)))).comp h2).sub_const _
    · refine h1.trans (ae_of_all _ fun ω => ?_)
      simp only [← hkZ]
      rfl
    · exact hcomap t ht c a

end Phi44Eps.Proofs.GaussReduction
