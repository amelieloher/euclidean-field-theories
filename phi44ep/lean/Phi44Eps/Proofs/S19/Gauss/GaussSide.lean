module

public import Phi44Eps.Proofs.S19.Gauss.Coupling
public import Phi44Eps.Proofs.S19.Gauss.Difference
public import Phi44Eps.Proofs.S19.Gauss.SquareMeans
import Phi44Eps.Proofs.Foundations.MatrixResolvent.Main
import Phi44Eps.Proofs.S19.Gauss.Compare
import Phi44Eps.Proofs.S19.Gauss.Matrices
import Phi44Eps.Proofs.S19.Gauss.QuadBound
import Phi44Eps.Proofs.S19.Gauss.TimeIntegral
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# The Gaussian side of the comparison

Paper `paper/phi44eps.tex`, lines 8401–8432. The vector `𝒯(𝒬₂ v̄)(k(0))` is `f + (1-𝒮) ∫₀^∞ e^{-t𝒮} A(t) dt`, where `A(t)` is the conditional mean of `𝒬₂(k(t)) v̄` given the past of the time zero. The same expression for the second
process is `Ψ(k̃(0))` plus a vector that is not random. The two are compared with the contraction of conditional means.
-/

public section

open Finset MeasureTheory ProbabilityTheory
open scoped Matrix ENNReal

namespace Phi44Eps.Proofs.GaussReduction

variable {B : UpperBlock} {C c : ℝ} {h : B.Fld} {b : B.Mat} {Ω : Type} {𝓕 : MeasurableSpace Ω} [m : MeasurableSpace Ω] {P : Measure Ω} {k₀ Z : ℝ → Ω → B.Fld}

theorem IsCoupling.preserving_k (K : IsCoupling B h b 𝓕 P k₀ Z) : MeasurePreserving (k₀ 0) P (B.obs h) := ⟨K.measurable_k 0, (K.law 0).map_eq⟩

theorem IsCoupling.preserving_free (K : IsCoupling B h b 𝓕 P k₀ Z) : MeasurePreserving (fun ω => B.hbar h + Z 0 ω) P (gibbsMeasure (freeEnergy B h)) :=
  ⟨(K.measurable_Z 0).const_add _, (K.law_free 0).map_eq⟩

/-- A function of `k(0)` in `L²`. -/
@[expose] noncomputable def liftK (K : IsCoupling B h b 𝓕 P k₀ Z) : Lp ℝ 2 (B.obs h) →ₗᵢ[ℝ] Lp ℝ 2 P := Lp.compMeasurePreservingₗᵢ ℝ (k₀ 0) K.preserving_k

theorem coeFn_liftK (K : IsCoupling B h b 𝓕 P k₀ Z) (f : Lp ℝ 2 (B.obs h)) : liftK K f =ᵐ[P] fun ω => f (k₀ 0 ω) := Lp.coeFn_compMeasurePreserving f K.preserving_k

private noncomputable def liftZ (K : IsCoupling B h b 𝓕 P k₀ Z) : Lp ℝ 2 (gibbsMeasure (freeEnergy B h)) →ₗᵢ[ℝ] Lp ℝ 2 P := Lp.compMeasurePreservingₗᵢ ℝ (fun ω => B.hbar h + Z 0 ω) K.preserving_free

private theorem coeFn_liftZ (K : IsCoupling B h b 𝓕 P k₀ Z) (f : Lp ℝ 2 (gibbsMeasure (freeEnergy B h))) : liftZ K f =ᵐ[P] fun ω => f (B.hbar h + Z 0 ω) := Lp.coeFn_compMeasurePreserving f K.preserving_free

private theorem memLp_free (H : BlockBds C c B) (h v : B.Fld) (y : TorusSite B.N) : MemLp (fun k => quad (qcoef B v y) k) 2 (gibbsMeasure (freeEnergy B h)) := memLp_quad_energy (isPerturbation_free H h).energy _

private theorem norm_le_of_ae {f : Lp ℝ 2 P} {g : Ω → ℝ} {β : ℝ} (hβ : 0 ≤ β) (h1 : f =ᵐ[P] g) (h2 : eLpNorm g 2 P ≤ ENNReal.ofReal β) : ‖f‖ ≤ β := by
  rw [Lp.norm_def, eLpNorm_congr_ae h1]
  exact ENNReal.toReal_le_of_le_ofReal hβ h2

/-- The conditional means of the two polynomials given the past are close. -/
private theorem norm_semigroup_sub_le (H : BlockBds C c B) (K : IsCoupling B h b 𝓕 P k₀ Z) (v : B.Fld) {β : B.Fld} (hβ : ∀ x, 0 ≤ β x)
    (hd : ∀ t x, eLpNorm (fun ω => quad (qcoef B v x) (k₀ t ω) - quad (qcoef B v x) (B.hbar h + Z t ω)) 2 P ≤ ENNReal.ofReal (β x)) (t : ℝ) (ht : 0 ≤ t) (y : TorusSite B.N) :
    ‖liftK K (diffusionSemigroup b (B.obs h) t (memLp_quad_obs H h (qcoef B v y)).toLp) - liftZ K (diffusionSemigroup b (gibbsMeasure (freeEnergy B h)) t (memLp_free H h v y).toLp)‖ ≤ β y := by
  have hP := K.prob
  have i0 : MemLp (fun ω => quad (qcoef B v y) (k₀ t ω)) 2 P := (memLp_quad_obs H h (qcoef B v y)).comp_measurePreserving ⟨K.measurable_k t, (K.law t).map_eq⟩
  have i1 : MemLp (fun ω => quad (qcoef B v y) (B.hbar h + Z t ω)) 2 P := (memLp_free H h v y).comp_measurePreserving ⟨(K.measurable_Z t).const_add _, (K.law_free t).map_eq⟩
  refine norm_le_of_ae (hβ y) (g := P[(fun ω => quad (qcoef B v y) (k₀ t ω)) - fun ω => quad (qcoef B v y) (B.hbar h + Z t ω) | 𝓕]) ?_ ((eLpNorm_condExp_le_eLpNorm _ one_le_two).trans (hd t y))
  filter_upwards [Lp.coeFn_sub (liftK K (diffusionSemigroup b (B.obs h) t (memLp_quad_obs H h (qcoef B v y)).toLp)) (liftZ K (diffusionSemigroup b (gibbsMeasure (freeEnergy B h)) t (memLp_free H h v y).toLp)),
    coeFn_liftK K (diffusionSemigroup b (B.obs h) t (memLp_quad_obs H h (qcoef B v y)).toLp), coeFn_liftZ K (diffusionSemigroup b (gibbsMeasure (freeEnergy B h)) t (memLp_free H h v y).toLp),
    K.condExp_k t ht _ (memLp_quad_obs H h (qcoef B v y)), K.condExp_free t ht _ (memLp_free H h v y), condExp_sub (i0.integrable one_le_two) (i1.integrable one_le_two) 𝓕] with ω a1 a2 a3 a4 a5 a6
  rw [a1, a6, Pi.sub_apply, Pi.sub_apply, a2, a3, a4, a5]

/-- `(𝒮 - 𝓛)⁻¹` for the second equation. -/
private theorem exists_resolvent_free (H : BlockBds C c B) (hb : bᵀ * b = B.D) (h : B.Fld) (f : TorusSite B.N → Lp ℝ 2 (gibbsMeasure (freeEnergy B h))) (x : TorusSite B.N) :
    IntegrableOn (fun t : ℝ => ∑ y, NormedSpace.exp (-t • B.S) x y • diffusionSemigroup b (gibbsMeasure (freeEnergy B h)) t (f y)) (Set.Ioi 0) := by
  have hB := H.contractive
  have hE := (isPerturbation_free H h).energy
  have hdet : IsUnit b.det := by
    have h1 := Transport.isUnit_D hB
    rw [← hb, Matrix.det_mul] at h1
    exact isUnit_of_mul_isUnit_right h1
  obtain ⟨w, -, h1, -⟩ := siteMatrixResolvent (TorusSite B.N) (TorusSite B.N) b (freeEnergy B h) hdet hE.contDiff hE.isProbabilityMeasure B.S (B.ρ / 2) (half_pos H.rho_pos)
    (S_sub_posSemidef hB H.mass_le) (one_sub_S_posSemidef hB) f
  exact (h1 x).1

/-- The mean of `𝒬₂(h̄ + k̃) v̄`. -/
private noncomputable def quadMean (B : UpperBlock) (h v : B.Fld) : B.Fld := fun y => ∫ q, quad (qcoef B v y) (B.hbar h + q) ∂B.gauss

private theorem integral_quad_Z (H : BlockBds C c B) (K : IsCoupling B h b 𝓕 P k₀ Z) (v : B.Fld) (t : ℝ) (y : TorusSite B.N) : ∫ ω, quad (qcoef B v y) (B.hbar h + Z t ω) ∂P = quadMean B h v y := by
  have hc : Continuous fun q : B.Fld => quad (qcoef B v y) (B.hbar h + q) := (continuous_quad _).comp (continuous_const.add continuous_id)
  rw [quadMean, ← K.map_Z H t, integral_map (K.measurable_Z t).aemeasurable hc.aestronglyMeasurable]

private theorem integral_quad_exp (H : BlockBds C c B) (K : IsCoupling B h b 𝓕 P k₀ Z) (v : B.Fld) (t : ℝ) (y : TorusSite B.N) :
    ∫ ω, quad (qcoef B v y) (B.hbar h + NormedSpace.exp (-t • B.S) *ᵥ Z 0 ω) ∂P = ∫ q, quad (qcoef B v y) (B.hbar h + NormedSpace.exp (-t • B.S) *ᵥ q) ∂B.gauss := by
  have hc : Continuous fun q : B.Fld => quad (qcoef B v y) (B.hbar h + NormedSpace.exp (-t • B.S) *ᵥ q) := (continuous_quad _).comp (continuous_const.add (Continuous.matrix_mulVec continuous_const continuous_id))
  rw [← K.map_Z H 0, integral_map (K.measurable_Z 0).aemeasurable hc.aestronglyMeasurable]

/-- **The conditional mean of `Y(t)` given `k̃(0)`** (e.upper.Psi). -/
theorem condExp_Y (H : BlockBds C c B) (K : IsCoupling B h b 𝓕 P k₀ Z) (v : B.Fld) (t : ℝ) (ht : 0 ≤ t) (x : TorusSite B.N) :
    Integrable (fun ω => B.Y h v (Z t ω) x) P ∧ P[fun ω => B.Y h v (Z t ω) x | MeasurableSpace.comap (Z 0) inferInstance] =ᵐ[P] fun ω => B.Ymean h v t (Z 0 ω) x := by
  have hP := K.prob
  have hL : MemLp (fun ω => quad (qcoef B v x) (B.hbar h + Z t ω)) 2 P := (memLp_free H h v x).comp_measurePreserving ⟨(K.measurable_Z t).const_add _, (K.law_free t).map_eq⟩
  have hi := hL.integrable one_le_two
  have e : (fun ω => B.Y h v (Z t ω) x) = (fun ω => quad (qcoef B v x) (B.hbar h + Z t ω)) - fun _ => quadMean B h v x := by
    funext ω
    simp only [UpperBlock.Y, quadMean, Q₂_mulVec, Pi.sub_apply]
  rw [e]
  refine ⟨hi.sub (integrable_const _), ?_⟩
  filter_upwards [condExp_sub hi (integrable_const (quadMean B h v x)) (MeasurableSpace.comap (Z 0) inferInstance), K.condExp_comap t ht (qcoef B v x) (B.hbar h)] with ω a1 a2
  rw [a1, Pi.sub_apply, a2, condExp_const (K.measurable_Z 0).comap_le, integral_quad_Z H K, integral_quad_exp H K, UpperBlock.Ymean]
  simp only [Q₂_mulVec]
  ring

/-- The semigroup of the second equation is the conditional mean `Ymean`, up to the mean. -/
private theorem coeFn_semigroup_free (H : BlockBds C c B) (K : IsCoupling B h b 𝓕 P k₀ Z) (v : B.Fld) (t : ℝ) (ht : 0 ≤ t) (y : TorusSite B.N) :
    liftZ K (diffusionSemigroup b (gibbsMeasure (freeEnergy B h)) t (memLp_free H h v y).toLp) =ᵐ[P] fun ω => B.Ymean h v t (Z 0 ω) y + quadMean B h v y := by
  filter_upwards [coeFn_liftZ K (diffusionSemigroup b (gibbsMeasure (freeEnergy B h)) t (memLp_free H h v y).toLp), K.condExp_free t ht _ (memLp_free H h v y), K.condExp_Z t ht (qcoef B v y) (B.hbar h)]
    with ω a1 a2 a3
  rw [a1, ← a2, a3, integral_quad_Z H K, integral_quad_exp H K, UpperBlock.Ymean]
  simp only [Q₂_mulVec]
  ring

/-- The weight `(1+|q|)²` is in `L²` of the Gaussian law. -/
private theorem memLp_weight (H : BlockBds C c B) (K : IsCoupling B h b 𝓕 P k₀ Z) : MemLp (fun ω => (1 + ‖Z 0 ω‖) ^ 2) 2 P := by
  have hP := K.prob
  have hG := isGaussian_gauss B
  have h1 : MemLp (fun q : B.Fld => q) 4 B.gauss := IsGaussian.memLp_id B.gauss 4 (by simp)
  have h2 : MemLp (fun ω => Z 0 ω) 4 P := h1.comp_measurePreserving ⟨K.measurable_Z 0, K.map_Z H 0⟩
  have h3 : MemLp (fun _ : Ω => (1 : ℝ)) 4 P := memLp_const 1
  have h4 : MemLp (fun ω => 1 + ‖Z 0 ω‖) 4 P := h3.add h2.norm
  have h5 : MemLp (fun ω => (1 + ‖Z 0 ω‖) * (1 + ‖Z 0 ω‖)) 2 P := h4.mul h4
  simpa only [sq] using h5

/-- **The expression for the second process is `Ψ(k̃(0))` plus a vector that is not random.** -/
private theorem coeFn_integral_free (H : BlockBds C c B) (hb : bᵀ * b = B.D) (K : IsCoupling B h b 𝓕 P k₀ Z) (v : B.Fld) (x : TorusSite B.N) :
    (∫ t in Set.Ioi (0 : ℝ), ∑ y, NormedSpace.exp (-t • B.S) x y • liftZ K (diffusionSemigroup b (gibbsMeasure (freeEnergy B h)) t (memLp_free H h v y).toLp) : Lp ℝ 2 P) =ᵐ[P]
      fun ω => (∫ t in Set.Ioi (0 : ℝ), NormedSpace.exp (-t • B.S) *ᵥ B.Ymean h v t (Z 0 ω)) x + ∑ y, (∫ t in Set.Ioi (0 : ℝ), NormedSpace.exp (-t • B.S) x y) * quadMean B h v y := by
  have hP := K.prob
  obtain ⟨Φ, hΦ, he, κ, hκ, hbd⟩ := exists_Ymean H h v
  let G : ℝ → Ω → ℝ := fun t ω => ∑ y, NormedSpace.exp (-t • B.S) x y * (Φ t (Z 0 ω) y + quadMean B h v y)
  have mΦ (y : TorusSite B.N) : Measurable fun p : ℝ × Ω => Φ p.1 (Z 0 p.2) y := (((continuous_apply y).comp hΦ).measurable).comp (measurable_fst.prodMk ((K.measurable_Z 0).comp measurable_snd))
  have hGm : StronglyMeasurable (Function.uncurry G) :=
    (Finset.measurable_sum _ fun y _ => (((continuous_exp_entry B x y).measurable.comp measurable_fst).mul ((mΦ y).add_const _))).stronglyMeasurable
  have hΦL (t : ℝ) (y : TorusSite B.N) : MemLp (fun ω => Φ t (Z 0 ω) y) 2 P :=
    ((memLp_weight H K).const_mul κ).mono' ((mΦ y).comp measurable_prodMk_left).aestronglyMeasurable (ae_of_all _ fun ω => hbd t (Z 0 ω) y)
  have hGL (t : ℝ) : MemLp (G t) 2 P := memLp_finsetSum _ fun y _ => ((hΦL t y).add (memLp_const _)).const_mul _
  have hGe (t : ℝ) (ht : t ∈ Set.Ioi (0 : ℝ)) : ∑ y, NormedSpace.exp (-t • B.S) x y • liftZ K (diffusionSemigroup b (gibbsMeasure (freeEnergy B h)) t (memLp_free H h v y).toLp) = (hGL t).toLp (G t) := by
    refine Lp.ext ((Lp.coeFn_finsetSum _ _).trans ?_)
    filter_upwards [(hGL t).coeFn_toLp, ae_all_iff.2 fun y => coeFn_semigroup_free H K v t (le_of_lt ht) y,
      ae_all_iff.2 fun y => Lp.coeFn_smul (NormedSpace.exp (-t • B.S) x y) (liftZ K (diffusionSemigroup b (gibbsMeasure (freeEnergy B h)) t (memLp_free H h v y).toLp))] with ω a1 a2 a3
    rw [a1, Finset.sum_apply]
    exact sum_congr rfl fun y _ => by rw [a3 y, Pi.smul_apply, a2 y, smul_eq_mul, he t (le_of_lt ht)]
  have hi0 := exists_resolvent_free H hb h (fun y => (memLp_free H h v y).toLp) x
  have hi1 : IntegrableOn (fun t : ℝ => ∑ y, NormedSpace.exp (-t • B.S) x y • liftZ K (diffusionSemigroup b (gibbsMeasure (freeEnergy B h)) t (memLp_free H h v y).toLp)) (Set.Ioi 0) := by
    refine ((liftZ K).toContinuousLinearMap.integrable_comp hi0).congr (ae_of_all _ fun t => ?_)
    change liftZ K (∑ y, _) = _
    rw [map_sum]
    exact sum_congr rfl fun y _ => map_smul _ _ _
  have hi2 : IntegrableOn (fun t => (hGL t).toLp (G t)) (Set.Ioi 0) := hi1.congr ((ae_restrict_mem measurableSet_Ioi).mono hGe)
  rw [setIntegral_congr_fun measurableSet_Ioi hGe]
  refine (coeFn_integral_toLp hGm hGL hi2).trans (ae_of_all _ fun ω => ?_)
  have hY := integrableOn_Ymean H h v (Z 0 ω)
  have e1 : ∫ t in Set.Ioi (0 : ℝ), G t ω = ∫ t in Set.Ioi (0 : ℝ), ((NormedSpace.exp (-t • B.S) *ᵥ B.Ymean h v t (Z 0 ω)) x + ∑ y, NormedSpace.exp (-t • B.S) x y * quadMean B h v y) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    simp only [G, he t (le_of_lt ht), mul_add, sum_add_distrib]
    rfl
  have i1 (y : TorusSite B.N) : IntegrableOn (fun t : ℝ => NormedSpace.exp (-t • B.S) x y * quadMean B h v y) (Set.Ioi 0) := (integrableOn_exp_entry H x y).mul_const _
  have e2 := eval_integral hY.eval x
  change ∫ t in Set.Ioi (0 : ℝ), G t ω = (∫ t in Set.Ioi (0 : ℝ), NormedSpace.exp (-t • B.S) *ᵥ B.Ymean h v t (Z 0 ω)) x + ∑ y, (∫ t in Set.Ioi (0 : ℝ), NormedSpace.exp (-t • B.S) x y) * quadMean B h v y
  rw [e1, integral_add (hY.eval x) (integrable_finsetSum _ fun y _ => i1 y), integral_finsetSum _ fun y _ => i1 y, e2]
  simp only [integral_mul_const]

/-- **The comparison of the two expressions** (the end of the proof of Lemma 19.6, lines 8425–8432). -/
theorem gauss_side (H : BlockBds C c B) (hb : bᵀ * b = B.D) (K : IsCoupling B h b 𝓕 P k₀ Z) (v : B.Fld) : ∃ (R : TorusSite B.N → Lp ℝ 2 P) (r : B.Fld), (∀ x, R x =ᵐ[P] fun ω => B.Ψ h v (Z 0 ω) x + r x) ∧
    ∀ w : TorusSite B.N → Lp ℝ 2 (B.obs h),
      (∀ x, IntegrableOn (fun t : ℝ => ∑ y, NormedSpace.exp (-t • B.S) x y • diffusionSemigroup b (B.obs h) t (memLp_quad_obs H h (qcoef B v y)).toLp) (Set.Ioi 0) ∧
        w x = ∫ t in Set.Ioi (0 : ℝ), ∑ y, NormedSpace.exp (-t • B.S) x y • diffusionSemigroup b (B.obs h) t (memLp_quad_obs H h (qcoef B v y)).toLp) →
      ∑ x, ‖liftK K ((memLp_quad_obs H h (qcoef B v x)).toLp + w x - ∑ y, B.S x y • w y) - R x‖ ^ 2 ≤ (2 * (B.ρ / 2)⁻¹) ^ 2 * ((quadConst C c * (B.ε ^ 2 / B.ρ)) ^ 2 * B.normSq h v) := by
  have hP := K.prob
  have hB := H.contractive
  obtain ⟨β, hβ, hd, hs⟩ := quad_diff H K v
  let f' : TorusSite B.N → Lp ℝ 2 P := fun y => liftZ K (memLp_free H h v y).toLp
  let W : TorusSite B.N → Lp ℝ 2 P := fun x => ∫ t in Set.Ioi (0 : ℝ), ∑ y, NormedSpace.exp (-t • B.S) x y • liftZ K (diffusionSemigroup b (gibbsMeasure (freeEnergy B h)) t (memLp_free H h v y).toLp)
  let n : B.Fld := fun x => ∑ y, (∫ t in Set.Ioi (0 : ℝ), NormedSpace.exp (-t • B.S) x y) * quadMean B h v y
  refine ⟨fun x => f' x + W x - ∑ y, B.S x y • W y, fun x => quadMean B h v x + n x - ∑ y, B.S x y * n y, fun x => ?_, fun w hw => ?_⟩
  · filter_upwards [Lp.coeFn_sub (f' x + W x) (∑ y, B.S x y • W y), Lp.coeFn_add (f' x) (W x), Lp.coeFn_finsetSum univ fun y => B.S x y • W y, ae_all_iff.2 fun y => Lp.coeFn_smul (B.S x y) (W y),
      ae_all_iff.2 fun y => coeFn_integral_free H hb K v y, coeFn_liftZ K (memLp_free H h v x).toLp, K.preserving_free.quasiMeasurePreserving.ae_eq_comp (memLp_free H h v x).coeFn_toLp] with ω a1 a2 a3 a4 a5 a6 a7
    have e1 : ∑ y, (B.S x y • W y) ω = ∑ y, B.S x y * ((∫ t in Set.Ioi (0 : ℝ), NormedSpace.exp (-t • B.S) *ᵥ B.Ymean h v t (Z 0 ω)) y + n y) :=
      sum_congr rfl fun y _ => by rw [a4 y, Pi.smul_apply, smul_eq_mul]; exact congrArg _ (a5 y)
    have e2 : W x ω = (∫ t in Set.Ioi (0 : ℝ), NormedSpace.exp (-t • B.S) *ᵥ B.Ymean h v t (Z 0 ω)) x + n x := a5 x
    have e3 : f' x ω = B.Y h v (Z 0 ω) x + quadMean B h v x := by
      refine a6.trans (Eq.trans a7 ?_)
      simp only [UpperBlock.Y, quadMean, Q₂_mulVec, Function.comp_apply, sub_add_cancel]
    rw [a1, Pi.sub_apply, a2, Pi.add_apply, a3, Finset.sum_apply, e1, e2, e3, UpperBlock.Ψ, Matrix.sub_mulVec, Matrix.one_mulVec]
    simp only [Pi.add_apply, Pi.sub_apply, mul_add, sum_add_distrib, Matrix.mulVec, dotProduct]
    ring
  · set M := √((quadConst C c * (B.ε ^ 2 / B.ρ)) ^ 2 * B.normSq h v) with hM
    have hM2 : M ^ 2 = (quadConst C c * (B.ε ^ 2 / B.ρ)) ^ 2 * B.normSq h v := Real.sq_sqrt (mul_nonneg (sq_nonneg _) (normSq_nonneg h v))
    rw [← hM2, ← mul_pow]
    have hlift (x : TorusSite B.N) : liftK K ((memLp_quad_obs H h (qcoef B v x)).toLp + w x - ∑ y, B.S x y • w y) =
        liftK K (memLp_quad_obs H h (qcoef B v x)).toLp + liftK K (w x) - ∑ y, B.S x y • liftK K (w y) := by
      rw [map_sub, map_add, map_sum]
      exact congrArg _ (sum_congr rfl fun y _ => map_smul _ _ _)
    have hsum (t : ℝ) (x : TorusSite B.N) : liftK K (∑ y, NormedSpace.exp (-t • B.S) x y • diffusionSemigroup b (B.obs h) t (memLp_quad_obs H h (qcoef B v y)).toLp) =
        ∑ y, NormedSpace.exp (-t • B.S) x y • liftK K (diffusionSemigroup b (B.obs h) t (memLp_quad_obs H h (qcoef B v y)).toLp) := by
      rw [map_sum]
      exact sum_congr rfl fun y _ => map_smul _ _ _
    have hsumZ (t : ℝ) (x : TorusSite B.N) : liftZ K (∑ y, NormedSpace.exp (-t • B.S) x y • diffusionSemigroup b (gibbsMeasure (freeEnergy B h)) t (memLp_free H h v y).toLp) =
        ∑ y, NormedSpace.exp (-t • B.S) x y • liftZ K (diffusionSemigroup b (gibbsMeasure (freeEnergy B h)) t (memLp_free H h v y).toLp) := by
      rw [map_sum]
      exact sum_congr rfl fun y _ => map_smul _ _ _
    have hsq {f g : TorusSite B.N → Lp ℝ 2 P} (hfg : ∀ y, ‖f y - g y‖ ≤ β y) : ∑ y, ‖f y - g y‖ ^ 2 ≤ M ^ 2 := by
      rw [hM2]
      exact (sum_le_sum fun y _ => pow_le_pow_left₀ (norm_nonneg _) (hfg y) 2).trans hs
    simp only [hlift]
    refine compare (A := fun t y => liftK K (diffusionSemigroup b (B.obs h) t (memLp_quad_obs H h (qcoef B v y)).toLp))
      (A' := fun t y => liftZ K (diffusionSemigroup b (gibbsMeasure (freeEnergy B h)) t (memLp_free H h v y).toLp)) (half_pos H.rho_pos) (by linarith [H.rho_le_one, H.rho_nonneg])
      (S_sub_posSemidef hB H.mass_le) (one_sub_S_posSemidef hB) (Real.sqrt_nonneg _) (fun x => ?_) (fun x => ?_) (hsq fun y => ?_) (fun t ht => hsq fun y => norm_semigroup_sub_le H K v hβ hd t ht.le y) (fun x => ?_) fun x => rfl
    · exact ((liftK K).toContinuousLinearMap.integrable_comp (hw x).1).congr (ae_of_all _ fun t => hsum t x)
    · exact ((liftZ K).toContinuousLinearMap.integrable_comp (exists_resolvent_free H hb h (fun y => (memLp_free H h v y).toLp) x)).congr (ae_of_all _ fun t => hsumZ t x)
    · refine norm_le_of_ae (hβ y) (g := fun ω => quad (qcoef B v y) (k₀ 0 ω) - quad (qcoef B v y) (B.hbar h + Z 0 ω)) ?_ (hd 0 y)
      filter_upwards [Lp.coeFn_sub (liftK K (memLp_quad_obs H h (qcoef B v y)).toLp) (f' y), coeFn_liftK K (memLp_quad_obs H h (qcoef B v y)).toLp, coeFn_liftZ K (memLp_free H h v y).toLp,
        K.preserving_free.quasiMeasurePreserving.ae_eq_comp (memLp_free H h v y).coeFn_toLp, K.preserving_k.quasiMeasurePreserving.ae_eq_comp (memLp_quad_obs H h (qcoef B v y)).coeFn_toLp] with ω a1 a2 a3 a4 a5
      rw [a1, Pi.sub_apply, a2]
      exact congrArg₂ _ a5 (a3.trans a4)
    · rw [(hw x).2]
      refine ((liftK K).toContinuousLinearMap.integral_comp_comm (hw x).1).symm.trans (integral_congr_ae (ae_of_all _ fun t => hsum t x))

end Phi44Eps.Proofs.GaussReduction
