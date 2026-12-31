module

public import Phi44.Defs.P1.Gibbs
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
Singleton DLR integration by parts. The energy is the finite-region energy
of paper line 2703, and the pairing is used at line 5019.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace Phi44.Proofs.Grad

private abbrev singleton (x : Site) : Finset Site := {x}

private def updateEnergy (g mass h : ℝ) (x : Site) (η : Field) (t : ℝ) : ℝ :=
  localEnergy g mass h (singleton x) (Function.update η x t)

private theorem measurable_update_pair (x : Site) :
    Measurable (fun z : Field × ℝ => Function.update z.1 x z.2) := by
  apply Measurable.of_eval
  intro y
  by_cases hy : y = x
  · subst y
    simpa only [Function.update_self] using measurable_snd
  · simp only [Function.update_of_ne hy]
    exact (measurable_pi_apply y).comp measurable_fst

private theorem continuous_energy (g mass h : ℝ) (x : Site) :
    Continuous (localEnergy g mass h (singleton x)) := by
  change Continuous (fun φ => localEnergy g mass h ({x} : Finset Site) φ)
  unfold localEnergy latticeGrad
  simp only [Finset.sum_singleton]
  have hc (y : Site) : Continuous (fun φ : Field => φ y) := continuous_apply y
  refine (((continuous_finsetSum _ fun k _ => ?_).add
    (continuous_const.mul ((hc x).pow 2))).add
      (continuous_const.mul ((hc x).pow 4))).sub (continuous_const.mul (hc x))
  refine (((hc _).sub (hc _)).pow 2 |>.div_const _).add ?_
  split
  · exact continuous_const
  · exact ((hc _).sub (hc _)).pow 2 |>.div_const _

private def weight (g mass h : ℝ) (x : Site) (η : Field) (t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-updateEnergy g mass h x η t))

private theorem measurable_weight (g mass h : ℝ) (x : Site) :
    Measurable (fun z : Field × ℝ => weight g mass h x z.1 z.2) :=
  ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
    (((continuous_energy g mass h x).measurable.comp (measurable_update_pair x)).neg))

private def normalization (g mass h : ℝ) (x : Site) (η : Field) : ℝ≥0∞ :=
  (∫⁻ t, weight g mass h x η t)⁻¹

private theorem measurable_weight_slice (g mass h : ℝ) (x : Site) (η : Field) :
    Measurable (weight g mass h x η) := by
  have h := (measurable_weight g mass h x).comp
    ((measurable_const (a := η)).prodMk (measurable_id (α := ℝ)))
  exact h

private theorem singleton_formula (g mass h : ℝ) (x : Site) (η : Field) :
    specification g mass h (singleton x) η =
      normalization g mass h x η • (volume.withDensity (weight g mass h x η)).map
        (Function.update η x) := by
  let : Unique (↥(singleton x)) :=
    ⟨⟨⟨x, Finset.mem_singleton_self x⟩⟩, fun y => Subtype.ext (Finset.mem_singleton.mp y.property)⟩
  let e := MeasurableEquiv.funUnique (↥(singleton x)) ℝ
  have he : MeasurePreserving e := volume_preserving_funUnique (↥(singleton x)) ℝ
  have hglue (ζ : ↥(singleton x) → ℝ) :
      glue (singleton x) ζ η = Function.update η x (e ζ) := by
    funext y
    by_cases hy : y = x
    · subst y
      simp only [glue, Function.update_self, Finset.mem_singleton_self, dite_true]
      rfl
    · have hnot : y ∉ singleton x := fun hy' => hy (Finset.mem_singleton.mp hy')
      simp only [glue, hnot, dite_false, Function.update_of_ne hy]
  have hw (ζ : ↥(singleton x) → ℝ) :
      boltzmannWeight g mass h (singleton x) η ζ = weight g mass h x η (e ζ) := by
    rw [boltzmannWeight, hglue]
    rfl
  have hw' : boltzmannWeight g mass h (singleton x) η = weight g mass h x η ∘ e := funext hw
  have hg' : (fun ζ => glue (singleton x) ζ η) = Function.update η x ∘ e := funext hglue
  unfold specification normalization
  rw [hw', hg', ← Measure.map_map (measurable_update η) e.measurable]
  have hi : (∫⁻ ζ, (weight g mass h x η ∘ e) ζ) = ∫⁻ t, weight g mass h x η t :=
    he.lintegral_comp_emb e.measurableEmbedding _
  rw [hi]
  congr 2
  ext A hA
  rw [Measure.map_apply e.measurable hA, withDensity_apply _ (e.measurable hA),
    withDensity_apply _ hA, ← lintegral_indicator (e.measurable hA), ← lintegral_indicator hA]
  exact he.lintegral_comp_emb e.measurableEmbedding (A.indicator (weight g mass h x η))

private def singletonKernel (g mass h : ℝ) (x : Site) : Kernel Field Field where
  toFun := specification g mass h (singleton x)
  measurable' := by
    apply Measure.measurable_of_measurable_coe
    intro A hA
    simp_rw [singleton_formula, Measure.smul_apply, smul_eq_mul,
      Measure.map_apply (measurable_update _) hA, withDensity_apply _ (measurable_update _ hA),
      ← lintegral_indicator (measurable_update _ hA)]
    apply Measurable.mul
    · exact ((measurable_weight g mass h x).lintegral_prod_right').inv
    · let f : Field × ℝ → ℝ≥0∞ :=
        ((fun z : Field × ℝ => Function.update z.1 x z.2) ⁻¹' A).indicator
          (fun z => weight g mass h x z.1 z.2)
      have hf : Measurable f := (measurable_weight g mass h x).indicator (measurable_update_pair x hA)
      exact hf.lintegral_prod_right'


private theorem weighted_parts (E F D : ℝ → ℝ) (c : ℝ)
    (hE : Differentiable ℝ E) (hd : ∀ t, HasDerivAt F (D t) t)
    (hF : Integrable (fun t => (c * Real.exp (-E t)) * F t))
    (hD : Integrable (fun t => (c * Real.exp (-E t)) * D t))
    (hP : Integrable (fun t => F t * (c * Real.exp (-E t)) * deriv E t)) :
    ∫ t, (c * Real.exp (-E t)) * D t =
      ∫ t, F t * (c * Real.exp (-E t)) * deriv E t := by
  rw [← sub_eq_zero, ← integral_sub hD hP]
  apply integral_eq_zero_of_hasDerivAt_of_integrable (f := fun t => (c * Real.exp (-E t)) * F t)
  · intro t
    convert (((hE t).hasDerivAt.neg.exp.const_mul c).fun_mul (hd t)) using 1
    simp only [Pi.neg_apply]
    ring
  · exact hD.sub hP
  · exact hF

private theorem updateEnergy_differentiable (g mass h : ℝ) (x : Site) (η : Field) :
    Differentiable ℝ (updateEnergy g mass h x η) := by
  intro t
  have upd (y : Site) : DifferentiableAt ℝ (fun r => Function.update η x r y) t := by
    by_cases hy : y = x
    · subst y
      simp only [Function.update_self]
      exact differentiableAt_id
    · simpa only [Function.update_of_ne hy] using
        (differentiableAt_const (c := η y) : DifferentiableAt ℝ (fun _ : ℝ => η y) t)
  unfold updateEnergy localEnergy latticeGrad singleton
  simp only [Finset.sum_singleton]
  refine ((DifferentiableAt.fun_sum fun k _ => ?_).add
    ((upd x).pow 2 |>.const_mul _)).add ((upd x).pow 4 |>.const_mul _) |>.sub
    ((upd x).const_mul _)
  refine (((upd _).sub (upd _)).pow 2 |>.div_const _).add ?_
  split
  · exact differentiableAt_const _
  · exact ((upd _).sub (upd _)).pow 2 |>.div_const _

/-- The derivative of the singleton energy, in its interior spin. -/
@[expose] public def singletonForce (g mass h : ℝ) (x : Site) (φ : Field) : ℝ :=
  deriv (fun t => localEnergy g mass h {x} (Function.update φ x t)) (φ x)

private theorem unitVec_ne_zero (k : Fin 4) : unitVec k ≠ 0 := by
  intro hk
  have he := congrFun hk k
  simp only [unitVec, Pi.single_eq_same, Pi.zero_apply, one_ne_zero] at he

/-- The force of the singleton law is the local quartic force. -/
public theorem singletonForce_eq (g mass h : ℝ) (x : Site) (φ : Field) :
    singletonForce g mass h x φ =
      -latticeLaplacian φ x + mass * φ x + g * φ x ^ 3 - h := by
  have hp (k : Fin 4) : x + unitVec k ≠ x := by
    intro hk
    exact unitVec_ne_zero k (add_left_cancel (hk.trans (add_zero x).symm))
  have hm (k : Fin 4) : x - unitVec k ≠ x := by
    intro hk
    exact unitVec_ne_zero k (sub_eq_self.mp hk)
  have he (r : ℝ) : localEnergy g mass h {x} (Function.update φ x r) =
      (∑ k, ((φ (x + unitVec k) - r) ^ 2 / 2 + (r - φ (x - unitVec k)) ^ 2 / 2)) +
      mass / 2 * r ^ 2 + g / 4 * r ^ 4 - h * r := by
    unfold localEnergy latticeGrad
    simp only [Finset.sum_singleton, Function.update_self, sub_add_cancel,
      Function.update_of_ne (hp _), Finset.mem_singleton, hm, ite_false,
      Function.update_of_ne (hm _)]
  unfold singletonForce
  simp_rw [he]
  have hid : HasDerivAt id 1 (φ x) := hasDerivAt_id _
  have hb (k : Fin 4) : HasDerivAt
      (fun r => (φ (x + unitVec k) - r) ^ 2 / 2 + (r - φ (x - unitVec k)) ^ 2 / 2)
      (-(φ (x + unitVec k) + φ (x - unitVec k) - 2 * φ x)) (φ x) := by
    convert ((((hid.const_sub (φ (x + unitVec k))).pow 2).div_const 2).add
      (((hid.sub_const (φ (x - unitVec k))).pow 2).div_const 2)) using 1
    · funext r
      simp only [Pi.add_apply, Pi.pow_apply, id_eq]
    · norm_num
      ring
  have hs := HasDerivAt.sum (u := Finset.univ) fun k _ => hb k
  have hd := ((hs.add ((hid.pow 2).const_mul (mass / 2))).add
    ((hid.pow 4).const_mul (g / 4))).sub (hid.const_mul h)
  trans ∑ k, -(φ (x + unitVec k) + φ (x - unitVec k) - 2 * φ x) +
      mass / 2 * (2 * φ x ^ (2 - 1) * 1) + g / 4 * (4 * φ x ^ (4 - 1) * 1) - h * 1
  · convert hd.deriv using 2
    · funext t
      simp only [Pi.sub_apply, Pi.add_apply, Finset.sum_apply, Pi.pow_apply, id_eq]
    · simp only [id_eq, Nat.cast_ofNat]
  · rw [latticeLaplacian, ← Finset.sum_neg_distrib]
    norm_num
    ring

private theorem update_force (g mass h : ℝ) (x : Site) (η : Field) (t : ℝ) :
    singletonForce g mass h x (Function.update η x t) =
      deriv (updateEnergy g mass h x η) t := by
  simp only [singletonForce, Function.update_self, Function.update_idem]
  rfl

private theorem fibre_parts {g mass h : ℝ} (x : Site) (η : Field)
    (F D P : Field → ℝ)
    (hF : Measurable F) (hD : Measurable D) (hP : Measurable P)
    (hd : ∀ t, HasDerivAt (fun r => F (Function.update η x r))
      (D (Function.update η x t)) t)
    (hp : ∀ φ, P φ = F φ * singletonForce g mass h x φ)
    (hμ : IsProbabilityMeasure (specification g mass h (singleton x) η))
    (hFi : Integrable F (specification g mass h (singleton x) η))
    (hDi : Integrable D (specification g mass h (singleton x) η))
    (hPi : Integrable P (specification g mass h (singleton x) η)) :
    (∫ φ, D φ ∂specification g mass h (singleton x) η) =
      ∫ φ, P φ ∂specification g mass h (singleton x) η := by
  let c := normalization g mass h x η
  let ρ := fun t => c * weight g mass h x η t
  let T := Function.update η x
  have hT : Measurable T := measurable_update _
  have hm : Measurable ρ := measurable_const.mul (measurable_weight_slice g mass h x η)
  have hspec : specification g mass h (singleton x) η = (volume.withDensity ρ).map T := by
    rw [singleton_formula, ← Measure.map_smul,
      ← withDensity_smul _ (measurable_weight_slice g mass h x η)]
    · rfl
    · exact hT.aemeasurable
  have hc : c ≠ ∞ := by
    intro hc
    have hv : (volume.withDensity ρ : Measure ℝ) Set.univ = ∞ := by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      have hρ : ρ = fun _ => ∞ := by
        funext t
        change c * weight g mass h x η t = ∞
        rw [hc, ENNReal.top_mul]
        simp [weight, Real.exp_pos]
      rw [hρ]
      simp
    have hu := hμ.measure_univ
    rw [hspec, Measure.map_apply hT MeasurableSet.univ, Set.preimage_univ, hv] at hu
    exact ENNReal.top_ne_one hu
  have hfinite : ∀ᵐ t : ℝ, ρ t < ∞ :=
    Eventually.of_forall fun _ => ENNReal.mul_lt_top hc.lt_top ENNReal.ofReal_lt_top
  have hρ (t : ℝ) : (ρ t).toReal = c.toReal * Real.exp (-updateEnergy g mass h x η t) := by
    unfold ρ weight
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le]
  have hw (G : Field → ℝ) (hmG : Measurable G)
      (hi : Integrable G (specification g mass h (singleton x) η)) :
      Integrable (fun t => (ρ t).toReal * G (T t)) := by
    have hi' := (integrable_map_measure hmG.aestronglyMeasurable hT.aemeasurable).mp (hspec ▸ hi)
    exact (integrable_withDensity_iff_integrable_smul' hm hfinite).mp hi'
  rw [hspec, integral_map hT.aemeasurable hD.aestronglyMeasurable,
    integral_map hT.aemeasurable hP.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hm hfinite,
    integral_withDensity_eq_integral_toReal_smul hm hfinite]
  have hpt (t : ℝ) : P (T t) = F (T t) * deriv (updateEnergy g mass h x η) t :=
    (hp _).trans (congrArg (F (T t) * ·) (update_force g mass h x η t))
  have reorder (t : ℝ) : (ρ t).toReal * P (T t) =
      F (T t) * (ρ t).toReal * deriv (updateEnergy g mass h x η) t := by
    rw [hpt]
    ring
  simp_rw [smul_eq_mul, reorder, hρ]
  apply weighted_parts _ _ _ _ (updateEnergy_differentiable g mass h x η) hd
  · simpa only [hρ] using hw F hF hFi
  · simpa only [hρ] using hw D hD hDi
  · have hi := hw P hP hPi
    simp_rw [reorder, hρ] at hi
    exact hi


/-- Singleton DLR integration by parts for fibrewise differentiable tests with integrable
test, derivative and force pairing. -/
public theorem singleton_integration_by_parts {g mass h : ℝ} {μ : Measure Field}
    (hGibbs : IsGibbs g mass h μ) (x : Site)
    (hprob : ∀ η, IsProbabilityMeasure (specification g mass h {x} η))
    (F D P : Field → ℝ)
    (hF : Measurable F) (hD : Measurable D) (hP : Measurable P)
    (hd : ∀ η t, HasDerivAt (fun r => F (Function.update η x r))
      (D (Function.update η x t)) t)
    (hp : ∀ φ, P φ = F φ * singletonForce g mass h x φ)
    (hFi : Integrable F μ) (hDi : Integrable D μ) (hPi : Integrable P μ) :
    (∫ φ, D φ ∂μ) = ∫ φ, P φ ∂μ := by
  let : IsProbabilityMeasure μ := hGibbs.1
  let γ := singletonKernel g mass h x
  let : IsMarkovKernel γ := ⟨hprob⟩
  let κ := Kernel.const Unit μ
  have hcomp : (γ ∘ₖ κ) () = μ := by
    ext A hA
    rw [Kernel.comp_apply' _ _ _ hA, Kernel.const_apply]
    exact (hGibbs.2 {x} A hA).symm
  have hFic : Integrable F ((γ ∘ₖ κ) ()) := hcomp.symm ▸ hFi
  have hDic : Integrable D ((γ ∘ₖ κ) ()) := hcomp.symm ▸ hDi
  have hPic : Integrable P ((γ ∘ₖ κ) ()) := hcomp.symm ▸ hPi
  rw [← hcomp, Kernel.integral_comp hDic, Kernel.integral_comp hPic]
  apply integral_congr_ae
  filter_upwards [hFic.ae_of_comp, hDic.ae_of_comp, hPic.ae_of_comp] with η hηF hηD hηP
  exact fibre_parts x η F D P hF hD hP (hd η) hp (hprob η) hηF hηD hηP

end Phi44.Proofs.Grad
