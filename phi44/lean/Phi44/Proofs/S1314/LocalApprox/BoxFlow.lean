module

public import Phi44.Proofs.S1314.LocalApprox.BoxPotential
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Phi44.Proofs.S1314.TorusRev.Infra.Semigroup.ForcedGlobal
import Phi44.Proofs.S1314.TorusRev.Infra.Semigroup.Variational
import Phi44.Proofs.S1314.TorusRev.Infra.Semigroup.PathContinuity
import Phi44.Proofs.S1314.TorusRev.Infra.Semigroup2.FlowContinuity
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Box solution and conditional first variation

The zero exterior dynamics in the proof of Theorem D, lines 4981–4985, is
constructed for any continuous additive driver. With the law of the driver
fixed, the first variation gives a bounded continuous function of the initial
box spins.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped NNReal Gradient Topology

namespace Phi44.Proofs.LocalApprox

open TorusRev.Infra

variable (ρ : ℕ) (m g : ℝ) (hg : 0 ≤ g)

abbrev BoxDriver := C(ℝ≥0, BoxE (box ρ))

/-- The box path of paper line 4981 with an additive forcing path. -/
@[expose] def boxFlow (a : BoxE (box ρ)) (w : BoxDriver ρ) (t : ℝ) : Field :=
  boxExtend (gradientDiffusionPath (boxPotential m g) (contDiff_boxPotential m g) (-m)
    (boxPotential_hess m g hg) a w t.toNNReal)

theorem continuous_boxFlow (a : BoxE (box ρ)) (w : BoxDriver ρ) (x : Site) :
    Continuous (fun t => boxFlow ρ m g hg a w t x) := by
  by_cases hx : x ∈ box ρ
  · simp only [boxFlow, boxExtend, dite_eq_left hx]
    exact (PiLp.continuous_apply 2 (fun _ : box ρ => ℝ) ⟨x, hx⟩).comp
        ((gradientDiffusionPath (boxPotential m g) (contDiff_boxPotential m g) (-m)
          (boxPotential_hess m g hg) a w).continuous.comp continuous_real_toNNReal)
  · simpa only [boxFlow, boxExtend, dite_eq_right hx] using
      (continuous_const : Continuous (fun _ : ℝ => (0 : ℝ)))

theorem boxFlow_integral_eq (a : BoxE (box ρ)) (w : BoxDriver ρ) {x : Site} (hx : x ∈ box ρ)
    {t : ℝ} (ht : 0 ≤ t) :
    boxFlow ρ m g hg a w t x =
      a ⟨x, hx⟩ + (w t.toNNReal ⟨x, hx⟩ - w 0 ⟨x, hx⟩) +
        ∫ s in (0 : ℝ)..t, langevinDrift m g (boxFlow ρ m g hg a w s) x := by
  let Ψ := boxPotential (S := box ρ) m g
  let X := gradientDiffusionPath Ψ (contDiff_boxPotential m g) (-m) (boxPotential_hess m g hg) a w
  let p := PiLp.proj (𝕜 := ℝ) 2 (fun _ : box ρ => ℝ) ⟨x, hx⟩
  have hci : Continuous (fun s : ℝ => ∇ Ψ (X s.toNNReal)) :=
    (HelfferSjostrand.contDiff_gradient (contDiff_boxPotential m g) (m := 1) (by norm_num)).continuous.comp
      (X.continuous.comp continuous_real_toNNReal)
  have he := congrArg p (gradientDiffusionPath_apply Ψ (contDiff_boxPotential m g) (-m)
    (boxPotential_hess m g hg) a w t.toNNReal)
  simp only [map_add, map_sub, Real.coe_toNNReal _ ht] at he
  rw [← p.intervalIntegral_comp_comm (hci.intervalIntegrable _ _), sub_eq_add_neg,
    ← intervalIntegral.integral_neg] at he
  change p (X t.toNNReal) = _ at he
  simp only [boxFlow, boxExtend, dite_eq_left hx]
  refine he.trans ?_
  congr 1
  apply intervalIntegral.integral_congr
  intro s _
  exact neg_gradient_boxPotential_apply m g (X s.toNNReal) ⟨x, hx⟩

private theorem zero_mem : (0 : Site) ∈ box ρ := by
  simp only [box, Fintype.mem_piFinset, Finset.mem_Icc, Pi.zero_apply]
  exact fun _ => ⟨neg_nonpos.mpr (Int.natCast_nonneg _), Int.natCast_nonneg _⟩

private def boxDir : BoxE (box ρ) := PiLp.single 2 ⟨0, zero_mem ρ⟩ 1

private def boxJac (a : BoxE (box ρ)) (w : BoxDriver ρ) (t : ℝ) : BoxE (box ρ) :=
  fderiv ℝ (fun b => gradientDiffusionPath (boxPotential m g) (contDiff_boxPotential m g)
    (-m) (boxPotential_hess m g hg) b w t.toNNReal) a (boxDir ρ)

/-- The derivative of the box path with respect to the initial spin at zero. -/
def boxVariation (a : BoxE (box ρ)) (w : BoxDriver ρ) (t : ℝ) : Field :=
  boxExtend (boxJac ρ m g hg a w t)

/-- The box first variation solves the killed walk equation of paper line 4474. -/
theorem isBoxWalkSolution_boxVariation (a : BoxE (box ρ)) (w : BoxDriver ρ) :
    IsBoxWalkSolution ρ (fun t x => m + 3 * g * boxFlow ρ m g hg a w t x ^ 2)
      (boxVariation ρ m g hg a w) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨A, hA, _, hf⟩ := conditionalDerivativeFlow_path_variational (boxPotential m g)
      (contDiff_boxPotential m g) (-m) (boxPotential_hess m g hg) a w (T := 0) le_rfl
    unfold boxVariation boxJac
    rw [(hf 0 (by simp)).fderiv, hA, ContinuousLinearMap.id_apply]
    ext x
    by_cases hx : x ∈ box ρ
    · simp only [boxDir, boxExtend, dite_eq_left hx, PiLp.single_apply, Pi.single_apply,
        Subtype.mk.injEq]
    · have hne : x ≠ 0 := fun h => hx (h.symm ▸ zero_mem ρ)
      simp [boxExtend, hx, hne]
  · intro t x hx
    simp only [boxVariation, boxExtend, dite_eq_right hx]
  · intro x hx t ht
    obtain ⟨A, _, hA, hf⟩ := conditionalDerivativeFlow_path_variational (boxPotential m g)
      (contDiff_boxPotential m g) (-m) (boxPotential_hess m g hg) a w (T := t + 1) (by linarith)
    have htI : t ∈ Icc 0 (t + 1) := ⟨ht, by linarith⟩
    have hd := (hA t htI).clm_apply (hasDerivWithinAt_const t (Icc 0 (t + 1)) (boxDir ρ))
    simp only [map_zero, add_zero, ContinuousLinearMap.comp_apply, neg_apply] at hd
    rw [← (hf t htI).fderiv] at hd
    have hj : HasDerivWithinAt (boxJac ρ m g hg a w)
        (-(HelfferSjostrand.hess (boxPotential m g)
          (gradientDiffusionPath (boxPotential m g) (contDiff_boxPotential m g) (-m)
            (boxPotential_hess m g hg) a w t.toNNReal)) (boxJac ρ m g hg a w t))
        (Ici 0) t := by
      refine hd.congr_of_mem ?_ htI |>.mono_of_mem_nhdsWithin ?_
      · intro s hs
        exact congrArg (fun D : BoxE (box ρ) →L[ℝ] BoxE (box ρ) => D (boxDir ρ)) (hf s hs).fderiv
      · exact inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
          (Iic_mem_nhds (show t < t + 1 by linarith)))
    have hh := (PiLp.proj 2 (fun _ : box ρ => ℝ) ⟨x, hx⟩).hasFDerivAt.comp_hasDerivWithinAt t hj
    simp only [boxVariation, boxFlow, boxExtend, dite_eq_left hx, sub_eq_add_neg]
    simp only [PiLp.proj_apply, PiLp.neg_apply, hess_boxPotential_apply,
      neg_add_rev, neg_neg, boxLap] at hh
    rw [add_comm] at hh
    exact hh

/-- The box walk mass before averaging the noise, `∑_y υ_y(t)` in line 4981. -/
@[expose] def boxWalkMass (a : BoxE (box ρ)) (w : BoxDriver ρ) (t : ℝ) : ℝ :=
  ∑ x ∈ box ρ, boxVariation ρ m g hg a w t x

private theorem boxWalkMass_bound (hwalk : WalkBounds.Stmt)
    (a : BoxE (box ρ)) (w : BoxDriver ρ) (t : ℝ) :
    ‖boxWalkMass ρ m g hg a w t‖ ≤ Real.exp (|m| * (t.toNNReal : ℝ)) := by
  have h := hwalk.2.2.1 ρ m
    (fun s x => m + 3 * g * boxFlow ρ m g hg a w s x ^ 2)
    (boxVariation ρ m g hg a w)
    (fun x => continuous_const.add (continuous_const.mul
      ((continuous_boxFlow ρ m g hg a w x).pow 2)))
    (fun s x => le_add_of_nonneg_right (by positivity))
    (isBoxWalkSolution_boxVariation ρ m g hg a w) t.toNNReal t.toNNReal.2
  have he : boxWalkMass ρ m g hg a w t = boxWalkMass ρ m g hg a w t.toNNReal := by
    simp only [boxWalkMass, boxVariation, boxJac, Real.toNNReal_coe]
  rw [he, boxWalkMass, Real.norm_of_nonneg (Finset.sum_nonneg fun x _ => (h.1 x).1)]
  exact h.2

private theorem measurable_boxWalkMass (a : BoxE (box ρ)) (t : ℝ) :
    Measurable (fun w => boxWalkMass ρ m g hg a w t) := by
  let F (w : BoxDriver ρ) (b : BoxE (box ρ)) :=
    gradientDiffusionPath (boxPotential m g) (contDiff_boxPotential m g) (-m)
      (boxPotential_hess m g hg) b w t.toNNReal
  let d := boxDir ρ
  let δ (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹
  have hc (b : BoxE (box ρ)) : Continuous (fun w => F w b) :=
    (continuous_gradientDiffusionPath_eval (boxPotential m g) (contDiff_boxPotential m g)
      (-m) (boxPotential_hess m g hg) t.toNNReal).comp (continuous_const.prodMk continuous_id)
  have hm : Measurable (fun w => boxJac ρ m g hg a w t) := by
    refine measurable_of_tendsto_metrizable
      (f := fun n w => (δ n)⁻¹ • (F w (a + δ n • d) - F w a))
      (fun n => (((hc (a + δ n • d)).sub (hc a)).const_smul ((δ n)⁻¹)).measurable) (tendsto_pi_nhds.mpr fun w => ?_)
    obtain ⟨A, _, _, hA⟩ := conditionalDerivativeFlow_path_variational (boxPotential m g)
      (contDiff_boxPotential m g) (-m) (boxPotential_hess m g hg) a w (T := t.toNNReal) t.toNNReal.2
    have ht : (t.toNNReal : ℝ) ∈ Icc 0 (t.toNNReal : ℝ) := ⟨t.toNNReal.2, le_rfl⟩
    have hf : HasFDerivAt (F w) (A t.toNNReal) a := by
      simpa only [F, Real.toNNReal_coe] using hA _ ht
    let l (s : ℝ) := a + s • d
    have hl : HasDerivAt l d 0 := by
      simpa only [l, id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add a
    have hfa : HasFDerivAt (F w) (A t.toNNReal) (l 0) := by simpa [l] using hf
    have hs := (hfa.comp_hasDerivAt 0 hl).tendsto_slope_zero_right
    have hδ : Tendsto δ atTop (𝓝[Set.Ioi 0] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop),
        Eventually.of_forall fun n => by simp only [mem_Ioi, δ]; positivity⟩
    rw [show boxJac ρ m g hg a w t = A t.toNNReal d from
      congrArg (fun D : BoxE (box ρ) →L[ℝ] BoxE (box ρ) => D d) hf.fderiv]
    simpa [slope, l, Function.comp_def] using hs.comp hδ
  change Measurable (fun w => ∑ x ∈ box ρ, boxExtend (boxJac ρ m g hg a w t) x)
  apply Finset.measurable_sum
  intro x hx
  simp only [boxExtend, dite_eq_left hx]
  exact (PiLp.continuous_apply 2 (fun _ : box ρ => ℝ) ⟨x, hx⟩).measurable.comp hm

private theorem continuous_boxWalkMass_time (a : BoxE (box ρ)) (w : BoxDriver ρ) :
    Continuous (boxWalkMass ρ m g hg a w) := by
  have hj : Continuous (boxJac ρ m g hg a w) :=
    ((semigroupFDeriv_flow_continuous_time (boxPotential m g) (contDiff_boxPotential m g)
      (-m) (boxPotential_hess m g hg) w a).clm_apply continuous_const).comp continuous_real_toNNReal
  apply continuous_finsetSum
  intro x hx
  simp only [boxVariation, boxExtend, dite_eq_left hx]
  exact (PiLp.continuous_apply 2 (fun _ : box ρ => ℝ) ⟨x, hx⟩).comp hj

private theorem continuous_boxWalkMass_initial (w : BoxDriver ρ) (t : ℝ) :
    Continuous (fun a => boxWalkMass ρ m g hg a w t) := by
  have hj : Continuous (fun a => boxJac ρ m g hg a w t) :=
    (semigroupFDeriv_flow_continuous_space (boxPotential m g) (contDiff_boxPotential m g)
      (-m) (boxPotential_hess m g hg) w t.toNNReal).clm_apply continuous_const
  apply continuous_finsetSum
  intro x hx
  simp only [boxVariation, boxExtend, dite_eq_left hx]
  exact (PiLp.continuous_apply 2 (fun _ : box ρ => ℝ) ⟨x, hx⟩).comp hj

/-- The initial-spin function obtained by averaging the box walk mass over the noise. -/
@[expose] def boxWalkAverage (ν : Measure (BoxDriver ρ)) (a : BoxE (box ρ)) (t : ℝ) : ℝ :=
  ∫ w, boxWalkMass ρ m g hg a w t ∂ν

variable {ρ m g hg}

theorem integrable_boxWalkMass (hwalk : WalkBounds.Stmt) (ν : Measure (BoxDriver ρ))
    [IsFiniteMeasure ν] (a : BoxE (box ρ)) (t : ℝ) :
    Integrable (fun w => boxWalkMass ρ m g hg a w t) ν :=
  (integrable_const (Real.exp (|m| * (t.toNNReal : ℝ)))).mono'
    (measurable_boxWalkMass ρ m g hg a t).aestronglyMeasurable
    (ae_of_all _ fun w => boxWalkMass_bound ρ m g hg hwalk a w t)

theorem norm_boxWalkAverage_le (hwalk : WalkBounds.Stmt) (ν : Measure (BoxDriver ρ))
    [IsProbabilityMeasure ν] (a : BoxE (box ρ)) (t : ℝ) :
    ‖boxWalkAverage ρ m g hg ν a t‖ ≤ Real.exp (|m| * (t.toNNReal : ℝ)) := by
  unfold boxWalkAverage
  simpa only [probReal_univ, mul_one] using
    (norm_integral_le_of_norm_le_const (μ := ν) (ae_of_all _
      fun w => boxWalkMass_bound ρ m g hg hwalk a w t))

theorem continuous_boxWalkAverage_initial (hwalk : WalkBounds.Stmt) (ν : Measure (BoxDriver ρ))
    [IsFiniteMeasure ν] (t : ℝ) : Continuous (fun a => boxWalkAverage ρ m g hg ν a t) := by
  refine continuous_iff_continuousAt.2 fun a => ?_
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => Real.exp (|m| * (t.toNNReal : ℝ)))
    (Eventually.of_forall fun b => (measurable_boxWalkMass ρ m g hg b t).aestronglyMeasurable)
    (Eventually.of_forall fun b => ae_of_all _ fun w => boxWalkMass_bound ρ m g hg hwalk b w t)
    (integrable_const _) (ae_of_all _ fun w => ?_)
  exact (continuous_boxWalkMass_initial ρ m g hg w t).tendsto a

theorem continuous_boxWalkAverage_time (hwalk : WalkBounds.Stmt) (ν : Measure (BoxDriver ρ))
    [IsFiniteMeasure ν] (a : BoxE (box ρ)) : Continuous (boxWalkAverage ρ m g hg ν a) := by
  refine continuous_iff_continuousAt.2 fun t => ?_
  let T : ℝ := (t.toNNReal : ℝ) + 1
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => Real.exp (|m| * T))
    (Eventually.of_forall fun s => (measurable_boxWalkMass ρ m g hg a s).aestronglyMeasurable)
    ?_ (integrable_const _) (ae_of_all _ fun w => (continuous_boxWalkMass_time ρ m g hg a w).tendsto t)
  have he : ∀ᶠ s in 𝓝 t, (s.toNNReal : ℝ) < T :=
    (NNReal.continuous_coe.comp continuous_real_toNNReal).continuousAt
      (Iio_mem_nhds (lt_add_one _))
  exact he.mono fun s hs => ae_of_all _ fun w =>
    (boxWalkMass_bound ρ m g hg hwalk a w s).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.le (abs_nonneg _)))

/-- The box approximation from line 4985, with screen parameter `s = r⁻²`. -/
@[expose] def boxApproximation (ν : Measure (BoxDriver ρ)) (s T : ℝ) (u : box ρ → ℝ) : ℝ :=
  s * ∫ t in (0 : ℝ)..T, Real.exp (-s * t) * boxWalkAverage ρ m g hg ν (WithLp.toLp 2 u) t

private theorem boxApproximation_integrand_bound (hwalk : WalkBounds.Stmt)
    (ν : Measure (BoxDriver ρ)) [IsProbabilityMeasure ν] {s T : ℝ} (hs : 0 ≤ s)
    (u : box ρ → ℝ) {t : ℝ} (ht : t ∈ Ioc 0 T) :
    ‖Real.exp (-s * t) * boxWalkAverage ρ m g hg ν (WithLp.toLp 2 u) t‖ ≤ Real.exp (|m| * T) := by
  rw [norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _)]
  refine (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (by nlinarith [ht.1]))).trans ?_
  exact (norm_boxWalkAverage_le hwalk ν _ t).trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (by rw [Real.coe_toNNReal _ ht.1.le]; exact ht.2) (abs_nonneg _)))

theorem continuous_boxApproximation (hwalk : WalkBounds.Stmt)
    (ν : Measure (BoxDriver ρ)) [IsProbabilityMeasure ν] {s T : ℝ} (hs : 0 ≤ s) (hT : 0 ≤ T) :
    Continuous (boxApproximation (ρ := ρ) (m := m) (g := g) (hg := hg) ν s T) := by
  unfold boxApproximation
  simp_rw [intervalIntegral.integral_of_le hT]
  apply Continuous.const_mul
  refine continuous_iff_continuousAt.2 fun u => ?_
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => Real.exp (|m| * T))
    (Eventually.of_forall fun v => ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (continuous_boxWalkAverage_time hwalk ν (WithLp.toLp 2 v))).aestronglyMeasurable) ?_
    (integrable_const _) (ae_of_all _ fun t => ?_)
  · exact Eventually.of_forall fun v => (ae_restrict_iff' measurableSet_Ioc).2
      (ae_of_all _ fun t ht => boxApproximation_integrand_bound hwalk ν hs v ht)
  · exact (((continuous_boxWalkAverage_initial hwalk ν t).comp
      (PiLp.continuous_toLp 2 _)).const_mul _).tendsto u

theorem norm_boxApproximation_le (hwalk : WalkBounds.Stmt)
    (ν : Measure (BoxDriver ρ)) [IsProbabilityMeasure ν] {s T : ℝ} (hs : 0 ≤ s) (hT : 0 ≤ T)
    (u : box ρ → ℝ) :
    |boxApproximation (m := m) (g := g) (hg := hg) ν s T u| ≤ s * (Real.exp (|m| * T) * T) := by
  rw [boxApproximation, abs_mul, abs_of_nonneg hs, intervalIntegral.integral_of_le hT]
  apply mul_le_mul_of_nonneg_left _ hs
  rw [← Real.norm_eq_abs]
  have h := norm_integral_le_of_norm_le_const
    (μ := volume.restrict (Ioc 0 T))
    (C := Real.exp (|m| * T))
    (f := fun t => Real.exp (-s * t) * boxWalkAverage ρ m g hg ν (WithLp.toLp 2 u) t)
    ((ae_restrict_iff' measurableSet_Ioc).2
      (ae_of_all _ fun t ht => boxApproximation_integrand_bound hwalk ν hs u ht))
  simpa only [measureReal_def, Measure.restrict_apply MeasurableSet.univ, univ_inter,
    Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hT] using h

end Phi44.Proofs.LocalApprox
