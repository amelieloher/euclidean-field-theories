module

public import Phi44.Statements.S1314.Generator
public import Phi44.Statements.Foundations.P1b.Dynamics
public import Phi44.Statements.Foundations.P1b.Walk
import Phi44.Proofs.S1314.Generator.CylinderCoordinates
import Phi44.Proofs.S1314.Generator.ItoMean
import Phi44.Proofs.S1314.Generator.Pairing
import Phi44.Proofs.S1314.Generator.Cylinder
import Phi44.Proofs.S1314.DynSup.Grid
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Prod

/-! The tested Itô identity in terms of the critical cylinder generator. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology ContDiff

namespace Phi44.Proofs.Generator

open DynSup (gridTime gridIndex grid_approaches)

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {φ : ℝ → Ω → Field}

private theorem joint_aemeasurable {u : ℝ → Ω → ℝ} {T : ℝ} (hT : 0 < T)
    (hc : ∀ᵐ w ∂P, ContinuousOn (fun s => u s w) (Set.Ici 0))
    (hm : ∀ s, 0 ≤ s → AEMeasurable (u s) P) :
    AEMeasurable (fun z : Ω × ℝ => u z.2 z.1) (P.prod (volume.restrict (Set.Icc 0 T))) := by
  let ν := (volume : Measure ℝ).restrict (Set.Icc 0 T)
  have hnon (n k : ℕ) : 0 ≤ gridTime T n k := by unfold gridTime; positivity
  let v (n k : ℕ) := u (gridTime T n k)
  have hv (n k : ℕ) : AEMeasurable (v n k) P := hm _ (hnon n k)
  let v' (n : ℕ) (z : Ω × ℕ) := (hv n z.2).mk (v n z.2) z.1
  let index (n : ℕ) (z : Ω × ℝ) : Ω × ℕ := (z.1, gridIndex T z.2 n)
  let U (n : ℕ) := v' n ∘ index n
  have hU (n : ℕ) : Measurable (U n) := by
    have hix : Measurable (fun s => gridIndex T s n) := by
      unfold gridIndex
      exact Nat.measurable_floor.comp (by fun_prop)
    have hmv : Measurable (v' n) :=
      measurable_from_prod_countable_left fun k => (hv n k).measurable_mk
    have hindex : Measurable (index n) := measurable_fst.prodMk (hix.comp measurable_snd)
    exact hmv.comp hindex
  apply aemeasurable_of_tendsto_metrizable_ae atTop (fun n => (hU n).aemeasurable)
  have ha : ∀ᵐ w ∂P, ∀ n k, v n k w = v' n (w, k) :=
    ae_all_iff.2 (fun n => ae_all_iff.2 (fun k => (hv n k).ae_eq_mk))
  have hfst := (Measure.quasiMeasurePreserving_fst (μ := P) (ν := ν)).tendsto_ae
  have hsnd := (Measure.quasiMeasurePreserving_snd (μ := P) (ν := ν)).tendsto_ae
  filter_upwards [hfst.eventually hc, hfst.eventually ha,
    hsnd.eventually (ae_restrict_mem (μ := volume) (measurableSet_Icc (a := 0) (b := T)))]
    with z hcz haz hsz
  have htend := (hcz z.2 hsz.1).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (grid_approaches hT hsz)
      (Eventually.of_forall fun n => hnon n (gridIndex T z.2 n)))
  have heq : (fun n => U n z) = fun n => u (gridTime T n (gridIndex T z.2 n)) z.1 :=
    funext fun n => (haz n (gridIndex T z.2 n)).symm
  rw [heq]
  exact htend

private theorem continuous_cylinderGenerator {g : ℝ} {S : Finset Site} {F : Field → ℝ}
    (hF : IsBoundedSmoothCylinder F S) : Continuous (cylinderGenerator g S F) := by
  unfold cylinderGenerator latticeLaplacian
  apply continuous_finsetSum
  intro x _
  obtain ⟨h₁, h₂, _, _⟩ := derivative_bounds hF x
  fun_prop

/-- Testing the cylinder increment against a bounded observable of the initial field
gives the time integral of the tested generator, as used in line 4491. -/
public theorem critical_cylinder_dynkin [IsProbabilityMeasure P] {g : ℝ}
    (hwalk : WalkBounds.Stmt) (hg : 0 ≤ g) (hμ : CriticalLawWellDefined g)
    {η : (ℝ × Site → ℝ) → Ω → ℝ} (hφ : IsCriticalLangevin g η φ P)
    (hstat : IsStationaryProcess φ P) {S : Finset Site} {F : Field → ℝ}
    (hF : IsBoundedSmoothCylinder F S) (G : Field → ℝ) (hG : Measurable G)
    {K : ℝ} (hK : ∀ u, ‖G u‖ ≤ K) {t : ℝ} (ht : 0 ≤ t) :
    timePairing φ P G F t - timePairing φ P G F 0 =
      ∫ s in (0 : ℝ)..t, timePairing φ P G (cylinderGenerator g S F) s := by
  rcases ht.eq_or_lt with rfl | ht'
  · simp only [sub_self, intervalIntegral.integral_same]
  let μ := criticalLaw g
  let : IsProbabilityMeasure μ := hμ.isProbabilityMeasure_criticalLaw
  let L := cylinderGenerator g S F
  have hLaw (s : ℝ) (hs : 0 ≤ s) : HasLaw (φ s) μ P := stationary_marginal hstat hφ.initial_law hs
  have hF₂ := cylinder_memLp (hμ.isFreeState (criticalMass g)) hF
  have hL₂ := cylinder_generator_memLp hμ hF
  have hG₂ : MemLp G 2 μ := MemLp.of_bound hG.aestronglyMeasurable K (ae_of_all _ hK)
  have hGi : MemLp (fun w => G (φ 0 w)) 2 P := (hLaw 0 le_rfl).memLp_fun_comp hG₂
  have hFi (s : ℝ) (hs : 0 ≤ s) : Integrable (fun w => G (φ 0 w) * F (φ s w)) P :=
    hGi.integrable_mul ((hLaw s hs).memLp_fun_comp hF₂)
  let ν := (volume : Measure ℝ).restrict (Icc 0 t)
  let A (w : Ω) (s : ℝ) := G (φ 0 w) * L (φ s w)
  have hC : ∀ᵐ w ∂P, ∀ x, ContinuousOn (fun s => φ s w x) (Ici 0) := hφ.continuous
  have hC' : ∀ᵐ w ∂P, ContinuousOn (fun s => L (φ s w)) (Ici 0) :=
    hC.mono fun w h => (continuous_cylinderGenerator hF).comp_continuousOn (continuousOn_pi.2 h)
  have hM : AEMeasurable (fun z : Ω × ℝ => A z.1 z.2) (P.prod ν) :=
    (hGi.aemeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
      (joint_aemeasurable ht' hC' fun s hs =>
        (continuous_cylinderGenerator hF).measurable.comp_aemeasurable (hLaw s hs).aemeasurable)
  have hAi : Integrable (Function.uncurry A) (P.prod ν) := by
    refine (integrable_prod_iff' (f := Function.uncurry A) hM.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := 0) (b := t))] with s hs
      exact hGi.integrable_mul ((hLaw s hs.1).memLp_fun_comp hL₂)
    · let B := K * ∫ z, ‖L z‖ ∂μ
      refine (integrable_const B).mono' hM.aestronglyMeasurable.norm.prod_swap.integral_prod_right' ?_
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := 0) (b := t))] with s hs
      have hLi := ((hLaw s hs.1).memLp_fun_comp hL₂).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      have hB : 0 ≤ B := mul_nonneg ((norm_nonneg _).trans (hK 0)) (integral_nonneg fun _ => norm_nonneg _)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      refine (integral_mono (hGi.integrable_mul ((hLaw s hs.1).memLp_fun_comp hL₂)).norm
        (hLi.norm.const_mul K) fun w => ?_).trans_eq ?_
      · exact (norm_mul _ _).trans_le (mul_le_mul_of_nonneg_right (hK _) (norm_nonneg _))
      · rw [integral_const_mul]
        change K * (∫ w, (fun z => ‖L z‖) (φ s w) ∂P) = B
        exact congrArg (K * ·) ((hLaw s hs.1).integral_comp
          (f := fun z => ‖L z‖) ((continuous_cylinderGenerator hF).norm.measurable.aestronglyMeasurable))
  have hswap : (∫ w, (∫ s in (0 : ℝ)..t, A w s) ∂P) =
      ∫ s in (0 : ℝ)..t, ∫ w, A w s ∂P := by
    simp_rw [intervalIntegral.integral_of_le ht'.le, ← integral_Icc_eq_integral_Ioc]
    exact integral_integral_swap hAi
  have htime : Integrable (fun w => ∫ s in (0 : ℝ)..t, A w s) P := by
    simp_rw [intervalIntegral.integral_of_le ht'.le, ← integral_Icc_eq_integral_Ioc]
    exact hAi.integral_prod_left
  obtain ⟨f, hf, ⟨D, hD⟩, hF'⟩ := cylinder_euclidean hF
  have hY := (cylinder_ito_tested hwalk hg hφ S ht'.le f (hf.of_le (by simp)) hD G hG hK).2
  change (∫ w, G (φ 0 w) * ((f ∘ spinVec S) (φ t w) - (f ∘ spinVec S) (φ 0 w) -
    ∫ s in (0 : ℝ)..t, itoCylinderDrift S (criticalMass g) g f (φ s w)) ∂P) = 0 at hY
  simp_rw [ito_drift_eq_cylinderGenerator S g f (hf.of_le (by simp)), ← hF'] at hY
  have he (w : Ω) : G (φ 0 w) * (F (φ t w) - F (φ 0 w) - ∫ s in (0 : ℝ)..t, L (φ s w)) =
      (G (φ 0 w) * F (φ t w) - G (φ 0 w) * F (φ 0 w)) - ∫ s in (0 : ℝ)..t, A w s := by
    unfold A
    rw [intervalIntegral.integral_const_mul]
    ring
  have hh : (∫ w, (G (φ 0 w) * F (φ t w) - G (φ 0 w) * F (φ 0 w)) -
      (∫ s in (0 : ℝ)..t, A w s) ∂P) = 0 := by
    exact (integral_congr_ae (ae_of_all _ he)).symm.trans hY
  rw [integral_sub (f := fun w => G (φ 0 w) * F (φ t w) - G (φ 0 w) * F (φ 0 w))
    ((hFi t ht'.le).sub (hFi 0 le_rfl)) htime,
    integral_sub (hFi t ht'.le) (hFi 0 le_rfl), hswap] at hh
  exact sub_eq_zero.mp hh

end Phi44.Proofs.Generator
