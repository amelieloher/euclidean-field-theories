module

public import KPZ.Statements.Foundations.Regional
public import KPZ.Proofs.Foundations.Locality.Series
import KPZ.Proofs.Foundations.Measurability.Bridge
import KPZ.Proofs.Foundations.Measurability.Weight
import KPZ.Proofs.Foundations.Profile.PathProfile
import KPZ.Proofs.Foundations.Profile.Periodization
import KPZ.Proofs.Sanity
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import KPZ.Proofs.Foundations.Weight.Lattice

/-!
# Locality of bridge weights

The profile vanishes outside the region (Section 8.2) for paths
inside the tube. For a fixed centred bridge, the two continuous evaluations agree on
a countable dense subset of the endpoint pairs whose paths stay in the tube. They
therefore agree on that entire subset of endpoint pairs, almost surely.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal unitInterval

namespace KPZ.Foundations

private theorem periodized_rescale_eq_zero {η : Mollifier} {d : ℝ} (hd : 0 < d)
    {l : ℝ≥0∞} {x : Plane} (hx : d / 8 < torusNorm l (-x)) :
    periodize l (rescale d η) x = 0 := by
  unfold periodize
  calc
    _ = ∑' _ : lattice l, (0 : ℝ) := by
      refine tsum_congr fun β => Profile.rescale_vanishes η hd (hx.trans_le ?_)
      calc
        torusNorm l (-x) ≤ dist (-x) (-β.1) :=
          Metric.infDist_le_dist_of_mem (WeightAux.neg_mem_lattice β.2)
        _ = ‖x - β.1‖ := by rw [dist_neg_neg, dist_eq_norm]
    _ = 0 := tsum_zero

private theorem profile_vanishes_off_tube {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
    {J : Set ℝ} {B : ℝ → Set Plane} {X : Path} (hd : 0 < d)
    (hLp : MemLp (pathProfileFun η d v l J X) 2 (spaceTimeMeasure l))
    (hX : ∀ r ∈ J, X r ∈ B r) :
    ∀ᵐ p ∂spaceTimeMeasure l,
      p ∉ {p : ℝ × Plane | p.1 ∈ J ∧ ∃ b ∈ B p.1, torusNorm l (p.2 - b) ≤ d / 8} →
        KPZ.pathProfile η d v l J X p = 0 := by
  rw [KPZ.pathProfile, dite_eq_left hLp]
  filter_upwards [hLp.coeFn_toLp] with p hp hR
  change hLp.toLp _ p = 0
  rw [hp, pathProfileFun]
  by_cases hr : p.1 ∈ J
  · have hdist : d / 8 < torusNorm l (p.2 - X p.1) :=
      lt_of_not_ge fun h => hR ⟨hr, X p.1, hX p.1 hr, h⟩
    rw [periodized_rescale_eq_zero hd (by rwa [neg_sub]), mul_zero]
  · simp only [indicator_of_notMem hr, mul_zero, zero_mul]

/-- Along a smooth family the two evaluations agree simultaneously at every supported test. -/
theorem Regional.Basis.ae_series_eq_of_smooth {l : ℝ≥0∞} {R : Set (ℝ × Plane)}
    (E : Regional.Basis l R) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ} (hξ : IsRegularWhiteNoise l ξ P)
    {g : Plane × Plane → NoiseSpace l} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    {A : Set (Plane × Plane)}
    (hA : ∀ z ∈ A, ∀ᵐ p ∂spaceTimeMeasure l, p ∉ R → g z p = 0) :
    ∀ᵐ ω ∂P, ∀ z ∈ A, E.series ξ (g z) ω = ξ (g z) ω := by
  let e : (Fin 4 → ℝ) ≃L[ℝ] Plane × Plane :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [Plane, Module.finrank_prod])
  have hg' : ContDiff ℝ (⊤ : ℕ∞) (g ∘ e) := hg.comp e.contDiff
  have hc := E.ae_continuous_series hξ.toIsWhiteNoise hg'
  have hc' := hξ.continuous_smooth 4 (g ∘ e) hg'
  obtain ⟨D, hDcount, hDA, hAD⟩ := exists_countable_dense_subset A
  let : Countable D := hDcount.to_subtype
  have heq : ∀ᵐ ω ∂P, ∀ z : D, E.series ξ (g z) ω = ξ (g z) ω :=
    ae_all_iff.2 fun z => E.series_ae_eq hξ.toIsWhiteNoise (hA z (hDA z.2))
  filter_upwards [hc, hc', heq] with ω hcont hcont' hω z hz
  have hleft : Continuous fun z => E.series ξ (g z) ω :=
    (hcont.comp e.symm.continuous).congr fun z =>
      congrArg (fun y => E.series ξ (g y) ω) (e.apply_symm_apply z)
  have hright : Continuous fun z => ξ (g z) ω :=
    (hcont'.comp e.symm.continuous).congr fun z =>
      congrArg (fun y => ξ (g y) ω) (e.apply_symm_apply z)
  exact closure_minimal (fun y hy => hω ⟨y, hy⟩) (isClosed_eq hleft hright) (hAD hz)

private theorem ae_bridge_of_ae_standard {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (ν : Kernel Ω (Plane × Plane)) [IsMarkovKernel ν]
    {s t : ℝ} {Q : Path × Ω → Prop} (hQ : MeasurableSet {q | Q q})
    (h : ∀ b : C(unitInterval, Plane), ∀ᵐ ω ∂P, ∀ z : Plane × Plane,
      Q (bridgePath s t z.1 z.2 b, ω)) :
    ∀ᵐ ω ∂P, ∀ᵐ z ∂ν ω, ∀ᵐ X ∂bridge s t z.1 z.2, Q (X, ω) := by
  let F (q : (Ω × (Plane × Plane)) × C(unitInterval, Plane)) : Path × Ω :=
    (bridgePath s t q.1.2.1 q.1.2.2 q.2, q.1.1)
  have hF : Measurable F :=
    ((Measurability.measurable_bridgePath s t).comp
      (measurable_fst.snd.prodMk measurable_snd)).prodMk measurable_fst.fst
  have hb (b : C(unitInterval, Plane)) :
      ∀ᵐ q ∂(P ⊗ₘ ν), Q (F (q, b)) := by
    apply Measure.ae_compProd_of_ae_ae (hF.comp measurable_prodMk_right hQ)
    filter_upwards [h b] with ω hω
    exact Eventually.of_forall hω
  have hq : ∀ᵐ q ∂(P ⊗ₘ ν), ∀ᵐ b ∂stdBridge, Q (F (q, b)) :=
    (Measure.ae_ae_comm (p := fun q b => Q (F (q, b))) (hF hQ)).2 (Eventually.of_forall hb)
  filter_upwards [Measure.ae_ae_of_ae_compProd hq] with ω hω
  filter_upwards [hω] with z hz
  have hm := (Measurability.measurable_bridgePath s t).comp
    (measurable_prodMk_left (x := z))
  rw [bridge]
  exact (ae_map_iff hm.aemeasurable (measurable_prodMk_right (y := ω) hQ)).2 hz

/-- The tube weight has a regional version valid at fixed paths and along random endpoint laws. -/
theorem bridgeWeightLocality : BridgeWeightLocality.Stmt := by
  classical
  intro η d v l hd hv hdl Ω mΩ P _ ξ hξ I hI s t _ B hB J T R W
  have hl : 0 < l := (ENNReal.ofReal_pos.2 hd).trans_le hdl
  have hJ : MeasurableSet J := hI.inter measurableSet_Icc
  have hJb : Bornology.IsBounded J := (Metric.isBounded_Icc s t).subset inter_subset_right
  obtain ⟨hLp, _, _, _, hSmooth⟩ := pathProfile η d v l hd hv hl J hJ hJb.measure_lt_top
  have hT : MeasurableSet T := (isClosed_setOf_mem_tube J B hB).measurableSet
  obtain ⟨E⟩ := Regional.basis_nonempty (l := l) R
  let G (q : Path × Ω) := T.indicator
    (fun X => ENNReal.ofReal (weight η d v (E.series ξ) J X q.2)) q.1
  have hmeas : Measurable[(inferInstance : MeasurableSpace Path).prod (noiseSigma ξ R)] G := by
    let : MeasurableSpace Ω := noiseSigma ξ R
    have hm := Measurability.measurable_weight η hd hv hl (E.measurable_series (ξ := ξ)) hJ hJb
    exact (ENNReal.measurable_ofReal.comp hm).indicator (measurable_fst hT)
  have hW : Measurable fun q : Path × Ω => W q.1 q.2 := by
    have hm := Measurability.measurable_weight η hd hv hl hξ.measurable_uncurry hJ hJb
    exact (ENNReal.measurable_ofReal.comp hm).indicator (measurable_fst hT)
  have hG : Measurable G :=
    hmeas.mono (sup_le_sup le_rfl (MeasurableSpace.comap_mono (Regional.noiseSigma_le hξ.toIsWhiteNoise))) le_rfl
  have hsupport (X : Path) (hX : X ∈ T) := profile_vanishes_off_tube hd (hLp X) hX
  have hEq (X : Path) (ω : Ω)
      (h : X ∈ T → E.series ξ (KPZ.pathProfile η d v l J X) ω =
        ξ (KPZ.pathProfile η d v l J X) ω) : G (X, ω) = W X ω := by
    by_cases hX : X ∈ T
    · simp only [G, W, indicator_of_mem hX, weight, h hX]
    · simp only [G, W, indicator_of_notMem hX]
  refine ⟨G, hmeas, fun X => ?_, fun ν hν => ?_⟩
  · by_cases hX : X ∈ T
    · exact (E.series_ae_eq hξ.toIsWhiteNoise (hsupport X hX)).mono fun ω h =>
        hEq X ω (fun _ => h)
    · exact Eventually.of_forall fun ω => hEq X ω (fun h => (hX h).elim)
  · apply ae_bridge_of_ae_standard ν (measurableSet_eq_fun hG hW)
    intro b
    have h := E.ae_series_eq_of_smooth hξ (hSmooth s t b)
      (A := {z | bridgePath s t z.1 z.2 b ∈ T}) (fun z hz => hsupport _ hz)
    exact h.mono fun ω hω z => hEq _ ω (hω z)

end KPZ.Foundations
