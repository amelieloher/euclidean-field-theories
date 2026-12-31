module

public import KPZ.Statements.Foundations.StationaryRemoval
import KPZ.Proofs.Closed.FoundationsFlowMass
import KPZ.Proofs.Closed.FoundationsFlowBasic
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Normalization
import KPZ.Proofs.Foundations.Measurability.Bridge
import KPZ.Proofs.Foundations.Additivity
import KPZ.Proofs.Foundations.Additivity.Weight
import KPZ.Proofs.Foundations.Measurability.Weight
import KPZ.Proofs.Foundations.Split
import KPZ.Proofs.Foundations.Split.Gluing
import Mathlib.MeasureTheory.Integral.Prod
import KPZ.Proofs.Common.Bridge
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean

/-!
# Restriction at the stationary cut

Split the earlier bridge at time zero and use the weighted law of the
joining point from Section 8.2. This yields the common
normalising factor in Step 5 of the proof of Lemma 8.5.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal unitInterval

namespace KPZ.Foundations

private theorem bridge_join_test {u : ℝ} (z y : Plane)
    (f : Plane → ℝ≥0∞) :
    ∫⁻ X, f (X 0) ∂bridge 0 u z y = f z := by
  have hm : Measurable (bridgePath 0 u z y) :=
    (Measurability.measurable_bridgePath 0 u).comp (measurable_prodMk_left (x := (z, y)))
  have hstart : ∀ᵐ X ∂bridge 0 u z y, X 0 = z := by
    rw [bridge, ae_map_iff hm.aemeasurable
      (measurableSet_eq_fun (ContinuousMap.measurable_eval 0) measurable_const)]
    filter_upwards [split_bridge_endpoints] with b hb
    simp [bridgePath, hb.1]
  let := Measurability.isProbabilityMeasure_bridge 0 u z y
  rw [lintegral_congr_ae (hstart.mono fun X hX => congrArg f hX), lintegral_const]
  simp

private theorem bridge_split_test {s u : ℝ} (hs : s < 0) (hu : 0 < u) (x y : Plane)
    {L R : Path → ℝ≥0∞} (hL : Measurable L) (hR : Measurable R)
    (hLc : ∀ X, L (Path.clamp s 0 X) = L X) :
    let f := fun z => ∫⁻ X, R X ∂bridge 0 u z y
    (∫⁻ X, L X * R (Path.clamp 0 u X) ∂bridge s u x y) =
      ∫⁻ X, f (X 0) * L X ∂bridge s u x y := by
  intro f
  have hf : Measurable f := (KPZ.measurable_bridge_integral 0 u hR).comp
    (measurable_id.prodMk measurable_const)
  rw [lintegral_congr (fun X => (mul_comm (f (X 0)) (L X)))]
  have he (X : Path) : Path.clamp 0 u X 0 = X 0 := by
    change X (max 0 (min u 0)) = X 0
    rw [min_eq_right hu.le, max_self]
  have hsplit := bridgeSplit s 0 u hs hu x y L (fun X => f (X 0)) hL
    (hf.comp (ContinuousMap.measurable_eval 0))
  simp_rw [hLc, he, bridge_join_test _ y f] at hsplit
  simpa only [hLc] using (bridgeSplit s 0 u hs hu x y L R hL hR).trans hsplit.symm

private theorem mass_prod_dirac (μ : Measure Plane) [SFinite μ] (y : Plane)
    {F : Plane × Plane → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ z, F z ∂μ.prod (Measure.dirac y) = ∫⁻ x, F (x, y) ∂μ := by
  rw [lintegral_prod _ hF.aemeasurable]
  exact lintegral_congr fun x => lintegral_dirac' _ (hF.comp measurable_prodMk_left)

public theorem stationaryRemoval : StationaryRemoval.Stmt := by
  classical
  intro η d v l hd hv hdl hlt Ω _ P _ ξ hξ a u ha hu y H' _ hper
  dsimp only
  intro ν₀ ν _ hν hν₀eq hνeq J hJ hJ0
  let A := Ico (-a) 0
  let B := J ∩ Icc 0 u
  have hA : MeasurableSet A := measurableSet_Ico
  have hB : MeasurableSet B := hJ.inter measurableSet_Icc
  have hAb : A ⊆ Icc (-a) 0 := Ico_subset_Icc_self
  have hBb : B ⊆ Icc 0 u := inter_subset_right
  have hAf := (Metric.isBounded_Icc (-a) 0).subset hAb
  have hBf := (Metric.isBounded_Icc 0 u).subset hBb
  have hl := (ENNReal.ofReal_pos.2 hd).trans_le hdl
  have hAB : Disjoint A B := disjoint_left.2 fun r hr hbr => hr.2.not_ge (hBb hbr).1
  have hfull : ((Icc (-a) 0 ∪ J) ∩ Icc (-a) u) =ᵐ[volume] A ∪ B := by
    filter_upwards [(volume : Measure ℝ).ae_ne 0] with r hr
    apply propext
    simp only [mem_inter_iff, mem_union, mem_Icc, mem_Ico, A, B]
    have hn : -a ≤ 0 := by linarith
    have hj : r ∈ J → 0 ≤ r := fun h => hJ0 h
    constructor
    · rintro ⟨hl | hjr, _, hru⟩
      · exact Or.inl ⟨hl.1, lt_of_le_of_ne hl.2 hr⟩
      · exact Or.inr ⟨hjr, hj hjr, hru⟩
    · rintro (⟨hlo, hhi⟩ | ⟨hjr, hz, hru⟩)
      · exact ⟨Or.inl ⟨hlo, hhi.le⟩, hlo, hhi.le.trans hu.le⟩
      · exact ⟨Or.inr hjr, hn.trans hz, hru⟩
  have hleft : A =ᵐ[volume] Icc (-a) 0 := by
    filter_upwards [(volume : Measure ℝ).ae_ne 0] with r hr
    exact propext ⟨fun h => hAb h, fun h => ⟨h.1, lt_of_le_of_ne h.2 hr⟩⟩
  have hsum := additivityAlongBridges η d v l hd hv hl Ω P ξ hξ A B hA hB
    hAf.measure_lt_top hBf.measure_lt_top hAB (-a) u (by linarith) ν hν
  have hflow := flowMass η d v l hd hv hdl hlt Ω P ξ hξ (-a) 0 u (by linarith) hu y
  have hper₀ := (flowBasic η d v l hd hv hdl hlt Ω P ξ hξ (-a) 0 (by linarith)).2.2.1
  filter_upwards [hper, hν₀eq, hνeq, hsum, hflow, hper₀] with ω hp he₀ he hω hF hp₀
  intro G hG
  let L : Path → ℝ≥0∞ := fun X => ENNReal.ofReal (weight η d v ξ (Icc (-a) 0) X ω)
  let R : Path → ℝ≥0∞ := fun X => G X * ENNReal.ofReal (weight η d v ξ B X ω)
  let f := fun z => ∫⁻ X, R X ∂bridge 0 u z y
  have hL : Measurable L := (Measurability.measurable_weight_path η hd hv hl
    hξ.measurable_uncurry measurableSet_Icc (Metric.isBounded_Icc _ _) ω).ennreal_ofReal
  have hR : Measurable R := hG.mul (Measurability.measurable_weight_path η hd hv hl
    hξ.measurable_uncurry hB hBf ω).ennreal_ofReal
  have hf : Measurable f := (KPZ.measurable_bridge_integral 0 u hR).comp
    (measurable_id.prodMk measurable_const)
  have hLc X : L (Path.clamp (-a) 0 X) = L X :=
    congrArg ENNReal.ofReal (Additivity.weight_clamp η Subset.rfl X ω)
  have hext :
      pathMass η d v ξ (Icc (-a) 0 ∪ J) (-a) u ν (fun X => G (Path.clamp 0 u X)) ω =
        ∫⁻ z, ∫⁻ X, L X * R (Path.clamp 0 u X) ∂bridge (-a) u z.1 z.2 ∂ν ω := by
    unfold pathMass
    apply lintegral_congr_ae
    filter_upwards [hω] with z hz
    apply lintegral_congr_ae
    filter_upwards [hz] with X hX
    have hw := Additivity.weight_eq_of_ae η (ξ := ξ) hd hv hl
      ((measurableSet_Icc.union hJ).inter measurableSet_Icc) (hA.union hB)
      ((Metric.isBounded_Icc (-a) u).subset inter_subset_right).measure_lt_top
      (hAf.union hBf).measure_lt_top hfull X ω
    have hwa := Additivity.weight_eq_of_ae η (ξ := ξ) hd hv hl hA measurableSet_Icc hAf.measure_lt_top
      (Metric.isBounded_Icc (-a) 0).measure_lt_top hleft X ω
    have hmul : weight η d v ξ (A ∪ B) X ω =
        weight η d v ξ A X ω * weight η d v ξ B X ω := by
      unfold weight
      rw [hX, measure_union hAB hB, ENNReal.toReal_add hAf.measure_lt_top.ne
        hBf.measure_lt_top.ne, ← Real.exp_add]
      congr 1
      ring
    dsimp only [L, R]
    rw [hw, hmul, hwa, ENNReal.ofReal_mul (show 0 ≤ weight η d v ξ (Icc (-a) 0) X ω from (Real.exp_pos _).le),
      Additivity.weight_clamp η hBb X ω]
    ac_rfl
  have htime : 0 - -a + u = u + a := by ring
  obtain ⟨C, hC⟩ := KPZ.Foundations.Tools.bounded_of_periodic hl hlt (h := H' ω) hp
  obtain ⟨D, hD⟩ := KPZ.Foundations.Tools.bounded_of_periodic hl hlt (h := _) (hp₀ _ hp).1
  let := HeightHeat.maximiser_probability (show 0 < u + a by linarith)
    (H' ω).continuous.measurable (fun x => (le_abs_self _).trans (hC x)) y
  let := HeightHeat.maximiser_probability hu
    (flow η d v ξ (-a) 0 (H' ω) ω).continuous.measurable
    (fun x => (le_abs_self _).trans (hD x)) y
  have hshort : pathMass η d v ξ J 0 u ν₀ G ω =
      ∫⁻ z, f z ∂maximiser u (flow η d v ξ (-a) 0 (H' ω) ω) y := by
    unfold pathMass
    rw [he₀]
    exact mass_prod_dirac _ _ (KPZ.measurable_bridge_integral 0 u hR)
  have hlong : pathMass η d v ξ (Icc (-a) 0 ∪ J) (-a) u ν
      (fun X => G (Path.clamp 0 u X)) ω =
        ∫⁻ x, ∫⁻ X, f (X 0) * L X ∂bridge (-a) u x y ∂maximiser (u + a) (H' ω) y := by
    rw [hext, he]
    have hm : Measurable (fun X => L X * R (Path.clamp 0 u X)) :=
      hL.mul (hR.comp (KPZ.measurable_clamp 0 u))
    rw [mass_prod_dirac _ _ (KPZ.measurable_bridge_integral (-a) u hm)]
    exact lintegral_congr fun x => bridge_split_test (neg_neg_of_pos ha) hu x y hL hR hLc
  have hh := hF (H' ω) hp f hf
  simp only [htime, zero_add] at hh
  rw [hshort, hlong, ← hh]
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
    sub_add_sub_cancel, sub_self, Real.exp_zero, ENNReal.ofReal_one, one_mul]

end KPZ.Foundations
