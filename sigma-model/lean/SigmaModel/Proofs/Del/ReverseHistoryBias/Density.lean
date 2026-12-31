module

public import SigmaModel.Statements.Del.ReverseBias
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# The restricted joint draw and the transported density (for `DelReverseHistoryBias`),
P2:L3776–3808: where the draws live, and the sup bound of the transported density on its
support, from the transport identity and the oscillation of the energy increment.
-/

public section

namespace SigmaModel.DelReverseHistoryBias

open MeasureTheory ProbabilityTheory Compact Hist Stiff Grad Del
open scoped ENNReal

variable {g : Grid} [LinearOrder g.TestLabel] {D : ConditionalData g 2}
  {p : StepData g.X g.Y g.Y g.TestLabel 3}

theorem cut_bounds (F : Finset g.Y) (S : Config g.X 3) (χ : PassProfile (1/2) 1) (v : ℝ)
    (z : Config g.X 3 × p.Collection) :
    0 ≤ DelJointCut p F S χ v z ∧ DelJointCut p F S χ v z ≤ 1 := by
  unfold DelJointCut
  split_ifs
  · exact ⟨Finset.prod_nonneg fun _ _ => (χ.bounds _).1,
      Finset.prod_le_one₀ (fun _ _ => (χ.bounds _).1) fun _ _ => (χ.bounds _).2⟩
  · exact ⟨le_rfl, zero_le_one⟩

omit [LinearOrder g.TestLabel] in
/-- The residual spins of the compact residual law satisfy the output guard. -/
theorem residual_output {φ : ℝ → ℝ} {t : Tests} {U₀ : Config g.X 3 → ℝ} {θ : ℝ}
    {a : Allocation g} (hobs : ObservationStep g p φ t U₀ D.centres θ a)
    (ht : D.tests = t) (hσ : 0 < t.σ) {U : Config g.Y 3} (hU : Ecut t.rate U < 8 * t.T) :
    ∀ᵐ q ∂compactResidual D U, (q, U) ∈ p.output := by
  obtain ⟨-, -, -, -, -, houtput, -⟩ := hobs
  have hm : MeasurableSet {q : Config g.X 3 |
      ¬∀ x, residualChord q (D.centres U) x ≤ 2 * t.σ} := by
    have : {q : Config g.X 3 | ∀ x, residualChord q (D.centres U) x ≤ 2 * t.σ} =
        ⋂ x, {q | residualChord q (D.centres U) x ≤ 2 * t.σ} := by
      ext q
      simp
    refine (this ▸ MeasurableSet.iInter fun x => ?_).compl
    exact (isClosed_le (by unfold residualChord; fun_prop) continuous_const).measurableSet
  have h0 : compactResidual D U {q | ¬∀ x, residualChord q (D.centres U) x ≤ 2 * t.σ} = 0 := by
    unfold compactResidual Grid.conditionalFine
    rw [withDensity_apply _ hm]
    refine setLIntegral_eq_zero hm fun q hq => ?_
    obtain ⟨x, hx⟩ := not_forall.1 hq
    have hξ : D.tests.ξ (residualChord q (D.centres U) x) = 0 := by
      unfold Tests.ξ
      refine ite_eq_right (not_lt.2 ?_)
      have := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 2 * t.σ) (not_le.1 hx).le 2
      rw [ht]
      nlinarith
    have : g.regularIntegrand D.φ D.tests D.b D.incoming.U D.centres D.Z q U = 0 := by
      unfold Grid.regularIntegrand
      rw [Finset.prod_eq_zero (Finset.mem_univ x) hξ, mul_zero]
    simp [this]
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with q hq
  rw [houtput]
  exact ⟨hU, not_not.1 hq⟩

/-- The joint draw is the residual law followed by the history law. -/
theorem jointDraw_eq_compProd (U : Config g.Y 3) [IsProbabilityMeasure (compactResidual D U)]
    (K : Kernel (State g.X g.Y 3) p.Collection) [IsSFiniteKernel K]
    (hK : ∀ r, K r = p.π ∅ r) :
    DelJointDraw D p U = compactResidual D U ⊗ₘ
      K.comap (fun q => (q, U)) (measurable_id.prodMk measurable_const) := by
  rw [Measure.compProd_eq_comp_prod]
  unfold DelJointDraw
  congr 1
  funext q
  rw [Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod, Kernel.comap_apply, hK]

private theorem weight_ne_zero_iff (r : State g.X g.Y 3)
    (γ : p.Collection) : p.weight ∅ r γ ≠ 0 ↔ p.active ∅ r γ := by
  classical
  unfold StepData.weight
  split_ifs with h
  · refine iff_of_true (mul_ne_zero (Real.exp_pos _).ne' (List.prod_pos ?_).ne') h
    intro x hx
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hx
    exact (h.2.2 w hw).2
  · exact iff_of_false (not_not.2 rfl) h

/-- The draws of the joint law are outputs with active collections. -/
theorem jointDraw_support (U : Config g.Y 3) [IsProbabilityMeasure (compactResidual D U)]
    (K : Kernel (State g.X g.Y 3) p.Collection) [IsSFiniteKernel K]
    (hK : ∀ r, K r = p.π ∅ r) (hout : MeasurableSet p.output)
    (hw : Measurable (fun z : State g.X g.Y 3 × p.Collection => p.weight ∅ z.1 z.2))
    (hq : ∀ᵐ q ∂compactResidual D U, (q, U) ∈ p.output)
    (hact : ∀ᵐ q ∂compactResidual D U, ∀ᵐ γ ∂p.π ∅ (q, U), p.active ∅ (q, U) γ) :
    ∀ᵐ z ∂DelJointDraw D p U, (z.1, U) ∈ p.output ∧ p.active ∅ (z.1, U) z.2 := by
  rw [jointDraw_eq_compProd U K hK]
  refine Measure.ae_compProd_of_ae_ae ?_ ?_
  · have h1 : Measurable fun z : Config g.X 3 × p.Collection => (z.1, U) :=
      measurable_fst.prodMk measurable_const
    have h2 : Measurable fun z : Config g.X 3 × p.Collection => p.weight ∅ (z.1, U) z.2 :=
      hw.comp (h1.prodMk measurable_snd)
    have h3 : MeasurableSet {z : Config g.X 3 × p.Collection | p.weight ∅ (z.1, U) z.2 ≠ 0} :=
      (h2 (measurableSet_singleton 0)).compl
    have : {z : Config g.X 3 × p.Collection |
        (z.1, U) ∈ p.output ∧ p.active ∅ (z.1, U) z.2} =
        (fun z => (z.1, U)) ⁻¹' p.output ∩ {z | p.weight ∅ (z.1, U) z.2 ≠ 0} := by
      ext z
      exact and_congr_right fun _ => (weight_ne_zero_iff _ _).symm
    rw [this]
    exact (h1 hout).inter h3
  · filter_upwards [hq, hact] with q h1 h2
    rw [Kernel.comap_apply, hK]
    filter_upwards [h2] with γ h
    exact ⟨h1, h⟩

/-- P2:L3798–3806. On the support of the transported restriction, the draw is the image of a
good draw at `V` and the transported density is at most `2 exp(b eps / 16)`. -/
theorem target_facts {Sstar : Config g.Y 3 → Config g.X 3} {V V' : Config g.Y 3}
    {P₀ F : Finset g.Y} {eps v : ℝ} {χ : PassProfile (1/2) 1}
    {T : Config g.X 3 ≃ Config g.X 3} {a₀ : ℝ} (hb : 0 ≤ D.b)
    (htr : DelRestrictedTransport D p Sstar V V' P₀ F eps v χ T a₀)
    [IsProbabilityMeasure (DelJointDraw D p V)]
    [IsProbabilityMeasure (DelJointDraw D p V')]
    (hA : ∀ᵐ z ∂DelJointDraw D p V, (z.1, V) ∈ p.output ∧ p.active ∅ (z.1, V) z.2)
    (hZ₀ : 1/2 ≤ ∫ z, DelJointCut p F (Sstar V) χ v z ∂DelJointDraw D p V)
    (hZ₁ : 1/2 ≤ ∫ z, DelJointCut p F (Sstar V) χ v (T.symm z.1, z.2)
      ∂DelJointDraw D p V') :
    ∀ᵐ y ∂DelJointDraw D p V', 0 < DelJointCut p F (Sstar V) χ v (T.symm y.1, y.2) →
      ((T.symm y.1, V) ∈ p.output ∧ p.active ∅ (T.symm y.1, V) y.2) ∧
      (Collection.undo y.2 (y.1, V')).1 = T (Collection.undo y.2 (T.symm y.1, V)).1 ∧
      DelTargetDensity D p V V' F (Sstar V) χ v T a₀ y ≤ 2 * Real.exp (D.b * eps / 16) := by
  obtain ⟨hT, hTs, hψm, hincm, -, hcomm, hmap, hosc⟩ := htr
  set Λ := DelJointDraw D p V with hΛ
  set Λ' := DelJointDraw D p V' with hΛ'
  set ψ := DelJointCut p F (Sstar V) χ v with hψ
  set inc := DelTransportIncrement D p V V' T
  set move : Config g.X 3 × p.Collection → Config g.X 3 × p.Collection :=
    fun z => (T z.1, z.2) with hmove
  set unmove : Config g.X 3 × p.Collection → Config g.X 3 × p.Collection :=
    fun z => (T.symm z.1, z.2) with hunmove
  have hmm : Measurable move := (hT.comp measurable_fst).prodMk measurable_snd
  have hum : Measurable unmove := (hTs.comp measurable_fst).prodMk measurable_snd
  have hψ0 : ∀ z, 0 ≤ ψ z := fun z => (cut_bounds _ _ _ _ z).1
  have hψ1 : ∀ z, ψ z ≤ 1 := fun z => (cut_bounds _ _ _ _ z).2
  set ν := Λ.withDensity (fun z => ENNReal.ofReal (ψ z)) with hν
  -- the good draws at `V`
  set Gd : Config g.X 3 × p.Collection → Prop := fun z => 0 < ψ z ∧
    ((z.1, V) ∈ p.output ∧ p.active ∅ (z.1, V) z.2) ∧
    (Collection.undo z.2 (T z.1, V')).1 = T (Collection.undo z.2 (z.1, V)).1 with hGd
  have hgood : ∀ᵐ z ∂ν, Gd z := by
    have hpos : ∀ᵐ z ∂ν, ENNReal.ofReal (ψ z) ≠ 0 :=
      (ae_withDensity_iff hψm.ennreal_ofReal).2 (.of_forall fun _ h => h)
    filter_upwards [hpos, (withDensity_absolutelyContinuous _ _).ae_le hA, hcomm] with z h1 h2 h3
    exact ⟨not_le.1 fun h => h1 (ENNReal.ofReal_eq_zero.2 h), h2, h3⟩
  have hback : (ν.map move).map unmove = ν := by
    rw [Measure.map_map hum hmm]
    have : unmove ∘ move = id := by
      funext z
      simp [unmove, move]
    rw [this, Measure.map_id]
  set e : Config g.X 3 × p.Collection → ℝ := fun z => Real.exp (a₀ + D.b * inc (unmove z))
    with he
  have hem : Measurable e := (((hincm.comp hum).const_mul _).const_add _).exp
  have hmap' : ν.map move = Λ'.withDensity (fun z => ENNReal.ofReal (ψ (unmove z) * e z)) :=
    hmap
  have hbarg : ∀ᵐ y ∂Λ', 0 < ψ (unmove y) → Gd (unmove y) := by
    have h1 : ∀ᵐ y ∂ν.map move, Gd (unmove y) := by
      refine ae_of_ae_map hum.aemeasurable ?_
      rw [hback]
      exact hgood
    rw [hmap'] at h1
    have hd : Measurable fun z => ψ (unmove z) * e z := (hψm.comp hum).mul hem
    have h2 := (ae_withDensity_iff hd.ennreal_ofReal).1 h1
    filter_upwards [h2] with y hy hpos
    exact hy (ENNReal.ofReal_pos.2 (mul_pos hpos (Real.exp_pos _))).ne'
  -- the masses
  have hψi : Integrable ψ Λ := Integrable.of_bound hψm.aestronglyMeasurable 1
    (.of_forall fun z => by rw [Real.norm_of_nonneg (hψ0 z)]; exact hψ1 z)
  have hψi' : Integrable (fun y => ψ (unmove y)) Λ' :=
    Integrable.of_bound (hψm.comp hum).aestronglyMeasurable 1
      (.of_forall fun z => by rw [Real.norm_of_nonneg (hψ0 _)]; exact hψ1 _)
  set Z₀ := ∫ z, ψ z ∂Λ with hZ0def
  set Z₁ := ∫ z, ψ (unmove z) ∂Λ' with hZ1def
  have hmass : ∫⁻ y, ENNReal.ofReal (ψ (unmove y) * e y) ∂Λ' = ENNReal.ofReal Z₀ := by
    have h1 : (ν.map move) Set.univ = ν Set.univ := by
      rw [Measure.map_apply hmm MeasurableSet.univ, Set.preimage_univ]
    rw [hmap', withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hν,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
    rw [h1, hZ0def, ofReal_integral_eq_lintegral_ofReal hψi (.of_forall hψ0)]
  have hsup : ∀ z, Gd z → Real.exp (a₀ + D.b * inc z) * Z₁ ≤
      Real.exp (D.b * eps / 16) * Z₀ := by
    intro z hz
    set c := Real.exp (-(D.b * eps / 16)) * Real.exp (a₀ + D.b * inc z) with hc
    have hc0 : 0 ≤ c := by positivity
    have hle : ∫⁻ y, ENNReal.ofReal (c * ψ (unmove y)) ∂Λ' ≤
        ∫⁻ y, ENNReal.ofReal (ψ (unmove y) * e y) ∂Λ' := by
      refine lintegral_mono_ae ?_
      filter_upwards [hbarg] with y hy
      refine ENNReal.ofReal_le_ofReal ?_
      rcases (hψ0 (unmove y)).eq_or_lt with h0 | hpos
      · rw [← h0, mul_zero, zero_mul]
      · have hyg := hy hpos
        have ho := hosc (unmove y) z hyg.1 hz.1 hyg.2.1.1 hz.2.1.1 hyg.2.1.2 hz.2.1.2
        have h2 : c ≤ e y := by
          rw [hc, he, ← Real.exp_add]
          refine Real.exp_le_exp.2 ?_
          have h3 := mul_le_mul_of_nonneg_left (abs_sub_le_iff.1 ho).2 hb
          change -(D.b * eps / 16) + (a₀ + D.b * inc z) ≤ a₀ + D.b * inc (unmove y)
          change D.b * (inc z - inc (unmove y)) ≤ D.b * (eps / 16) at h3
          linarith
        rw [mul_comm (ψ (unmove y))]
        exact mul_le_mul_of_nonneg_right h2 hpos.le
    rw [hmass, ← ofReal_integral_eq_lintegral_ofReal (hψi'.const_mul c)
      (.of_forall fun y => mul_nonneg hc0 (hψ0 _)), integral_const_mul, ← hZ1def,
      ENNReal.ofReal_le_ofReal_iff (integral_nonneg hψ0)] at hle
    have h4 := mul_le_mul_of_nonneg_left hle (Real.exp_pos (D.b * eps / 16)).le
    refine le_trans (le_of_eq ?_) h4
    rw [hc, ← mul_assoc, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  filter_upwards [hbarg] with y hy hpos
  have hyg := hy hpos
  have hT' : T (unmove y).1 = y.1 := T.apply_symm_apply _
  refine ⟨hyg.2.1, ?_, ?_⟩
  · have := hyg.2.2
    rwa [hT'] at this
  · have h1 := hsup (unmove y) hyg
    have hZ0 : 0 < Z₀ := lt_of_lt_of_le (by norm_num) hZ₀
    change ψ (unmove y) * e y / Z₀ ≤ _
    rw [div_le_iff₀ hZ0]
    refine (mul_le_of_le_one_left (Real.exp_pos _).le (hψ1 _)).trans ?_
    have h2 : e y * (1/2) ≤ e y * Z₁ := mul_le_mul_of_nonneg_left hZ₁ (Real.exp_pos _).le
    have h3 : e y * Z₁ ≤ Real.exp (D.b * eps / 16) * Z₀ := h1
    linarith

end SigmaModel.DelReverseHistoryBias
