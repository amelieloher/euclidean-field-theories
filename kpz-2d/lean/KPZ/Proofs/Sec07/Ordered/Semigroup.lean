module

public import KPZ.Proofs.Sec07.Ordered.Split
public import KPZ.Proofs.Sec07.Ordered.Law
import KPZ.Proofs.Foundations.StationaryShift.Geometry
import KPZ.Proofs.Foundations.Flow.Pullback.Heights

/-! The exact time step for a stationary additive observable. -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace

namespace KPZ.OrderedProof

open Foundations Foundations.StationaryProof

variable {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
variable {ξ : NoiseSpace l → Ω → ℝ} {μ : Measure Height}

theorem ordered_split_increment_ae [IsProbabilityMeasure P] (hd : 0 < d) (hv : 0 ≤ v)
    (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    (hξ : IsRegularWhiteNoise l ξ P) (hμ : IsStationaryLaw η d v l μ)
    {Θ : Height → ℝ}
    (hadd : ∀ H : Height, IsPeriodic l H → ∀ c : ℝ, Θ (H + ContinuousMap.const Plane c) = Θ H + c)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ∀ᵐ z : Height × Ω ∂μ.prod P,
      let K := flow η d v ξ s (s+t) (rightState η d v ξ s z) z.2
      rightState η d v ξ (s+t) z = center l K ∧
        heightIncrement η d v ξ Θ (s+t) z =
          heightIncrement η d v ξ Θ s z + (Θ K - Θ (rightState η d v ξ s z)) := by
  have hl := (ENNReal.ofReal_pos.2 hd).trans_le hdl
  filter_upwards [ordered_centered_cocycle hd hv hdl hlt hξ hμ hs (le_add_of_nonneg_right ht),
    rightHeight_periodic hd hv hdl hlt hξ hμ hs] with z hz hp
  dsimp only at hz ⊢
  constructor
  · change center l (rightHeight η d v ξ (s+t) z) = _
    rw [hz.2, StationaryShift.center_add hl hlt]
  · unfold heightIncrement
    have hm := hadd (rightState η d v ξ s z) (Pullback.periodic_center hp)
      (cellMean l (rightHeight η d v ξ s z))
    rw [show rightState η d v ξ s z + ContinuousMap.const Plane
      (cellMean l (rightHeight η d v ξ s z)) = rightHeight η d v ξ s z
      from ordered_center_add_mean _] at hm
    rw [hz.2, hadd _ hz.1, hm]
    ring

private theorem predict_eq_of_action {X Y X' Y' : Ω → Height} {I I' : Ω → ℝ}
    (e : Entries P μ X Y I) (e' : Entries P μ X' Y' I') (he : e.action = e'.action)
    (g : Option (Lp ℝ 2 μ)) : e.predict g = e'.predict g := by
  cases g with
  | none =>
    simpa only [Entries.predict, Entries.action, map_zero, one_smul, zero_add] using
      congrArg (fun U : OrderedMatrixSpace μ → OrderedMatrixSpace μ => (U (0, 0, 1)).2.1) he
  | some g =>
    simpa only [Entries.predict, Entries.action, zero_smul, add_zero] using
      congrArg (fun U : OrderedMatrixSpace μ → OrderedMatrixSpace μ => (U (0, g, 0)).2.1) he

private theorem map_pair_increment {Ω₀ : Type} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    {X H X' H' : Ω₀ → Height} {Θ : Height → ℝ}
    (hX : Measurable X) (hH : Measurable H) (hX' : Measurable X') (hH' : Measurable H')
    (hΘ : Measurable Θ) (hc : Measurable (center l))
    (h : P₀.map (fun q => (X q, H q)) = P₀.map (fun q => (X' q, H' q))) :
    incrementLaw P₀ X (center l ∘ H) (fun q => Θ (H q) - Θ (X q)) =
      incrementLaw P₀ X' (center l ∘ H') (fun q => Θ (H' q) - Θ (X' q)) := by
  let F : Height × Height → Height × Height × ℝ :=
    fun p => (p.1, center l p.2, Θ p.2 - Θ p.1)
  have hF : Measurable F := measurable_fst.prodMk ((hc.comp measurable_snd).prodMk
    ((hΘ.comp measurable_snd).sub (hΘ.comp measurable_fst)))
  simpa only [Measure.map_map hF (hX.prodMk hH), Measure.map_map hF (hX'.prodMk hH'),
    incrementLaw, Function.comp_def, F] using congrArg (Measure.map F) h

theorem ordered_semigroup [IsProbabilityMeasure P] (hd : 0 < d) (hv : 0 ≤ v)
    (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤) (hξ : IsRegularWhiteNoise l ξ P)
    (hμ : IsStationaryLaw η d v l μ) {Θ : Height → ℝ} (hΘ : Measurable Θ)
    (hadd : ∀ H : Height, IsPeriodic l H → ∀ c : ℝ, Θ (H + ContinuousMap.const Plane c) = Θ H + c)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hIs : MemLp (heightIncrement η d v ξ Θ s) 2 (μ.prod P))
    (hIt : MemLp (heightIncrement η d v ξ Θ t) 2 (μ.prod P))
    (eS : Entries (μ.prod P) μ Prod.fst (rightState η d v ξ s) (heightIncrement η d v ξ Θ s))
    (eT : Entries (μ.prod P) μ Prod.fst (rightState η d v ξ t) (heightIncrement η d v ξ Θ t))
    (eST : Entries (μ.prod P) μ Prod.fst (rightState η d v ξ (s+t))
      (heightIncrement η d v ξ Θ (s+t))) :
    eST.action = eS.action ∘ eT.action := by
  let : IsProbabilityMeasure μ := hμ.1
  let M := rightState η d v ξ s
  let K (z : Height × Ω) := flow η d v ξ s (s+t) (M z) z.2
  let K₀ (z : Height × Ω) := flow η d v ξ s (s+t) z.1 z.2
  let I := heightIncrement η d v ξ Θ s
  let J (z : Height × Ω) := Θ (K z) - Θ (M z)
  let J₀ (z : Height × Ω) := Θ (K₀ z) - Θ z.1
  have hM := rightState_preserving hd hv hdl hlt hξ hμ hs
  have hC := measurable_center ((ENNReal.ofReal_pos.2 hd).trans_le hdl) hlt
  have hst := le_add_of_nonneg_right (a := s) ht
  have hK₀ : Measurable K₀ := measurable_flow hd hv hdl hξ hst
  have hK : Measurable K :=
    hK₀.comp (hM.measurable.prodMk measurable_snd)
  have hHt : Measurable (rightHeight η d v ξ t) := measurable_flow hd hv hdl hξ ht
  have hV : Measurable (fun p : Height × Height => Θ p.2 - Θ p.1) :=
    (hΘ.comp measurable_snd).sub (hΘ.comp measurable_fst)
  have hA := ordered_split_joint_law hd hv hdl hlt hξ hμ hs ht
  have hB := ordered_restart_law (s := s) hd hv hdl hlt hξ hμ ht measurePreserving_fst (product_indep hξ μ _)
  have hJ : MemLp J 2 (μ.prod P) :=
    memLp_of_map_eq (measurable_fst.prodMk hHt) (hM.measurable.prodMk hK) hA.symm hV hIt
  have hJ₀ : MemLp J₀ 2 (μ.prod P) :=
    memLp_of_map_eq (measurable_fst.prodMk hHt) (measurable_fst.prodMk hK₀) hB.symm hV hIt
  have hZ : MeasurePreserving (center l ∘ K) (μ.prod P) μ := by
    have hR := rightState_preserving hd hv hdl hlt hξ hμ (add_nonneg hs ht)
    refine ⟨hC.comp hK, (Measure.map_congr ?_).trans hR.map_eq⟩
    exact (ordered_split_increment_ae hd hv hdl hlt hξ hμ hadd hs ht).mono fun _ hz => hz.1.symm
  have hZ₀ : MeasurePreserving (center l ∘ K₀) (μ.prod P) μ := by
    have hR := rightState_preserving hd hv hdl hlt hξ hμ ht
    let F : Height × Height → Height := center l ∘ Prod.snd
    have hF : Measurable F := hC.comp measurable_snd
    have he := congrArg (Measure.map F) hB
    rw [Measure.map_map hF (measurable_fst.prodMk hK₀),
      Measure.map_map hF (measurable_fst.prodMk hHt)] at he
    exact ⟨hC.comp hK₀, he.trans hR.map_eq⟩
  have hItm : Measurable (heightIncrement η d v ξ Θ t) :=
    hV.comp (measurable_fst.prodMk hHt)
  obtain ⟨eA, heA⟩ := eT.copy (I' := J) measurable_fst (hC.comp hHt) hItm
    hM.measurable (hC.comp hK) (hV.comp (hM.measurable.prodMk hK))
    (map_pair_increment hM.measurable hK measurable_fst hHt hΘ hC hA).symm
  obtain ⟨eB, heB⟩ := eT.copy (I' := J₀) measurable_fst (hC.comp hHt) hItm
    measurable_fst (hC.comp hK₀) (hV.comp (measurable_fst.prodMk hK₀))
    (map_pair_increment measurable_fst hK₀ measurable_fst hHt hΘ hC hB).symm
  have hsplit := ordered_split_increment_ae hd hv hdl hlt hξ hμ hadd hs ht
  obtain ⟨eTot, heTot⟩ := eST.action_congr Filter.EventuallyEq.rfl
    (hsplit.mono fun _ hz => hz.1) (show heightIncrement η d v ξ Θ (s+t) =ᵐ[μ.prod P] I + J
      from hsplit.mono fun _ hz => hz.2)
  have he := eS.concat eA eTot measurePreserving_fst hZ hIs hJ (by
    intro f g
    let W : Height × Height → ℝ := fun q =>
      match f with | none => Θ q.2 - Θ q.1 | some k => k q.1
    let V : Height × Height → ℝ := fun q =>
      match g with | none => Θ q.2 - Θ q.1 | some k => k (center l q.2)
    have hW : Measurable W := by
      cases f with
      | none => exact hV
      | some k => exact (Lp.stronglyMeasurable k).measurable.comp measurable_fst
    have hVm : Measurable V := by
      cases g with
      | none => exact hV
      | some k => exact (Lp.stronglyMeasurable k).measurable.comp (hC.comp measurable_snd)
    have hW_eq (z : Height × Ω) :
        W (z.1, rightHeight η d v ξ s z) = endpointTest Prod.fst I f z := by cases f <;> rfl
    have hV_eq (z : Height × Ω) :
        V (M z, K z) = endpointTest (center l ∘ K) J g z := by cases g <;> rfl
    have hV₀_eq (z : Height × Ω) :
        V (z.1, K₀ z) = endpointTest (center l ∘ K₀) J₀ g z := by cases g <;> rfl
    have hprod := integrable_mul_of_memLp_two
      (endpointTest_memLp measurePreserving_fst hIs f) (endpointTest_memLp hZ hJ g)
    have hfreeze := ordered_split_weighted hd hv hdl hlt hξ hμ hs ht hW hVm (by
      change Integrable (fun z => W (z.1, rightHeight η d v ξ s z) * V (M z, K z)) _
      simpa only [hW_eq, hV_eq] using hprod)
    have hp := ordered_predict_fiber (F := fun z => V (z.1, K₀ z))
      (by simpa only [hV₀_eq] using endpointTest_memLp hZ₀ hJ₀ g) (eB.predict g)
      (by intro k; simpa only [hV₀_eq] using eB.predict_pair k g)
    have hstart : (∫ z, endpointTest Prod.fst I f z * endpointTest (center l ∘ K) J g z
        ∂μ.prod P) = ∫ z, W (z.1, rightHeight η d v ξ s z) * V (M z, K z) ∂μ.prod P := by
      simp only [hW_eq, hV_eq]
    refine hstart.trans (hfreeze.trans (integral_congr_ae ?_))
    filter_upwards [hM.quasiMeasurePreserving.ae hp] with z hz
    change W (z.1, rightHeight η d v ξ s z) *
      (∫ ω, V (M z, K₀ (M z, ω)) ∂P) = endpointTest Prod.fst I f z * eA.predict g (M z)
    rw [hW_eq, predict_eq_of_action eA eB (heA.trans heB.symm) g]
    exact congrArg (endpointTest Prod.fst I f z * ·) hz.symm)
  exact heTot.symm.trans (he.trans (congrArg (eS.action ∘ ·) heA))

end KPZ.OrderedProof
