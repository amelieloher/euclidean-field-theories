module

public import KPZ.Proofs.Sec07.Ordered.Moments
public import KPZ.Proofs.Sec07.Ordered.ScaleLaw
public import KPZ.Proofs.Sec07.Ordered.Transport
import KPZ.Proofs.Foundations.StationaryShift.Geometry
import KPZ.Proofs.Foundations.Flow.Pullback.Heights

/-! The smoothing coboundary and the stationary ordered action in the new units. -/

public section

open MeasureTheory
open scoped ENNReal

namespace KPZ.OrderedProof

open Foundations Foundations.StationaryProof

variable {η : Mollifier} {d v a : ℝ} {l : ℝ≥0∞}
variable {μ ν : Measure Height}
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
variable {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
variable {ξ : NoiseSpace l → Ω → ℝ} {ξ' : NoiseSpace (l / ENNReal.ofReal a) → Ω' → ℝ}

theorem ordered_scale_coboundary (h : ConditionalPredictionLp.Stmt)
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    (ha : 0 < a) (hξ : IsRegularWhiteNoise l ξ P) (hμ : IsStationaryLaw η d v l μ)
    {r : ℝ} (hr : 0 ≤ r) :
    ∃ (g : Lp ℝ 2 μ) (e : Entries (μ.prod P) μ Prod.fst (rightState η d v ξ r)
        (heightIncrement η d v ξ (fun h => smoothedHeight 1 h 0) r))
      (e' : Entries (μ.prod P) μ Prod.fst (rightState η d v ξ r)
        (heightIncrement η d v ξ (fun h => smoothedHeight 1 (rescaleHeight a h) 0) r)),
      (fun h : Height => g h) =ᵐ[μ] (fun h => smoothedHeight (a^2) h 0 - smoothedHeight 1 h 0) ∧
      MemLp (heightIncrement η d v ξ (fun h => smoothedHeight 1 h 0) r) 2 (μ.prod P) ∧
      MemLp (heightIncrement η d v ξ (fun h => smoothedHeight 1 (rescaleHeight a h) 0) r)
        2 (μ.prod P) ∧
      e'.action = incrementTranslation (-g) ∘ e.action ∘ incrementTranslation g := by
  let : IsProbabilityMeasure μ := hμ.1
  let Θ : Height → ℝ := fun H => smoothedHeight 1 H 0
  let D : Height → ℝ := fun H => smoothedHeight (a^2) H 0 - Θ H
  let Θ' : Height → ℝ := fun H => smoothedHeight 1 (rescaleHeight a H) 0
  have ha₂ : 0 < a ^ 2 := sq_pos_of_pos ha
  have hD : MemLp D 2 μ := (ordered_initial_smooth_memLp hd hv hdl hlt hμ ha₂).sub
    (ordered_initial_smooth_memLp hd hv hdl hlt hμ zero_lt_one)
  let g := hD.toLp D
  have hI : MemLp (heightIncrement η d v ξ Θ r) 2 (μ.prod P) :=
    ordered_smooth_increment_memLp hd hv hdl hlt hξ hμ zero_lt_one hr
  obtain ⟨e⟩ := endpoint_entries h hd hv hdl hlt hξ hμ hr hI
  have hX : MeasurePreserving (Prod.fst : Height × Ω → Height) (μ.prod P) μ :=
    measurePreserving_fst
  have hY := rightState_preserving hd hv hdl hlt hξ hμ hr
  obtain ⟨e₀, he₀⟩ := e.conjugate h hX hY hI g
  have hl := (ENNReal.ofReal_pos.2 hd).trans_le hdl
  have hDc (H : Height) (hp : IsPeriodic l H) : D (center l H) = D H := by
    have hc := ordered_center_add_mean (l := l) H
    have hcp := Pullback.periodic_center hp
    calc
      _ = D (center l H + ContinuousMap.const Plane (cellMean l H)) := by
        unfold D Θ
        have hs (b : ℝ) (hb : 0 < b) :
            smoothedHeight b (center l H + ContinuousMap.const Plane (cellMean l H) : Height) 0 =
              smoothedHeight b (center l H) 0 + cellMean l H :=
          StationaryShift.smooth_add hl hlt hb hcp _ _
        rw [hs _ ha₂, hs _ zero_lt_one, add_sub_add_right_eq_sub]
      _ = D H := congrArg D hc
  have hEq : (((↑(-g : Lp ℝ 2 μ) : Height → ℝ) ∘ Prod.fst) +
      heightIncrement η d v ξ Θ r + (g ∘ rightState η d v ξ r)) =ᵐ[μ.prod P]
        heightIncrement η d v ξ Θ' r := by
    filter_upwards [hX.quasiMeasurePreserving.ae hD.coeFn_toLp,
      hY.quasiMeasurePreserving.ae hD.coeFn_toLp,
      hX.quasiMeasurePreserving.ae (Lp.coeFn_neg g),
      rightHeight_periodic hd hv hdl hlt hξ hμ hr] with z hx hy hn hp
    change (-g) z.1 + (Θ (rightHeight η d v ξ r z) - Θ z.1) +
      g (center l (rightHeight η d v ξ r z)) = Θ' (rightHeight η d v ξ r z) - Θ' z.1
    change g z.1 = D z.1 at hx
    change g (center l (rightHeight η d v ξ r z)) = D (center l (rightHeight η d v ξ r z)) at hy
    change (-g) z.1 = -g z.1 at hn
    rw [hn, hx, hy, hDc _ hp]
    simp only [Θ', ordered_smooth_scale ha, Θ, D]
    ring
  obtain ⟨e', he'⟩ := e₀.action_congr Filter.EventuallyEq.rfl Filter.EventuallyEq.rfl hEq
  have hL := (Lp.memLp (-g)).comp_measurePreserving hX
  have hR := (Lp.memLp g).comp_measurePreserving hY
  exact ⟨g, e, e', hD.coeFn_toLp, hI, ((hL.add hI).add hR).ae_eq hEq, he'.trans he₀⟩

theorem ordered_scaled_action (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hlt : l < ⊤) (ha : 0 < a) (hξ : IsRegularWhiteNoise l ξ P)
    (hξ' : IsRegularWhiteNoise _ ξ' P')
    (hμ : IsStationaryLaw η d v l μ) (hν : IsStationaryLaw η (d/a) v (l / ENNReal.ofReal a) ν)
    {t : ℝ} (ht : 0 ≤ t)
    (e : Entries (μ.prod P) μ Prod.fst (rightState η d v ξ (a^2*t))
      (heightIncrement η d v ξ (fun h => smoothedHeight 1 (rescaleHeight a h) 0) (a^2*t))) :
    ∃ T : Lp ℝ 2 ν ≃ₗ[ℝ] Lp ℝ 2 μ,
      (∀ f : Lp ℝ 2 ν, (fun h : Height => T f h) =ᵐ[μ] fun h => f (rescaleHeight a h)) ∧
      IsOrderedIncrementMatrix η (d/a) v ν P' ξ' (fun h => smoothedHeight 1 h 0) t
        ((fun z => (z.1, T.symm z.2.1, z.2.2)) ∘ e.action ∘
          (fun z => (z.1, T z.2.1, z.2.2))) := by
  let : IsProbabilityMeasure μ := hμ.1
  let r := a^2*t
  let L := l / ENNReal.ofReal a
  let S := rescaleHeight a
  let Θ : Height → ℝ := fun H => smoothedHeight 1 H 0
  have hr : 0 ≤ r := mul_nonneg (sq_nonneg _) ht
  have hS := ordered_scale_stationary hd hv hdl hlt ha hμ hν
  obtain ⟨T, hT⟩ := ordered_transport_exists hS (ordered_rescale_measurable a⁻¹)
    (ordered_rescale_inverse ha.ne') (fun H => by
      simpa only [inv_inv] using ordered_rescale_inverse (inv_ne_zero ha.ne') H)
  have he := ordered_scale_joint hd hv hdl hlt ha hξ hξ' hμ hν hS ht
  have hp := ordered_scale_cutoff ha hdl
  have hLt := ordered_scale_finite ha hlt
  have hC := measurable_center ((ENNReal.ofReal_pos.2 (div_pos hd ha)).trans_le hp) hLt
  have hΘ : Measurable Θ := ordered_smooth_measurable 1
  let F : Height × Height → Height × Height × ℝ :=
    fun z => (z.1, center L z.2, Θ z.2 - Θ z.1)
  have hF : Measurable F := measurable_fst.prodMk ((hC.comp measurable_snd).prodMk
    ((hΘ.comp measurable_snd).sub (hΘ.comp measurable_fst)))
  have hL : Measurable (fun z : Height × Ω => (S z.1, S (rightHeight η d v ξ r z))) :=
    (hS.measurable.comp measurable_fst).prodMk (hS.measurable.comp (measurable_flow hd hv hdl hξ hr))
  have hR : Measurable (fun z : Height × Ω' => (z.1, rightHeight η (d/a) v ξ' t z)) :=
    measurable_fst.prodMk (measurable_flow (div_pos hd ha) hv hp hξ' ht)
  have hLaw : incrementLaw (μ.prod P) (S ∘ Prod.fst) (S ∘ rightState η d v ξ r)
      (heightIncrement η d v ξ (Θ ∘ S) r) = incrementLaw (ν.prod P') Prod.fst
        (rightState η (d/a) v ξ' t) (heightIncrement η (d/a) v ξ' Θ t) := by
    change (μ.prod P).map (fun z : Height × Ω => (S z.1, S (rightHeight η d v ξ r z))) =
      (ν.prod P').map (fun z : Height × Ω' => (z.1, rightHeight η (d/a) v ξ' t z)) at he
    have hc := congrArg (Measure.map F) he
    rw [Measure.map_map hF hL, Measure.map_map hF hR] at hc
    simpa only [F, S, L, rightState, heightIncrement, incrementLaw, Function.comp_def,
      ordered_center_scale ha] using hc
  have hI : Measurable (heightIncrement η d v ξ (Θ ∘ S) r) :=
    (hΘ.comp (hS.measurable.comp (measurable_flow hd hv hdl hξ hr))).sub
      (hΘ.comp (hS.measurable.comp measurable_fst))
  have hI' : Measurable (heightIncrement η (d/a) v ξ' Θ t) :=
    (hΘ.comp (measurable_flow (div_pos hd ha) hv hp hξ' ht)).sub (hΘ.comp measurable_fst)
  have hY' : Measurable (rightState η (d/a) v ξ' t) :=
    hC.comp (measurable_flow (div_pos hd ha) hv hp hξ' ht)
  obtain ⟨e', he'⟩ := e.transport hS T hT measurePreserving_fst
    (rightState_preserving hd hv hdl hlt hξ hμ hr) hI measurable_fst hY' hI' hLaw
  have hi := ordered_smooth_increment_memLp (div_pos hd ha) hv hp hLt hξ' hν zero_lt_one ht
  exact ⟨T, hT, he' ▸ Entries.isOrdered (ξ := ξ') (Θ := Θ) e' hi⟩

end KPZ.OrderedProof
