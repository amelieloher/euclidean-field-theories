module

public import KPZ.Proofs.Sec07.Ordered.Semigroup
import KPZ.Proofs.Closed.FoundationsStationaryMoments
import KPZ.Proofs.Closed.FoundationsFlowSmoothing
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Calculus
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Measurable
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Semigroup
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean
import KPZ.Proofs.Foundations.Flow.Tools.HeightLaw
import KPZ.Proofs.Foundations.Locality.Series
import KPZ.Proofs.Foundations.StationaryShift.Geometry
import KPZ.Proofs.Foundations.Flow.Basic.Reconstruction

/-! Square integrability of the smoothed observable and its increments at fixed parameters. -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.OrderedProof

open Foundations Foundations.StationaryProof

theorem ordered_smooth_measurable (b : ℝ) : Measurable (fun h : Height => smoothedHeight b h 0) :=
  maximiserMeasurable.1.comp ((measurable_const.prodMk measurable_id).prodMk measurable_const)

private theorem exp_bound_memLp {A : Type} [MeasurableSpace A] {ν : Measure A}
    {f u : A → ℝ} (hf : Measurable f)
    (hu : (∫⁻ x, ENNReal.ofReal (Real.exp (2 * u x)) ∂ν) < ⊤)
    (hle : ∀ᵐ x ∂ν, |f x| ≤ max (u x) 0) : MemLp f 2 ν := by
  apply (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).2
  refine ⟨(hf.pow_const 2).aestronglyMeasurable, (lintegral_mono_ae ?_).trans_lt hu⟩
  filter_upwards [hle] with x hx
  change ‖f x ^ 2‖ₑ ≤ ENNReal.ofReal (Real.exp (2 * u x))
  rw [← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have hb : max (u x) 0 ≤ Real.exp (u x) :=
    max_le ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)) (Real.exp_pos _).le
  rw [two_mul, Real.exp_add, ← pow_two, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (hx.trans hb) _

variable {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞} {μ : Measure Height}

private theorem ordered_osc_memLp (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hlt : l < ⊤) (hμ : IsStationaryLaw η d v l μ) : MemLp (fun h : Height => osc h) 2 μ := by
  have hl := (ENNReal.ofReal_pos.2 hd).trans_le hdl
  obtain ⟨C, hC⟩ := stationaryMoments η d l hd hdl hlt 0 2 v (by norm_num)
  have he : (∫⁻ h : Height, ENNReal.ofReal (Real.exp (2 * osc h)) ∂μ) < ⊤ := by
    refine lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := C))
    simpa using (hC v hv le_rfl μ hμ).2
  apply exp_bound_memLp Tools.measurable_osc he
  filter_upwards [hμ.2.1] with h hh
  have hn := (abs_nonneg _).trans (Tools.abs_center_le_osc hl hlt hh.1 0)
  rw [abs_of_nonneg hn, max_eq_left hn]

theorem ordered_initial_smooth_memLp (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hlt : l < ⊤) (hμ : IsStationaryLaw η d v l μ) {b : ℝ} (hb : 0 < b) :
    MemLp (fun h : Height => smoothedHeight b h 0) 2 μ := by
  have hl := (ENNReal.ofReal_pos.2 hd).trans_le hdl
  refine (ordered_osc_memLp hd hv hdl hlt hμ).mono' (ordered_smooth_measurable b).aestronglyMeasurable ?_
  filter_upwards [hμ.2.1] with h hh
  have hh' (y : Plane) : |h y| ≤ osc h := by
    have hc := Tools.abs_center_le_osc hl hlt hh.1 y
    change |h y - cellMean l h| ≤ osc h at hc
    simpa only [hh.2, sub_zero] using hc
  have hmass := HeightHeat.heatAverage_bounds hb
    ((Real.continuous_exp.comp h.continuous).measurable)
    (fun y => Real.exp_le_exp.mpr (abs_le.mp (hh' y)).1)
    (fun y => Real.exp_le_exp.mpr (abs_le.mp (hh' y)).2) 0
  change Real.exp (-(osc h)) ≤ (∫ y, heatKernel b (0 - y) * Real.exp (h y)) ∧
    (∫ y, heatKernel b (0 - y) * Real.exp (h y)) ≤ Real.exp (osc h) at hmass
  rw [Real.norm_eq_abs]
  unfold smoothedHeight
  exact abs_le.mpr ⟨by simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hmass.1,
    by simpa only [Real.log_exp] using Real.log_le_log ((Real.exp_pos _).trans_le hmass.1) hmass.2⟩

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {ξ : NoiseSpace l → Ω → ℝ}

private theorem ordered_short_smooth_memLp (hd : 0 < d) (hv : 0 ≤ v)
    (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    (hξ : IsRegularWhiteNoise l ξ P) (hμ : IsStationaryLaw η d v l μ)
    {r b : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) (hb : 0 < b) :
    MemLp (heightIncrement η d v ξ (fun h => smoothedHeight b h 0) r) 2 (μ.prod P) := by
  let : IsProbabilityMeasure μ := hμ.1
  have hl := (ENNReal.ofReal_pos.2 hd).trans_le hdl
  obtain ⟨C, q, _, hC⟩ := flowSmoothing η d l hd hdl hlt 0 r v hr
  obtain ⟨A, k, hA, _, _, _, hE, hbound⟩ := hC v hv le_rfl Ω P ξ hξ 0 r
    (by rw [sub_zero]) (by rwa [sub_zero])
  have hAm : Measurable A := hA.mono (Regional.noiseSigma_le hξ.toIsWhiteNoise) le_rfl
  have hA₂ : MemLp (fun ω => max (A ω) 0) 2 P :=
    exp_bound_memLp (hAm.max measurable_const)
      (by simpa using (hE 2).trans_lt (ENNReal.ofReal_lt_top (r := C 2)))
      (Filter.Eventually.of_forall fun _ => abs_of_nonneg (le_max_right _ _) |>.le)
  have hog := (ordered_osc_memLp hd hv hdl hlt hμ).comp_measurePreserving
    (measurePreserving_fst (μ := μ) (ν := P))
  have ha := hA₂.comp_measurePreserving (measurePreserving_snd (μ := μ) (ν := P))
  have hmeas : Measurable (heightIncrement η d v ξ (fun h => smoothedHeight b h 0) r) :=
    ((ordered_smooth_measurable b).comp (measurable_flow hd hv hdl hξ hr.le)).sub
      ((ordered_smooth_measurable b).comp measurable_fst)
  refine (hog.add ha).mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [measurePreserving_snd.quasiMeasurePreserving.ae hbound,
    ordered_periodic_start (P := P) hμ, rightHeight_periodic hd hv hdl hlt hξ hμ hr.le] with z hz hp hpp
  let H := rightHeight η d v ξ r z
  let B := osc z.1 + max (A z.2) 0
  have hB (x : Plane) : |H x - z.1 x| ≤ B :=
    ((hz z.1 hp.1).2.1 x).trans (add_le_add le_rfl (le_max_left _ _))
  have h₀ := KPZ.Foundations.Tools.bounded_of_periodic hl hlt (h := z.1) hp.1
  have h₁ := KPZ.Foundations.Tools.bounded_of_periodic hl hlt (h := H) hpp
  have hc := (smoothedHeightCalculus z.1 h₀ b hb).2.2.2.2.2.2.2
    H h₁ B (fun x => by linarith [(abs_le.mp (hB x)).2]) 0
  have hd' := (smoothedHeightCalculus H h₁ b hb).2.2.2.2.2.2.2
    z.1 h₀ B (fun x => by linarith [(abs_le.mp (hB x)).1]) 0
  change ‖smoothedHeight b H 0 - smoothedHeight b z.1 0‖ ≤ B
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem ordered_smooth_increment_memLp (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hlt : l < ⊤) (hξ : IsRegularWhiteNoise l ξ P) (hμ : IsStationaryLaw η d v l μ)
    {b : ℝ} (hb : 0 < b) {r : ℝ} (hr : 0 ≤ r) :
    MemLp (heightIncrement η d v ξ (fun h => smoothedHeight b h 0) r) 2 (μ.prod P) := by
  have hl := (ENNReal.ofReal_pos.2 hd).trans_le hdl
  let Θ : Height → ℝ := fun h => smoothedHeight b h 0
  have hΘ : Measurable Θ := ordered_smooth_measurable b
  have hadd (H : Height) (hH : IsPeriodic l H) (c : ℝ) :
      Θ (H + ContinuousMap.const Plane c) = Θ H + c :=
    StationaryShift.smooth_add hl hlt hb hH c 0
  have hind (n : ℕ) (u : ℝ) (hu : 0 ≤ u) (hun : u ≤ n) :
      MemLp (heightIncrement η d v ξ Θ u) 2 (μ.prod P) := by
    induction n generalizing u with
    | zero =>
      have he : u = 0 := le_antisymm (by exact_mod_cast hun) hu
      subst u
      have hz : heightIncrement η d v ξ Θ 0 = (0 : Height × Ω → ℝ) := by
        funext z
        change Θ (flow η d v ξ 0 0 z.1 z.2) - Θ z.1 = 0
        rw [KPZ.Foundations.FlowProof.flow_diagonal, sub_self]
      rw [hz]
      exact MemLp.zero
    | succ n ih =>
      by_cases hle : u ≤ 1
      · rcases hu.eq_or_lt with rfl | hu
        · exact ih 0 le_rfl (by positivity)
        · exact ordered_short_smooth_memLp hd hv hdl hlt hξ hμ hu hle hb
      · let s := u - 1
        have hs : 0 ≤ s := by dsimp [s]; linarith
        have hsn : s ≤ n := by push_cast at hun; dsimp [s]; linarith
        let M := rightState η d v ξ s
        let K (z : Height × Ω) := flow η d v ξ s (s+1) (M z) z.2
        let J (z : Height × Ω) := Θ (K z) - Θ (M z)
        have hM := rightState_preserving hd hv hdl hlt hξ hμ hs
        have hK : Measurable K :=
          (measurable_flow hd hv hdl hξ (by linarith : s ≤ s+1)).comp
            (hM.measurable.prodMk measurable_snd)
        have hJ : MemLp J 2 (μ.prod P) :=
          memLp_of_map_eq (measurable_fst.prodMk (measurable_flow hd hv hdl hξ zero_le_one))
            (hM.measurable.prodMk hK)
            (ordered_split_joint_law hd hv hdl hlt hξ hμ hs zero_le_one).symm
            ((hΘ.comp measurable_snd).sub (hΘ.comp measurable_fst))
            (ordered_short_smooth_memLp hd hv hdl hlt hξ hμ zero_lt_one le_rfl hb)
        have he : s + 1 = u := sub_add_cancel _ _
        rw [← he]
        exact ((ih s hs hsn).add hJ).ae_eq
          ((ordered_split_increment_ae hd hv hdl hlt hξ hμ hadd hs zero_le_one).mono
            fun _ hz => hz.2.symm)
  obtain ⟨n, hn⟩ := exists_nat_ge r
  exact hind n r hr hn

end KPZ.OrderedProof
