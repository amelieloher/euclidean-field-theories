module

public import KPZ.Proofs.Foundations.Flow.Future.Freeze
public import KPZ.Proofs.Foundations.Flow.Future.Joint
public import KPZ.Proofs.Foundations.Flow.Future.Variance
import KPZ.Proofs.Foundations.Flow.Future.Shift

/-!
# Law of the flow

Project the common joint law of the start, the flow and the future noise
onto the start and the flow at the prescribed times.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.Foundations

public theorem flowLaw_of (h : FlowBasic.Stmt) : FlowLaw.Stmt := by
  intro η d v l hd hv hdl hl Ω _ P _ ξ hξ Ω' _ P' _ ξ' hξ' s s' H H' hH hH' hh hp hi hi' k r hr
  let S := Set.Ici (0 : ℝ) ×ˢ (Set.univ : Set Plane)
  have hl₀ := (ENNReal.ofReal_pos.2 hd).trans_le hdl
  have hm (Ω₀ : Type) [MeasurableSpace Ω₀] (Q : Measure Ω₀) [IsProbabilityMeasure Q]
      (ζ : NoiseSpace l → Ω₀ → ℝ) (hζ : IsRegularWhiteNoise l ζ Q) (b : ℝ)
      (G : Ω₀ → Height) (hG : Measurable G) :
      Measurable (fun ω => (G ω, (fun i => flow η d v ζ b (b + r i) (G ω) ω),
        fun f : NoiseSpace l => Future.shiftNoiseToZero ζ b (restrictTest S f) ω)) :=
    hG.prodMk ((measurable_pi_iff.2 fun i =>
      (h η d v l hd hv hdl hl Ω₀ Q ζ hζ b (b + r i) (le_add_of_nonneg_right (hr i))).1.comp
        (hG.prodMk measurable_id)).prodMk
      (measurable_pi_iff.2 fun _ =>
        (Future.shiftNoiseToZero_white hl₀ hζ.toIsWhiteNoise b).measurable_uncurry.of_uncurry_left))
  let project : Height × (Fin k → Height) × (NoiseSpace l → ℝ) → Height × (Fin k → Height) :=
    fun p => (p.1, p.2.1)
  have hproject : Measurable project := measurable_fst.prodMk measurable_snd.fst
  have he := flowLaw_partJointNoise_of η d v l hd hv hdl hl Ω P ξ hξ Ω' P' ξ' hξ'
    s s' H H' hH hH' hh hp hi hi' k r hr
  have hmap := congrArg (Measure.map project) he
  exact (Measure.map_map hproject (hm Ω P ξ hξ s H hH)).symm.trans
    (hmap.trans (Measure.map_map hproject (hm Ω' P' ξ' hξ' s' H' hH')))

end KPZ.Foundations
