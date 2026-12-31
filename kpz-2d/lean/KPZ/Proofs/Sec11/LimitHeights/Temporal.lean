module

import KPZ.Proofs.Sec11.LimitMaximum.Anchor
public import KPZ.Proofs.Sec11.LimitHeights.Spatial
import KPZ.Proofs.Foundations.StationaryShift
import KPZ.Proofs.Closed.FoundationsFlowBasic
import KPZ.Proofs.Sec08.BoundedInput.PlaneConvex
import KPZ.Proofs.Sec10.Stationary.Profiles
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Measurable
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Normalization
import Mathlib.Probability.IdentDistrib
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean

/-! The one-point time increment from Proposition 10.4 in prelimit units
(Step 1 of the proof of Theorem 11.1). -/

public noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace KPZ.LimitHeights

variable {η : Mollifier} {Cw : ℝ} (B : StationaryScale η Cw)

private theorem measurable_smooth (a : ℝ) (x : Plane) :
    Measurable (fun ω => smoothedHeight 1 (B.H a ω) x) :=
  Foundations.maximiserMeasurable.1.comp
    ((measurable_const.prodMk (B.stationary.measurable a)).prodMk measurable_const)

private theorem shift_increment (a u : ℝ) (z : Plane) :
    IdentDistrib
      (fun ω => smoothedHeight 1 (B.H (u + a) ω) z - smoothedHeight 1 (B.H a ω) z)
      (fun ω => smoothedHeight 1 (B.H u ω) 0 - smoothedHeight 1 (B.H 0 ω) 0) B.P B.P := by
  let ξ' := mapNoise (l' := B.side) (spaceTimeShift B.side (-a) (fun _ => -z)) 1 B.ξ
  let E := (Fin 0 → Height) × (Fin 1 → ℝ) × (NoiseSpace B.side → ℝ)
  let X (ω : B.Ω) : E := (Fin.elim0, fun _ => smoothedHeight 1 (B.H (u + a) ω) z -
    smoothedHeight 1 (B.H a ω) z, fun f => ξ' f ω)
  let Y (ω : B.Ω) : E := (Fin.elim0, fun _ => smoothedHeight 1 (B.H u ω) 0 -
    smoothedHeight 1 (B.H 0 ω) 0, fun f => B.ξ f ω)
  have he : B.P.map X = B.P.map Y := by
    have h := Foundations.stationaryShift η B.Ω B.P B.side B.ξ B.white B.d B.v
      B.window.d_pos B.window.v_pos.le (cutoff_le_side B) B.side_lt
      B.μ B.stationaryMeasure B.H B.stationary B.heightLaw
      a z 0 1 Fin.elim0 (fun _ => u) (fun _ => 1) (fun _ => 0) (fun _ => one_pos)
    convert h using 2
    · funext ω
      apply Prod.ext
      · funext i
        exact Fin.elim0 i
      · simp only [X, ξ', zero_add]
    · funext ω
      apply Prod.ext
      · funext i
        exact Fin.elim0 i
      · rfl
  have hx : Measurable X := by
    refine (measurable_const.prodMk ((measurable_pi_iff.mpr fun _ =>
      (measurable_smooth B _ _).sub (measurable_smooth B _ _)).prodMk ?_))
    apply measurable_pi_iff.mpr
    intro f
    change Measurable (fun ω => B.ξ _ ω)
    exact B.white.measurable_uncurry.of_uncurry_left
  have hy : Measurable Y :=
    measurable_const.prodMk ((measurable_pi_iff.mpr fun _ =>
      (measurable_smooth B _ _).sub (measurable_smooth B _ _)).prodMk
      (measurable_pi_iff.mpr fun _ => B.white.measurable_uncurry.of_uncurry_left))
  exact (IdentDistrib.mk hx.aemeasurable hy.aemeasurable he).comp
    ((measurable_pi_apply (0 : Fin 1)).comp measurable_snd.fst)

private theorem centered_flow_increment {u : ℝ} (hu : 0 < u) :
    (fun ω =>
      smoothedHeight 1 (flow η B.d B.v B.ξ 0 u (center B.side (B.H 0 ω)) ω) 0 -
        smoothedHeight 1 (center B.side (B.H 0 ω)) 0) =ᵐ[B.P]
        (fun ω => smoothedHeight 1 (B.H u ω) 0 - smoothedHeight 1 (B.H 0 ω) 0) := by
  filter_upwards [B.stationary.flow 0 u hu, periodic_ae B 0, periodic_ae B u,
    (Foundations.flowBasic η B.d B.v B.side B.window.d_pos B.window.v_pos.le
      (cutoff_le_side B) B.side_lt B.Ω B.P B.ξ B.white 0 u hu.le).2.2.1]
    with ω hflow hper₀ hper hbasic
  obtain ⟨C₀, hC₀⟩ := KPZ.Foundations.Tools.bounded_of_periodic (side_pos B) B.side_lt (h := _)
    hper₀
  obtain ⟨C, hC⟩ := KPZ.Foundations.Tools.bounded_of_periodic (side_pos B) B.side_lt (h := _) hper
  let c := cellMean B.side (B.H 0 ω)
  have hc : center B.side (B.H 0 ω) = B.H 0 ω + ContinuousMap.const Plane (-c) := by
    ext x
    exact sub_eq_add_neg _ _
  have hfc := (hbasic (B.H 0 ω) hper₀).2.1 (-c)
  rw [hc, hfc, ← hflow]
  change smoothedHeight 1 (fun z => B.H u ω z + -c) 0 -
    smoothedHeight 1 (fun z => B.H 0 ω z + -c) 0 = _
  rw [BoundedInputProof.smooth_add_const (B.H u ω).continuous.measurable
    (fun z => (le_abs_self _).trans (hC z)) one_pos,
    BoundedInputProof.smooth_add_const (B.H 0 ω).continuous.measurable
    (fun z => (le_abs_self _).trans (hC₀ z)) one_pos, add_sub_add_right_eq_sub]

/-- Divide the fixed-time physical estimate by the growth unit after translating the observation. -/
theorem point_increment {s t : ℝ} (hst : s < t) (hT : 0 < B.T) (x : Plane)
    {p D : ℝ}
    (hbound : let u := B.T * (t - s)
      let H₀ := fun ω => center B.side (B.H 0 ω)
      let V := fun ω => smoothedHeight 1 (flow η B.d B.v B.ξ 0 u (H₀ ω) ω) 0 -
        smoothedHeight 1 (H₀ ω) 0 - velocity η B.d B.v B.Pp B.ξp * u
      MemLp V (ENNReal.ofReal p) B.P ∧ eLpNorm V (ENNReal.ofReal p) B.P ≤ ENNReal.ofReal D) :
    let X := fun ω => B.heightSlice t ω x - B.heightSlice s ω x
    MemLp X (ENNReal.ofReal p) B.P ∧
      eLpNorm X (ENNReal.ofReal p) B.P ≤ ENNReal.ofReal (D / B.size η B.T) := by
  dsimp only at hbound ⊢
  let u := B.T * (t - s)
  let a := B.T * s
  let z := B.radius η • x
  let γ := velocity η B.d B.v B.Pp B.ξp
  let A := B.size η B.T
  have hu : 0 < u := mul_pos hT (sub_pos.mpr hst)
  have ha : u + a = B.T * t := by dsimp [u, a]; ring
  have hlaw := (shift_increment B a u z).comp
    (measurable_id.sub_const (γ * u))
  dsimp only [Function.comp_def, id_eq] at hlaw
  have hV := (centered_flow_increment B hu).sub (EventuallyEq.rfl :
    (fun _ : B.Ω => γ * u) =ᵐ[B.P] (fun _ : B.Ω => γ * u))
  have hm := (memLp_congr_ae hV).mp hbound.1
  have hn := (eLpNorm_congr_ae hV).symm.trans_le hbound.2
  have hLp := hlaw.memLp_iff.mpr hm
  have hnorm := (hlaw.eLpNorm_eq _).trans_le hn
  have h_scaled :
      (fun ω => B.heightSlice t ω x - B.heightSlice s ω x) =ᵐ[B.P]
      A⁻¹ • (fun ω => smoothedHeight 1 (B.H (u + a) ω) z -
        smoothedHeight 1 (B.H a ω) z - γ * u) := by
    filter_upwards [KPZ.stationaryScale_heightSlice_apply_ae B t,
      KPZ.stationaryScale_heightSlice_apply_ae B s] with ω ht hs
    rw [ht x, hs x, Pi.smul_apply, smul_eq_mul, ha]
    change (_ - _ - γ * (B.T * t)) / A - (_ - _ - γ * (B.T * s)) / A =
      A⁻¹ * (_ - _ - γ * (B.T * (t - s)))
    ring
  refine ⟨(memLp_congr_ae h_scaled).mpr (hLp.const_smul A⁻¹), ?_⟩
  rw [eLpNorm_congr_ae h_scaled, eLpNorm_const_smul, Real.enorm_eq_ofReal_abs,
    abs_of_nonneg (inv_nonneg.mpr (size_pos B _).le)]
  exact (mul_le_mul_right hnorm _).trans_eq (by
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (size_pos B _).le), div_eq_mul_inv, mul_comm])

end KPZ.LimitHeights
