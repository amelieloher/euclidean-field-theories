module

public import KPZ.Statements.Sec11.Limit
import KPZ.Proofs.Foundations.StationaryShift
import KPZ.Proofs.Foundations.StationaryShift.Geometry
import KPZ.Proofs.Foundations.Law.Mass
import KPZ.Proofs.Foundations.TwoEnded.Convex
import KPZ.Proofs.Foundations.Flow.Stationary.Transport
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Calculus
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Measurable
import KPZ.Proofs.Sec09a.PrescribedEnds.Shear
import KPZ.Proofs.Sec11.Kernels.Scale
import KPZ.Proofs.Sec11.LimitIndependence.HeightMeasurability
import KPZ.Proofs.Sec11.LimitIndependence.KernelSlice
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean

/-! The joint prelimit translation law in Step 4 of the proof of Theorem 11.1,
using noise increments and the smoothed height at the translated origin as the anchor. -/

public noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace KPZ.LimitInvariance

open Foundations

private abbrev active (s t : ℝ) : Set ℝ := Icc (s + 1) (t - 1) ∩ Icc s t

private theorem active_finite (s t : ℝ) : volume (active s t) < ⊤ :=
  (measure_mono inter_subset_left).trans_lt (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)

private def readHeight {Cw : ℝ} (B : KernelScale Cw) (η : Mollifier)
    (s t : ℝ) (x y : Plane) (c : NoiseSpace B.side → ℝ) : ℝ :=
  Real.log (Law.massFun η B.d B.v B.side (active s t) s t x y
    (fun n => c (Law.dense B.side n))).toReal

private theorem measurable_readHeight {Cw : ℝ} (B : KernelScale Cw) (η : Mollifier)
    (s t : ℝ) (x y : Plane) : Measurable (readHeight B η s t x y) :=
  Real.measurable_log.comp (ENNReal.measurable_toReal.comp
    ((Law.measurable_massFun η B.window.d_pos B.window.v_pos.le
      ((ENNReal.ofReal_pos.2 B.window.d_pos).trans_le (KernelEstimates.cutoff_le_side B))
      (measurableSet_Icc.inter measurableSet_Icc) (active_finite s t) s t x y).comp
      (measurable_pi_iff.2 fun _ => measurable_pi_apply _)))

private theorem ae_readHeight {Cw : ℝ} (B : KernelScale Cw) (η : Mollifier)
    {ξ : NoiseSpace B.side → B.Ω → ℝ} (hξ : IsWhiteNoise B.side ξ B.P)
    (s t : ℝ) (hst : s + 2 ≤ t) (x y : Plane) :
    ∀ᵐ ω ∂B.P, twoEndedHeight η B.d B.v ξ s t x y ω =
      readHeight B η s t x y (fun f => ξ f ω) := by
  have hd := B.window.d_pos
  have hv := B.window.v_pos.le
  have hdl := KernelEstimates.cutoff_le_side B
  have h1 := Law.ae_mass_eq_massFun η hd hv ((ENNReal.ofReal_pos.2 hd).trans_le hdl)
    (J := active s t) (measurableSet_Icc.inter measurableSet_Icc) (active_finite s t) s t x y hξ
  have h2 := (twoEndedConvex η B.d B.v B.side hd hv hdl B.Ω B.P ξ hξ s t hst).1
  filter_upwards [h1, h2] with ω hω hω'
  have hm : twoEndedMass η B.d B.v ξ s t x y ω = ∫⁻ X, ENNReal.ofReal
      (weight η B.d B.v ξ (active s t) X ω) ∂bridge s t x y := by
    rw [twoEndedMass, mass, Kernel.const_apply, lintegral_dirac]
  unfold readHeight
  rw [← hω, ← hm, hω' x y, ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_exp]

private theorem rawShift {Cw : ℝ} {η : Mollifier} (B : StationaryScale η Cw)
    (a : ℝ) (b : Plane) (k m : ℕ) (s t : Fin k → ℝ) (x y : Fin k → Plane)
    (u : Fin m → ℝ) (z : Fin m → Plane) (hst : ∀ i, s i + 2 ≤ t i) :
    B.P.map (fun ω =>
      ((fun i => twoEndedHeight η B.d B.v B.ξ (s i + a) (t i + a) (x i + b) (y i + b) ω),
      fun j => smoothedHeight 1 (B.H (u j + a) ω) (z j + b) - smoothedHeight 1 (B.H a ω) b)) =
    B.P.map (fun ω =>
      ((fun i => twoEndedHeight η B.d B.v B.ξ (s i) (t i) (x i) (y i) ω),
      fun j => smoothedHeight 1 (B.H (u j) ω) (z j) - smoothedHeight 1 (B.H 0 ω) 0)) := by
  have hdl := KernelEstimates.cutoff_le_side B.toKernelScale
  have hl := (ENNReal.ofReal_pos.2 B.window.d_pos).trans_le hdl
  let ζ := mapNoise (l' := B.side) (spaceTimeShift B.side (-a) (fun _ => -b)) 1 B.ξ
  have hζ := StationaryShift.shifted_regular hl B.white (-a) (-b)
  have he := stationaryShift η B.Ω B.P B.side B.ξ B.white B.d B.v B.window.d_pos
    B.window.v_pos.le hdl B.side_lt B.μ B.stationaryMeasure B.H B.stationary B.heightLaw
    a b 0 m Fin.elim0 u (fun _ => 1) z (fun _ => zero_lt_one)
  let read (p : (Fin 0 → Height) × (Fin m → ℝ) × (NoiseSpace B.side → ℝ)) :
      (Fin k → ℝ) × (Fin m → ℝ) :=
    (fun i => readHeight B.toKernelScale η (s i) (t i) (x i) (y i) p.2.2, p.2.1)
  have hread : Measurable read :=
    (measurable_pi_iff.2 fun i => (measurable_readHeight B.toKernelScale η _ _ _ _).comp
      (measurable_snd.comp measurable_snd)).prodMk (measurable_fst.comp measurable_snd)
  have hm (r : ℝ) (p : Plane) : Measurable fun ω => smoothedHeight 1 (B.H r ω) p :=
    maximiserMeasurable.1.comp
      ((measurable_const.prodMk (B.stationary.measurable r)).prodMk measurable_const)
  have hjoint (χ : NoiseSpace B.side → B.Ω → ℝ) (hχ : IsWhiteNoise B.side χ B.P)
      (a' : ℝ) (b' : Plane) : Measurable (fun ω =>
        ((fun i : Fin 0 => (center B.side (B.H (Fin.elim0 i + a') ω)).comp
          ⟨fun p => p + b', by fun_prop⟩),
        (fun j => smoothedHeight 1 (B.H (u j + a') ω) (z j + b') -
          smoothedHeight 1 (B.H a' ω) b'), fun f => χ f ω)) :=
    (measurable_pi_iff.2 fun i => i.elim0).prodMk
      ((measurable_pi_iff.2 fun _ => (hm _ _).sub (hm _ _)).prodMk
        (measurable_pi_iff.2 fun _ => hχ.measurable_uncurry.of_uncurry_left))
  have hmRight : Measurable (fun ω =>
      ((fun i : Fin 0 => center B.side (B.H (Fin.elim0 i) ω)),
        (fun j => smoothedHeight 1 (B.H (u j) ω) (z j) - smoothedHeight 1 (B.H 0 ω) 0),
        fun f : NoiseSpace B.side => B.ξ f ω)) :=
    (measurable_pi_iff.2 fun i => i.elim0).prodMk
      ((measurable_pi_iff.2 fun _ => (hm _ _).sub (hm _ _)).prodMk
        (measurable_pi_iff.2 fun _ => B.white.measurable_uncurry.of_uncurry_left))
  have hr := congrArg (Measure.map read) he
  rw [Measure.map_map hread (hjoint ζ hζ.toIsWhiteNoise a b),
    Measure.map_map hread hmRight] at hr
  have hshift (i : Fin k) (ω : B.Ω) :
      twoEndedHeight η B.d B.v ζ (s i) (t i) (x i) (y i) ω =
        twoEndedHeight η B.d B.v B.ξ (s i + a) (t i + a) (x i + b) (y i + b) ω := by
    have hs := PrescribedEnds.shifted_height (η := η) B.window.d_pos B.window.v_pos.le hl
      B.white.toIsWhiteNoise (-b) 0 (-a) (s i + a) (t i + a)
      (by linarith [hst i]) (x i + b) (y i + b) ω
    simpa only [PrescribedEnds.affineShear, ContinuousMap.coe_mk, smul_zero, add_zero,
      add_neg_cancel_right, ζ] using hs
  have hleft := ae_all_iff.2 fun i => ae_readHeight B.toKernelScale η hζ.toIsWhiteNoise
    (s i) (t i) (hst i) (x i) (y i)
  have hright := ae_all_iff.2 fun i => ae_readHeight B.toKernelScale η B.white.toIsWhiteNoise
    (s i) (t i) (hst i) (x i) (y i)
  refine Eq.trans (Measure.map_congr ?_) (hr.trans (Measure.map_congr ?_))
  · filter_upwards [hleft] with ω hω
    exact Prod.ext (funext fun i => (hshift i ω).symm.trans (hω i)) rfl
  · filter_upwards [hright] with ω hω
    exact Prod.ext (funext fun i => (hω i).symm) rfl

private theorem height_eval {Cw : ℝ} {η : Mollifier} (B : StationaryScale η Cw) (t : ℝ) :
    ∀ᵐ ω ∂B.P, ∀ x, B.heightSlice t ω x =
      (smoothedHeight 1 (B.H (B.T * t) ω) (B.radius η • x) -
        smoothedHeight 1 (B.H 0 ω) 0 -
        velocity η B.d B.v B.Pp B.ξp * (B.T * t)) / B.size η B.T := by
  have hl := (ENNReal.ofReal_pos.2 B.window.d_pos).trans_le
    (KernelEstimates.cutoff_le_side B.toKernelScale)
  have hp := StationaryProof.flow_periodic_of_center_law hl B.side_lt
    B.stationaryMeasure (B.stationary.measurable (B.T * t)) (B.heightLaw _)
  filter_upwards [hp] with ω hω
  have hb := KPZ.Foundations.Tools.bounded_of_periodic hl B.side_lt (h := _) hω
  have hs := (smoothedHeightCalculus _ hb 1 zero_lt_one).2.1.continuous
  have hc : Continuous fun x : Plane => smoothedHeight 1 (B.H (B.T * t) ω) (B.radius η • x) :=
    hs.comp (show Continuous (fun x : Plane => B.radius η • x) by fun_prop)
  exact congrFun (toHeight_of_continuous ((hc.sub continuous_const).sub continuous_const
    |>.div_const _))

/-- The joint law of kernel and reanchored height evaluations is translation invariant. -/
theorem prelimitShift {Cw : ℝ} {η : Mollifier} (B : StationaryScale η Cw)
    (a : ℝ) (b : Plane) (k m : ℕ) (st : Fin k → OrderedTimes) (x y : Fin k → Plane)
    (u : Fin m → ℝ) (z : Fin m → Plane)
    (hst : ∀ i, 2 ≤ B.T * ((st i).1.2 - (st i).1.1)) :
    B.P.map (fun ω =>
      ((fun i => B.toKernelScale.continuousSlice η
        ⟨((st i).1.1 + a, (st i).1.2 + a), add_lt_add_left (st i).2 a⟩ ω (x i + b, y i + b)),
      fun j => B.heightSlice (u j + a) ω (z j + b) - B.heightSlice a ω b)) =
    B.P.map (fun ω =>
      ((fun i => B.toKernelScale.continuousSlice η (st i) ω (x i, y i)),
      fun j => B.heightSlice (u j) ω (z j))) := by
  let s (i : Fin k) := B.T * (st i).1.1
  let t (i : Fin k) := B.T * (st i).1.2
  let d (i : Fin k) := B.T * ((st i).1.2 - (st i).1.1)
  let γ := velocity η B.d B.v B.Pp B.ξp
  let A := B.size η B.T
  let r := B.radius η
  let read (v : (Fin k → ℝ) × (Fin m → ℝ)) :=
    ((fun i => (v.1 i + Real.log (heatKernel (d i) (r • y i - r • x i)) - γ * d i) / A),
      fun j => (v.2 j - γ * (B.T * u j)) / A)
  have hr : Measurable read :=
    (measurable_pi_iff.2 fun i => ((((measurable_pi_apply i).comp measurable_fst).add_const
      _).sub_const _).div_const _).prodMk
      (measurable_pi_iff.2 fun j => (((measurable_pi_apply j).comp measurable_snd).sub_const
        _).div_const _)
  have hst' (i : Fin k) : s i + 2 ≤ t i := by
    have hi := hst i
    rw [mul_sub] at hi
    dsimp only [s, t]
    linarith only [hi]
  let X (ω : B.Ω) :=
    ((fun i => twoEndedHeight η B.d B.v B.ξ (s i + B.T * a) (t i + B.T * a)
      (r • x i + r • b) (r • y i + r • b) ω),
    fun j => smoothedHeight 1 (B.H (B.T * u j + B.T * a) ω) (r • z j + r • b) -
      smoothedHeight 1 (B.H (B.T * a) ω) (r • b))
  let Y (ω : B.Ω) :=
    ((fun i => twoEndedHeight η B.d B.v B.ξ (s i) (t i) (r • x i) (r • y i) ω),
    fun j => smoothedHeight 1 (B.H (B.T * u j) ω) (r • z j) -
      smoothedHeight 1 (B.H 0 ω) 0)
  have hX : Measurable X := by
    apply Measurable.prodMk
    · apply measurable_pi_iff.2
      intro i
      exact (twoEndedConvex η B.d B.v B.side B.window.d_pos B.window.v_pos.le
        (KernelEstimates.cutoff_le_side B.toKernelScale) B.Ω B.P B.ξ B.white.toIsWhiteNoise
        _ _ (by linarith only [hst' i])).2.1 _ _
    · have hm (t : ℝ) (x : Plane) : Measurable (fun ω => smoothedHeight 1 (B.H t ω) x) :=
        maximiserMeasurable.1.comp
          ((measurable_const.prodMk (B.stationary.measurable t)).prodMk measurable_const)
      exact measurable_pi_iff.2 fun _ => (hm _ _).sub (hm _ _)
  have hY : Measurable Y := by
    apply Measurable.prodMk
    · exact measurable_pi_iff.2 fun i =>
        (twoEndedConvex η B.d B.v B.side B.window.d_pos B.window.v_pos.le
          (KernelEstimates.cutoff_le_side B.toKernelScale) B.Ω B.P B.ξ B.white.toIsWhiteNoise
          _ _ (hst' i)).2.1 _ _
    · have hm (t : ℝ) (x : Plane) : Measurable (fun ω => smoothedHeight 1 (B.H t ω) x) :=
        maximiserMeasurable.1.comp
          ((measurable_const.prodMk (B.stationary.measurable t)).prodMk measurable_const)
      exact measurable_pi_iff.2 fun _ => (hm _ _).sub (hm _ _)
  have he : B.P.map X = B.P.map Y :=
    rawShift B (B.T * a) (r • b) k m s t (fun i => r • x i) (fun i => r • y i)
      (fun j => B.T * u j) (fun j => r • z j) hst'
  have he' := congrArg (Measure.map read) he
  rw [Measure.map_map hr hX, Measure.map_map hr hY] at he'
  have hU := ae_all_iff.2 fun j => height_eval B (u j + a)
  have hV := ae_all_iff.2 fun j => height_eval B (u j)
  refine Eq.trans (Measure.map_congr ?_) (he'.trans (Measure.map_congr ?_))
  · filter_upwards [hU, height_eval B a] with ω hω ha
    apply Prod.ext
    · funext i
      let sti : OrderedTimes := ⟨((st i).1.1 + a, (st i).1.2 + a), add_lt_add_left (st i).2 a⟩
      have hi : 2 ≤ B.T * (sti.1.2 - sti.1.1) := by
        simpa only [sti, add_sub_add_right_eq_sub] using hst i
      dsimp only
      rw [fixedTimes_continuousSlice_apply B.toKernelScale sti hi]
      simp only [KernelScale.landscape, freeHeight, Function.comp_apply, read, X, s, t, d,
        γ, A, r, sti, mul_add, smul_add, add_sub_add_right_eq_sub, mul_sub]
    · funext j
      dsimp only
      rw [hω j, ha]
      simp only [Function.comp_apply, read, X, γ, A, r, mul_add, smul_add]
      rw [← sub_div]
      congr 1
      ring
  · filter_upwards [hV] with ω hω
    apply Prod.ext
    · funext i
      dsimp only
      rw [fixedTimes_continuousSlice_apply B.toKernelScale (st i) (hst i)]
      simp only [KernelScale.landscape, freeHeight, Function.comp_apply, read, Y, s, t, d,
        γ, A, r, mul_sub]
    · funext j
      dsimp only
      rw [hω j]
      rfl

end KPZ.LimitInvariance
