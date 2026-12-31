module

public import SigmaModel.Defs.JoinCont.Annulus
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! # `JoinContCompressCollar`: the radially compressed field (P2:L4207–4219)
A ramp `f` of the logarithmic radius, equal to the identity away from the band, moves the
point `x` to the point with the same angle and logarithmic radius `ρ + f (log ‖x‖ - ρ)`.
This file proves that the field composed with this move is regular, and that a family of
ramps gives a homotopy (`JoinContHomotopy` without its energy cap).
-/

@[expose] public section

open Set Filter Topology

namespace SigmaModel

namespace JoinContCompressCollar

/-- What the construction uses of one radial ramp. -/
structure Ramp (s : ℝ) (f : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ 2 f
  fixes : ∀ u, 7 / 2 * s ≤ |u| → f u = u
  slope : ∀ u, 0 ≤ deriv f u ∧ deriv f u ≤ 3

theorem Ramp.id {s : ℝ} : Ramp s (fun u => u) :=
  ⟨contDiff_id, fun _ _ => rfl, fun u => by simp⟩

theorem Ramp.mem_Icc {s : ℝ} {f : ℝ → ℝ} (hf : Ramp s f) (hs : 0 < s) {y : ℝ}
    (hy : y ∈ Icc (-(4 * s)) (4 * s)) : f y ∈ Icc (-(4 * s)) (4 * s) := by
  have hm : Monotone f := monotone_of_deriv_nonneg
    (hf.smooth.differentiable (by norm_num)) fun u => (hf.slope u).1
  have h1 : f (-(4 * s)) = -(4 * s) :=
    hf.fixes _ (by rw [abs_neg, abs_of_pos (by linarith)]; linarith)
  have h2 : f (4 * s) = 4 * s := hf.fixes _ (by rw [abs_of_pos (by linarith)]; linarith)
  exact ⟨h1 ▸ hm hy.1, h2 ▸ hm hy.2⟩

/-- The logarithmic radius measured from `ρ`. -/
noncomputable def logRadius (ρ : ℝ) (x : E2) : ℝ := Real.log ‖x‖ - ρ

/-- The radial factor. The first branch only serves the neighbourhood of the origin. -/
noncomputable def scale (ρ s : ℝ) (f : ℝ → ℝ) (x : E2) : ℝ :=
  if ‖x‖ ≤ Real.exp (ρ - 4 * s) then 1
  else Real.exp (f (logRadius ρ x) - logRadius ρ x)

/-- The radial move of the plane. -/
noncomputable def move (ρ s : ℝ) (f : ℝ → ℝ) (x : E2) : E2 := scale ρ s f x • x

theorem norm_polar (ρ θ : ℝ) : ‖joinPolar ρ θ‖ = Real.exp ρ := by
  simp [joinPolar, norm_smul, EuclideanSpace.norm_eq]

theorem scale_outer {ρ s : ℝ} {f : ℝ → ℝ} {x : E2} (hx : Real.exp (ρ - 4 * s) < ‖x‖) :
    scale ρ s f x = Real.exp (f (logRadius ρ x) - logRadius ρ x) :=
  ite_eq_right (not_le.2 hx)

theorem lt_logRadius {ρ a : ℝ} {x : E2} (hx : Real.exp (ρ + a) < ‖x‖) : a < logRadius ρ x := by
  have := Real.log_lt_log (Real.exp_pos _) hx
  rw [Real.log_exp] at this
  unfold logRadius
  linarith

theorem logRadius_lt {ρ a : ℝ} {x : E2} (h0 : 0 < ‖x‖) (hx : ‖x‖ < Real.exp (ρ + a)) :
    logRadius ρ x < a := by
  have := Real.log_lt_log h0 hx
  rw [Real.log_exp] at this
  unfold logRadius
  linarith

theorem scale_inner {ρ s : ℝ} {f : ℝ → ℝ} (hs : 0 < s) (hf : Ramp s f) {x : E2}
    (hx : ‖x‖ < Real.exp (ρ - 7 / 2 * s)) : scale ρ s f x = 1 := by
  by_cases h : ‖x‖ ≤ Real.exp (ρ - 4 * s)
  · exact ite_eq_left h
  have h' := not_le.1 h
  have h1 : logRadius ρ x < -(7 / 2 * s) :=
    logRadius_lt ((Real.exp_pos _).trans h') (by rwa [← sub_eq_add_neg])
  rw [scale_outer h', hf.fixes, sub_self, Real.exp_zero]
  rw [abs_of_neg (by linarith)]
  linarith

theorem move_outside {ρ s : ℝ} {f : ℝ → ℝ} (hs : 0 < s) (hf : Ramp s f) {x : E2}
    (hx : x ∉ joinContBand ρ s) : move ρ s f x = x := by
  have h : scale ρ s f x = 1 := by
    by_cases h : ‖x‖ ≤ Real.exp (ρ - 4 * s)
    · exact ite_eq_left h
    have h' := not_le.1 h
    have h1 : Real.exp (ρ + 4 * s) ≤ ‖x‖ := not_lt.1 fun h2 => hx ⟨h', h2⟩
    have h2 : 7 / 2 * s < logRadius ρ x :=
      lt_logRadius ((Real.exp_lt_exp.2 (by linarith)).trans_le h1)
    rw [scale_outer h', hf.fixes, sub_self, Real.exp_zero]
    rw [abs_of_pos (by linarith)]
    linarith
  rw [move, h, one_smul]

/-- In polar coordinates the move acts on the logarithmic radius only. -/
theorem move_polar {ρ s : ℝ} {f : ℝ → ℝ} (hs : 0 < s) (hf : Ramp s f) (u θ : ℝ) :
    move ρ s f (joinPolar u θ) = joinPolar (ρ + f (u - ρ)) θ := by
  by_cases h : Real.exp u ≤ Real.exp (ρ - 4 * s)
  · have h' := Real.exp_le_exp.1 h
    have e : f (u - ρ) = u - ρ := hf.fixes _ (by rw [abs_of_nonpos (by linarith)]; linarith)
    rw [move, scale, ite_eq_left (by rwa [norm_polar]), one_smul, e, add_sub_cancel]
  · have e : logRadius ρ (joinPolar u θ) = u - ρ := by
      rw [logRadius, norm_polar, Real.log_exp]
    rw [move, scale_outer (by rw [norm_polar]; exact not_le.1 h), e]
    unfold joinPolar
    rw [smul_smul, ← Real.exp_add]
    congr 2
    ring

/-- Inside the band the image has the expected norm, at most that of the outer circle. -/
theorem norm_move {ρ s : ℝ} {f : ℝ → ℝ} {x : E2} (hx : x ∈ joinContBand ρ s) :
    ‖move ρ s f x‖ = Real.exp (ρ + f (logRadius ρ x)) := by
  have h0 : 0 < ‖x‖ := (Real.exp_pos _).trans hx.1
  have e : ‖x‖ = Real.exp (ρ + logRadius ρ x) := by
    rw [logRadius, add_sub_cancel, Real.exp_log h0]
  rw [move, norm_smul, scale_outer hx.1, Real.norm_eq_abs, Real.abs_exp]
  conv_lhs => arg 2; rw [e]
  rw [← Real.exp_add]
  congr 1
  ring

theorem logRadius_mem {ρ s : ℝ} {x : E2} (hx : x ∈ joinContBand ρ s) :
    logRadius ρ x ∈ Icc (-(4 * s)) (4 * s) :=
  ⟨(lt_logRadius (by rw [← sub_eq_add_neg]; exact hx.1)).le,
    (logRadius_lt ((Real.exp_pos _).trans hx.1) hx.2).le⟩

theorem image_le {ρ s : ℝ} {f : ℝ → ℝ} (hs : 0 < s) (hf : Ramp s f) {x : E2}
    (hx : x ∈ joinContBand ρ s) : ‖move ρ s f x‖ ≤ Real.exp (ρ + 4 * s) := by
  rw [norm_move hx]
  exact Real.exp_le_exp.2 (by linarith [(hf.mem_Icc hs (logRadius_mem hx)).2])

theorem move_mem_region {R ρ s : ℝ} {f : ℝ → ℝ} (hs : 0 < s) (hf : Ramp s f)
    (hR : Real.exp (ρ + 4 * s) < R) {x : E2} (hx : x ∈ joinContRegion R) :
    move ρ s f x ∈ joinContRegion R := by
  by_cases h : x ∈ joinContBand ρ s
  · have := image_le hs hf h
    rw [joinContRegion, Metric.mem_ball, dist_zero_right]
    linarith
  · rwa [move_outside hs hf h]

theorem contDiffOn_logRadius (ρ s : ℝ) :
    ContDiffOn ℝ 2 (logRadius ρ) {x : E2 | Real.exp (ρ - 4 * s) < ‖x‖} := by
  intro x hx
  have h0 : 0 < ‖x‖ := (Real.exp_pos _).trans hx
  exact (((contDiffAt_norm ℝ (norm_pos_iff.1 h0)).log h0.ne').sub
    contDiffAt_const).contDiffWithinAt

theorem isOpen_outer (ρ s : ℝ) : IsOpen {x : E2 | Real.exp (ρ - 4 * s) < ‖x‖} :=
  isOpen_lt continuous_const continuous_norm

/-- The derivative of the move away from the origin. -/
noncomputable def moveDeriv (ρ : ℝ) (f : ℝ → ℝ) (x : E2) : E2 →L[ℝ] E2 :=
  Real.exp (f (logRadius ρ x) - logRadius ρ x) • ContinuousLinearMap.id ℝ E2 +
    ((Real.exp (f (logRadius ρ x) - logRadius ρ x) * (deriv f (logRadius ρ x) - 1)) •
      fderiv ℝ (logRadius ρ) x).smulRight x

theorem hasFDerivAt_move_outer {ρ s : ℝ} {f : ℝ → ℝ} (hf : Ramp s f) {x : E2}
    (hx : Real.exp (ρ - 4 * s) < ‖x‖) : HasFDerivAt (move ρ s f) (moveDeriv ρ f x) x := by
  have hr : HasFDerivAt (logRadius ρ) (fderiv ℝ (logRadius ρ) x) x :=
    (((contDiffOn_logRadius ρ s).contDiffAt ((isOpen_outer ρ s).mem_nhds hx)).differentiableAt
      (by norm_num)).hasFDerivAt
  have hg : HasDerivAt (fun u => Real.exp (f u - u))
      (Real.exp (f (logRadius ρ x) - logRadius ρ x) * (deriv f (logRadius ρ x) - 1))
      (logRadius ρ x) :=
    (((hf.smooth.differentiable (by norm_num)) _).hasDerivAt.sub (hasDerivAt_id' _)).exp
  have h := (hg.comp_hasFDerivAt x hr).smul (hasFDerivAt_id (𝕜 := ℝ) x)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_outer ρ s).mem_nhds hx] with y hy
  simp [move, scale_outer hy]

theorem move_eventually_inner {ρ s : ℝ} {f : ℝ → ℝ} (hs : 0 < s) (hf : Ramp s f) {x : E2}
    (hx : ‖x‖ < Real.exp (ρ - 7 / 2 * s)) : move ρ s f =ᶠ[𝓝 x] (fun y => y) := by
  filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx] with y hy
  rw [move, scale_inner hs hf hy, one_smul]

theorem outer_of_not_inner {ρ s : ℝ} (hs : 0 < s) {x : E2}
    (hx : ¬‖x‖ < Real.exp (ρ - 7 / 2 * s)) : Real.exp (ρ - 4 * s) < ‖x‖ :=
  (Real.exp_lt_exp.2 (by linarith)).trans_le (not_lt.1 hx)

theorem contDiff_move {ρ s : ℝ} {f : ℝ → ℝ} (hs : 0 < s) (hf : Ramp s f) :
    ContDiff ℝ 2 (move ρ s f) := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  by_cases hx : ‖x‖ < Real.exp (ρ - 7 / 2 * s)
  · exact contDiffAt_id.congr_of_eventuallyEq (move_eventually_inner hs hf hx)
  have h := (isOpen_outer ρ s).mem_nhds (outer_of_not_inner hs hx)
  have hr := (contDiffOn_logRadius ρ s).contDiffAt h
  have hg : ContDiffAt ℝ 2
      (fun y => Real.exp (f (logRadius ρ y) - logRadius ρ y) • y) x :=
    (((hf.smooth.contDiffAt.comp x hr).sub hr).exp).smul contDiffAt_id
  refine hg.congr_of_eventuallyEq ?_
  filter_upwards [h] with y hy
  rw [move, scale_outer hy]

theorem regular_comp {R ρ s : ℝ} {f : ℝ → ℝ} (hs : 0 < s) (hf : Ramp s f)
    (hR : Real.exp (ρ + 4 * s) < R) {v : JoinContField} (hv : JoinContRegular R v) :
    JoinContRegular R (fun x => v (move ρ s f x)) :=
  ⟨hv.1.comp (contDiff_move hs hf).contDiffOn fun _ hx => move_mem_region hs hf hR hx,
    fun _ hx => hv.2 _ (move_mem_region hs hf hR hx)⟩

/-- A family of ramps with a continuous slope and a finite time speed. -/
structure Family (s : ℝ) (φ : ℝ → ℝ → ℝ) : Prop where
  ramp : ∀ t ∈ Icc (0 : ℝ) 1, Ramp s (φ t)
  deriv_cont : ContinuousOn (fun p : ℝ × ℝ => deriv (φ p.1) p.2) (Icc 0 1 ×ˢ univ)
  speed : ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, ∀ u,
    |φ t u - φ t' u| ≤ 8 * s * |t - t'|

theorem Family.cont {s : ℝ} {φ : ℝ → ℝ → ℝ} (hφ : Family s φ) (hs : 0 < s) :
    ContinuousOn (fun p : ℝ × ℝ => φ p.1 p.2) (Icc 0 1 ×ˢ univ) := by
  refine continuousOn_prod_of_continuousOn_lipschitzOnWith (fun p : ℝ × ℝ => φ p.1 p.2)
    (Real.toNNReal (8 * s)) (fun t ht => (hφ.ramp t ht).smooth.continuous.continuousOn)
    fun u _ => LipschitzOnWith.of_dist_le_mul fun t ht t' ht' => ?_
  rw [Real.coe_toNNReal _ (by linarith), Real.dist_eq, Real.dist_eq]
  exact hφ.speed t ht t' ht' u

/-- Continuity in time and place from the two descriptions of the move. -/
theorem continuousOn_glue {X : Type*} [TopologicalSpace X] {ρ s : ℝ} (hs : 0 < s)
    {F G H : ℝ × E2 → X}
    (hG : ContinuousOn G (Icc 0 1 ×ˢ {x | Real.exp (ρ - 4 * s) < ‖x‖}))
    (hH : Continuous H)
    (eG : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : E2, Real.exp (ρ - 4 * s) < ‖x‖ → F (t, x) = G (t, x))
    (eH : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : E2, ‖x‖ < Real.exp (ρ - 7 / 2 * s) →
      F (t, x) = H (t, x)) :
    ContinuousOn F (Icc 0 1 ×ˢ univ) := by
  rintro ⟨t, x⟩ ⟨ht, -⟩
  by_cases hx : ‖x‖ < Real.exp (ρ - 7 / 2 * s)
  · refine hH.continuousWithinAt.congr_of_eventuallyEq ?_ (eH t ht x hx)
    have hU : IsOpen {p : ℝ × E2 | ‖p.2‖ < Real.exp (ρ - 7 / 2 * s)} :=
      isOpen_lt continuous_snd.norm continuous_const
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hx)]
      with p hp hp'
    exact eH p.1 hp.1 p.2 hp'
  have h := outer_of_not_inner hs hx
  have hU : IsOpen {p : ℝ × E2 | Real.exp (ρ - 4 * s) < ‖p.2‖} :=
    isOpen_lt continuous_const continuous_snd.norm
  have hm : Icc (0 : ℝ) 1 ×ˢ {x : E2 | Real.exp (ρ - 4 * s) < ‖x‖} ∈
      𝓝[Icc (0 : ℝ) 1 ×ˢ univ] (t, x) := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hU.mem_nhds h)]
      with p hp hp'
    exact ⟨hp.1, hp'⟩
  refine ((hG (t, x) ⟨ht, h⟩).mono_of_mem_nhdsWithin hm).congr_of_eventuallyEq ?_ (eG t ht x h)
  filter_upwards [hm] with p hp
  exact eG p.1 hp.1 p.2 hp.2

theorem continuousOn_logRadius (ρ s : ℝ) :
    ContinuousOn (fun p : ℝ × E2 => logRadius ρ p.2)
      (Icc 0 1 ×ˢ {x | Real.exp (ρ - 4 * s) < ‖x‖}) :=
  (contDiffOn_logRadius ρ s).continuousOn.comp continuousOn_snd fun _ hp => hp.2

theorem continuousOn_factor {ρ s : ℝ} {φ : ℝ → ℝ → ℝ} (hφ : Family s φ) (hs : 0 < s) :
    ContinuousOn (fun p : ℝ × E2 =>
      Real.exp (φ p.1 (logRadius ρ p.2) - logRadius ρ p.2))
      (Icc 0 1 ×ˢ {x | Real.exp (ρ - 4 * s) < ‖x‖}) := by
  have hr := continuousOn_logRadius ρ s
  exact (((hφ.cont hs).comp (continuousOn_fst.prodMk hr)
    fun _ hp => ⟨hp.1, mem_univ _⟩).sub hr).rexp

theorem continuousOn_move {ρ s : ℝ} {φ : ℝ → ℝ → ℝ} (hφ : Family s φ) (hs : 0 < s) :
    ContinuousOn (fun p : ℝ × E2 => move ρ s (φ p.1) p.2) (Icc 0 1 ×ˢ univ) := by
  refine continuousOn_glue (ρ := ρ) (H := Prod.snd) hs
    ((continuousOn_factor (ρ := ρ) hφ hs).smul continuousOn_snd) continuous_snd
    (fun t _ x hx => ?_) (fun t ht x hx => ?_)
  · simp only [move, scale_outer hx]
    rfl
  · simp only [move, scale_inner hs (hφ.ramp t ht) hx, one_smul]

theorem continuousOn_fderiv_move {ρ s : ℝ} {φ : ℝ → ℝ → ℝ} (hφ : Family s φ) (hs : 0 < s) :
    ContinuousOn (fun p : ℝ × E2 => fderiv ℝ (move ρ s (φ p.1)) p.2) (Icc 0 1 ×ˢ univ) := by
  have hr := continuousOn_logRadius ρ s
  have he := continuousOn_factor (ρ := ρ) hφ hs
  have hd : ContinuousOn (fun p : ℝ × E2 => deriv (φ p.1) (logRadius ρ p.2))
      (Icc 0 1 ×ˢ {x | Real.exp (ρ - 4 * s) < ‖x‖}) :=
    hφ.deriv_cont.comp (continuousOn_fst.prodMk hr) fun _ hp => ⟨hp.1, mem_univ _⟩
  have hD : ContinuousOn (fun p : ℝ × E2 => fderiv ℝ (logRadius ρ) p.2)
      (Icc 0 1 ×ˢ {x | Real.exp (ρ - 4 * s) < ‖x‖}) :=
    ((contDiffOn_logRadius ρ s).continuousOn_fderiv_of_isOpen (isOpen_outer ρ s)
      (by norm_num)).comp continuousOn_snd fun _ hp => hp.2
  have hsm := ((ContinuousLinearMap.smulRightL ℝ E2 E2).continuous.comp_continuousOn
    ((he.mul (hd.sub (continuousOn_const (c := (1 : ℝ))))).smul hD)).clm_apply
      (continuousOn_snd (s := Icc (0 : ℝ) 1 ×ˢ {x : E2 | Real.exp (ρ - 4 * s) < ‖x‖}))
  refine continuousOn_glue (ρ := ρ) (H := fun _ => ContinuousLinearMap.id ℝ E2)
    (G := fun p => moveDeriv ρ (φ p.1) p.2) hs
    ((he.smul continuousOn_const).add hsm) continuous_const
    (fun t ht x hx => ?_) (fun t ht x hx => ?_)
  · exact (hasFDerivAt_move_outer (hφ.ramp t ht) hx).fderiv
  · exact (move_eventually_inner hs (hφ.ramp t ht) hx).fderiv_eq.trans fderiv_fun_id

theorem abs_exp_sub_exp_le {a b c : ℝ} (ha : a ≤ c) (hb : b ≤ c) :
    |Real.exp a - Real.exp b| ≤ Real.exp c * |a - b| := by
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (s := Iic c) (f := Real.exp)
    (C := Real.exp c) (fun _ _ => Real.differentiableAt_exp) (fun x hx => by
      rw [Real.deriv_exp, Real.norm_eq_abs, Real.abs_exp]
      exact Real.exp_le_exp.2 hx) (convex_Iic c) hb ha
  simpa only [Real.norm_eq_abs] using h

/-- The composed fields form a homotopy, once the energy cap is known. -/
theorem homotopy {R ρ s H : ℝ} {φ : ℝ → ℝ → ℝ} (hφ : Family s φ) (hs : 0 < s)
    (hR : Real.exp (ρ + 4 * s) < R) {v : JoinContField} (hv : JoinContRegular R v)
    (h0 : ∀ u, φ 0 u = u)
    (hH : ∀ t ∈ Icc (0 : ℝ) 1,
      joinContEnergy (fun x => v (move ρ s (φ t) x)) (joinContDisk R) ≤ H) :
    JoinContHomotopy R (joinContBand ρ s) H v (fun x => v (move ρ s (φ 1) x))
      (fun t x => v (move ρ s (φ t) x)) := by
  have mm : MapsTo (fun p : ℝ × E2 => move ρ s (φ p.1) p.2)
      (Icc 0 1 ×ˢ joinContRegion R) (joinContRegion R) := fun p hp =>
    move_mem_region hs (hφ.ramp p.1 hp.1) hR hp.2
  have sub : Icc (0 : ℝ) 1 ×ˢ joinContRegion R ⊆ Icc (0 : ℝ) 1 ×ˢ univ :=
    prod_mono Subset.rfl (subset_univ _)
  have cm := (continuousOn_move (ρ := ρ) hφ hs).mono sub
  have dv : ContinuousOn (fderiv ℝ v) (joinContRegion R) :=
    hv.1.continuousOn_fderiv_of_isOpen Metric.isOpen_ball (by norm_num)
  refine ⟨?_, rfl, fun t ht => ⟨regular_comp hs (hφ.ramp t ht) hR hv, fun x hx => ?_, hH t ht⟩,
    hv.1.continuousOn.comp cm mm, ?_, ?_⟩
  · funext x
    have e : φ 0 = fun u => u := funext h0
    simp [move, scale, e]
  · simp only [move_outside hs (hφ.ramp t ht) hx]
  · refine ((dv.comp cm mm).clm_comp
      ((continuousOn_fderiv_move (ρ := ρ) hφ hs).mono sub)).congr fun p hp => ?_
    exact fderiv_comp p.2
      ((hv.1.contDiffAt (Metric.isOpen_ball.mem_nhds (mm hp))).differentiableAt (by norm_num))
      ((contDiff_move hs (hφ.ramp p.1 hp.1)).differentiable (by norm_num) p.2)
  have hball : Metric.closedBall (0 : E2) (Real.exp (ρ + 4 * s)) ⊆ joinContRegion R :=
    Metric.closedBall_subset_ball (by linarith)
  obtain ⟨M, hM⟩ :=
    (isCompact_closedBall (0 : E2) (Real.exp (ρ + 4 * s))).exists_bound_of_continuousOn
      (dv.mono hball)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by simp [(Real.exp_pos _).le]))
  refine ⟨M * (Real.exp (ρ + 4 * s) * (8 * s)), by positivity, fun a ha b hb x _ => ?_⟩
  by_cases hx : x ∈ joinContBand ρ s
  swap
  · simp only [move_outside hs (hφ.ramp a ha) hx, move_outside hs (hφ.ramp b hb) hx, sub_self,
      norm_zero]
    positivity
  have mem : ∀ t ∈ Icc (0 : ℝ) 1,
      move ρ s (φ t) x ∈ Metric.closedBall (0 : E2) (Real.exp (ρ + 4 * s)) := fun t ht => by
    simpa using image_le hs (hφ.ramp t ht) hx
  have lip := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := v)
    (s := Metric.closedBall (0 : E2) (Real.exp (ρ + 4 * s))) (C := M)
    (fun y hy => (hv.1.contDiffAt (Metric.isOpen_ball.mem_nhds (hball hy))).differentiableAt
      (by norm_num)) hM (convex_closedBall _ _) (mem b hb) (mem a ha)
  refine lip.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hM0
  have h0x : 0 < ‖x‖ := (Real.exp_pos _).trans hx.1
  have same : ‖move ρ s (φ a) x - move ρ s (φ b) x‖ =
      |‖move ρ s (φ a) x‖ - ‖move ρ s (φ b) x‖| := by
    simp only [move, ← sub_smul, norm_smul, Real.norm_eq_abs]
    rw [scale_outer hx.1, scale_outer hx.1, Real.abs_exp, Real.abs_exp, ← sub_mul, abs_mul,
      abs_of_pos h0x]
  rw [same, norm_move hx, norm_move hx]
  have top : ∀ t ∈ Icc (0 : ℝ) 1, ρ + φ t (logRadius ρ x) ≤ ρ + 4 * s := fun t ht => by
    linarith [((hφ.ramp t ht).mem_Icc hs (logRadius_mem hx)).2]
  refine (abs_exp_sub_exp_le (top a ha) (top b hb)).trans ?_
  rw [add_sub_add_left_eq_sub, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hφ.speed a ha b hb _) (Real.exp_pos _).le

end JoinContCompressCollar

end SigmaModel
