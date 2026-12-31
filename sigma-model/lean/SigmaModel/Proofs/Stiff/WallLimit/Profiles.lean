module

public import SigmaModel.Defs.Stiff.Potential
public import SigmaModel.Proofs.Compact.Profiles.Growth
public import SigmaModel.Proofs.Tools.Jet.Composition
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.Deriv.ZPow
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# ConditionalWallLimit: the wall, penalty and radial profiles (P2:L2465–2497)

The wall and the penalty are second primitives `prim h s = ∫₀ˢ (s-r) h(r) dr`. The factors
`exp (-wallApprox m)` and all their derivatives through order eight converge uniformly to the
smooth factor `wallLim`, which vanishes beyond the wall (P2:L2540, L2564).
-/

public section

open MeasureTheory Set Filter SigmaModel.Compact SigmaModel.Stiff SigmaModel.LiftFlatScore
open scoped Topology

namespace SigmaModel.ConditionalWallLimit

noncomputable section

/-! ## Second primitives -/

/-- The second primitive with a double zero at the origin. -/
@[expose] def prim (h : ℝ → ℝ) (s : ℝ) : ℝ := ∫ r in (0 : ℝ)..s, (s - r) * h r

theorem prim_hasDerivAt {h : ℝ → ℝ} (hc : Continuous h) (s : ℝ) :
    HasDerivAt (prim h) (∫ r in (0 : ℝ)..s, h r) s := by
  have h2 : Continuous fun r => r * h r := continuous_id.mul hc
  have he : prim h = fun s => s * (∫ r in (0 : ℝ)..s, h r) - ∫ r in (0 : ℝ)..s, r * h r := by
    funext t
    unfold prim
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
      ((hc.intervalIntegrable _ _).const_mul t) (h2.intervalIntegrable _ _)]
    simp only [sub_mul]
  rw [he]
  have d1 := (hc.integral_hasStrictDerivAt 0 s).hasDerivAt
  have d2 := (h2.integral_hasStrictDerivAt 0 s).hasDerivAt
  refine (((hasDerivAt_id s).mul d1).sub d2).congr_deriv ?_
  simp

theorem prim_deriv {h : ℝ → ℝ} (hc : Continuous h) :
    deriv (prim h) = fun s => ∫ r in (0 : ℝ)..s, h r :=
  funext fun s => (prim_hasDerivAt hc s).deriv

theorem prim_deriv2 {h : ℝ → ℝ} (hc : Continuous h) : deriv (deriv (prim h)) = h := by
  rw [prim_deriv hc]
  exact funext fun s => (hc.integral_hasStrictDerivAt 0 s).hasDerivAt.deriv

theorem prim_contDiff {h : ℝ → ℝ} (hs : ContDiff ℝ (⊤ : ℕ∞) h) :
    ContDiff ℝ (⊤ : ℕ∞) (prim h) := by
  have hc := hs.continuous
  refine contDiff_infty_iff_deriv.2 ⟨fun s => (prim_hasDerivAt hc s).differentiableAt, ?_⟩
  refine contDiff_infty_iff_deriv.2 ⟨fun s => ?_, by rwa [prim_deriv2 hc]⟩
  rw [prim_deriv hc]
  exact (hc.integral_hasStrictDerivAt 0 s).hasDerivAt.differentiableAt

theorem prim_nonneg {h : ℝ → ℝ} (h0 : ∀ r, 0 ≤ h r) {s : ℝ} (hs : 0 ≤ s) : 0 ≤ prim h s :=
  intervalIntegral.integral_nonneg hs fun r hr => mul_nonneg (sub_nonneg.2 hr.2) (h0 r)

theorem prim_mono {h : ℝ → ℝ} (hc : Continuous h) (h0 : ∀ r, 0 ≤ h r) {s s' : ℝ}
    (hs : 0 ≤ s) (hss : s ≤ s') : prim h s ≤ prim h s' := by
  have hm : MonotoneOn (prim h) (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun x _ => (prim_hasDerivAt hc x).continuousAt.continuousWithinAt)
      (fun x _ => (prim_hasDerivAt hc x).hasDerivWithinAt) fun x hx => ?_
    rw [interior_Ici] at hx
    exact intervalIntegral.integral_nonneg (le_of_lt hx) fun r _ => h0 r
  exact hm hs (hs.trans hss) hss

/-- A function with a double zero at the origin is the second primitive of its second
derivative. -/
theorem prim_eq {F G H : ℝ → ℝ} {s : ℝ}
    (hF : ∀ t ∈ uIcc 0 s, HasDerivAt F (G t) t)
    (hG : ∀ t ∈ uIcc 0 s, HasDerivAt G (H t) t)
    (hH : ContinuousOn H (uIcc 0 s)) (hF0 : F 0 = 0) (hG0 : G 0 = 0) :
    prim H s = F s := by
  have hd : ∀ t ∈ uIcc 0 s, HasDerivAt (fun u => (s - u) * G u + F u) ((s - t) * H t) t := by
    intro t ht
    refine ((((hasDerivAt_id t).const_sub s).mul (hG t ht)).add (hF t ht)).congr_deriv ?_
    simp only [id_eq]
    ring
  unfold prim
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuousOn_const.sub continuousOn_id).mul hH).intervalIntegrable]
  simp [hF0, hG0]

/-! ## Scalar jets -/

theorem natCast_le_smooth (n : ℕ) : (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
  WithTop.coe_le_coe.2 (le_top : (n : ℕ∞) ≤ ⊤)

theorem jetAt_of_iteratedDeriv {r : ℕ} {f : ℝ → ℝ} {x B : ℝ} (hf : ContDiffAt ℝ r f x)
    (h : ∀ j ≤ r, |iteratedDeriv j f x| ≤ B) : JetAt r f x B :=
  ⟨hf, fun j hj => by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact h j hj⟩

theorem abs_iteratedDeriv_le {r : ℕ} {f : ℝ → ℝ} {x B : ℝ} (h : JetAt r f x B) {j : ℕ}
    (hj : j ≤ r) : |iteratedDeriv j f x| ≤ B := by
  have := h.norm_le j hj
  rwa [norm_iteratedFDeriv_eq_norm_iteratedDeriv] at this

/-- A smooth function which is constant outside a compact interval has bounded jets. -/
theorem jets_bounded_of_const_outside (r : ℕ) {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    {a b c c' : ℝ} (ha : ∀ t < a, f t = c) (hb : ∀ t, b < t → f t = c') :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ t, JetAt r f t B := by
  obtain ⟨B, hB, h⟩ := JetAt.compact (r := r) (isCompact_Icc (a := a - 1) (b := b + 1))
    fun x _ => hf.contDiffAt.of_le (natCast_le_smooth r)
  refine ⟨max B (max ‖c‖ ‖c'‖), le_trans hB (le_max_left _ _), fun t => ?_⟩
  by_cases h1 : t < a
  · have he : f =ᶠ[𝓝 t] fun _ => c := by
      filter_upwards [Iio_mem_nhds h1] with u hu using ha u hu
    exact ((JetAt.const r c t).congr he).mono ((le_max_left _ _).trans (le_max_right _ _))
  by_cases h2 : b < t
  · have he : f =ᶠ[𝓝 t] fun _ => c' := by
      filter_upwards [Ioi_mem_nhds h2] with u hu using hb u hu
    exact ((JetAt.const r c' t).congr he).mono ((le_max_right _ _).trans (le_max_right _ _))
  exact (h t ⟨by linarith [not_lt.1 h1], by linarith [not_lt.1 h2]⟩).mono (le_max_left _ _)

/-- Jets of a second primitive after subtraction of its value at the point. -/
theorem jetAt_prim_sub {r : ℕ} {h : ℝ → ℝ} (hs : ContDiff ℝ (⊤ : ℕ∞) h) {s B : ℝ}
    (hB : 0 ≤ B) (h1 : |∫ t in (0 : ℝ)..s, h t| ≤ B)
    (h2 : ∀ j ≤ r, |iteratedDeriv j h s| ≤ B) :
    JetAt r (fun t => -(prim h t - prim h s)) s B := by
  have hc := hs.continuous
  refine jetAt_of_iteratedDeriv
    (((prim_contDiff hs).sub contDiff_const).neg.contDiffAt.of_le (natCast_le_smooth r))
    fun j hj => ?_
  rw [iteratedDeriv_fun_neg, abs_neg]
  match j, hj with
  | 0, _ => simpa using hB
  | 1, _ =>
    rw [iteratedDeriv_one, deriv_sub_const, prim_deriv hc]
    exact h1
  | j + 2, hj =>
    have he : deriv (fun t => prim h t - prim h s) = deriv (prim h) :=
      funext fun t => deriv_sub_const _
    rw [iteratedDeriv_succ', he, iteratedDeriv_succ', prim_deriv2 hc]
    exact h2 j (by omega)

/-- Jets of `exp (-prim h)`, with the value at the point as the prefactor. -/
theorem jetAt_exp_neg_prim {r : ℕ} {h : ℝ → ℝ} (hs : ContDiff ℝ (⊤ : ℕ∞) h) {s B : ℝ}
    (hB : 1 ≤ B) (h1 : |∫ t in (0 : ℝ)..s, h t| ≤ B)
    (h2 : ∀ j ≤ r, |iteratedDeriv j h s| ≤ B) :
    JetAt r (fun t => Real.exp (-prim h t)) s
      (Real.exp (-prim h s) * (r.factorial * B ^ r)) := by
  have hj := Tools.jetAt_exp (jetAt_prim_sub hs (zero_le_one.trans hB) h1 h2)
  rw [sub_self, neg_zero, Real.exp_zero, mul_one, max_eq_right hB] at hj
  have he : (fun t => Real.exp (-prim h t)) =
      fun t => Real.exp (-prim h s) • Real.exp (-(prim h t - prim h s)) := by
    funext t
    rw [smul_eq_mul, ← Real.exp_add]
    ring_nf
  rw [he]
  have := hj.smul (Real.exp (-prim h s))
  rwa [Real.norm_of_nonneg (Real.exp_pos _).le] at this

/-! ## The wall -/

/-- The second derivative used by `wallApprox`. -/
@[expose] def wallWeight (D : Tests) (ψ : PassProfile 1 2) (m : ℕ) (r : ℝ) : ℝ :=
  if r < 2*D.σ^2 then deriv (deriv D.wall) r * (1 - ψ.f (m*(2*D.σ^2 - r))) else 0

theorem wallApprox_eq (D : Tests) (ψ : PassProfile 1 2) (m : ℕ) (s : ℝ) :
    wallApprox D ψ m s = prim (wallWeight D ψ m) s := rfl

/-- The wall properties used here, extracted from `Tests.Valid`. -/
structure WallFacts (D : Tests) : Prop where
  sigma : 0 < D.σ
  smooth : ContDiffOn ℝ (⊤ : ℕ∞) D.wall (Iio (2*D.σ^2))
  convex : ConvexOn ℝ (Iio (2*D.σ^2)) D.wall
  zero : ∀ u ≤ D.σ^2/2, D.wall u = 0
  top : ∃ a < 2*D.σ^2, ∃ c₁ c₂ : ℝ, ∀ u ∈ Ioo a (2*D.σ^2),
    D.wall u = (2*D.σ^2 - u)⁻¹ + c₁*u + c₂

theorem wallFacts {D : Tests} (hD : D.Valid) : WallFacts D := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hσ, -, -, -, h1, -, h2, h3, h4⟩ := hD
  exact ⟨hσ, h1, h2, h3, h4⟩

section Wall

variable {D : Tests} (hD : WallFacts D)
include hD

theorem wall_contDiffAt {r : ℝ} (hr : r < 2*D.σ^2) : ContDiffAt ℝ (⊤ : ℕ∞) D.wall r :=
  hD.smooth.contDiffAt (isOpen_Iio.mem_nhds hr)

theorem wall1_contDiffAt {r : ℝ} (hr : r < 2*D.σ^2) :
    ContDiffAt ℝ (⊤ : ℕ∞) (deriv D.wall) r :=
  (hD.smooth.deriv_of_isOpen isOpen_Iio (by exact_mod_cast le_top)).contDiffAt
    (isOpen_Iio.mem_nhds hr)

theorem wall2_contDiffAt {r : ℝ} (hr : r < 2*D.σ^2) :
    ContDiffAt ℝ (⊤ : ℕ∞) (deriv (deriv D.wall)) r :=
  ((hD.smooth.deriv_of_isOpen (m := (⊤ : ℕ∞)) isOpen_Iio (by exact_mod_cast le_top)
    ).deriv_of_isOpen isOpen_Iio (by exact_mod_cast le_top)).contDiffAt (isOpen_Iio.mem_nhds hr)

theorem wall2_nonneg {r : ℝ} (hr : r < 2*D.σ^2) : 0 ≤ deriv (deriv D.wall) r := by
  have hm : MonotoneOn (deriv D.wall) (Iio (2*D.σ^2)) :=
    hD.convex.monotoneOn_deriv fun x hx =>
      (wall_contDiffAt hD hx).differentiableAt (by simp)
  have h := hm.derivWithin_nonneg (x := r)
  rwa [derivWithin_of_isOpen isOpen_Iio hr] at h

theorem wall_zero_near {t : ℝ} (ht : t < D.σ^2/2) : D.wall =ᶠ[𝓝 t] fun _ => 0 := by
  filter_upwards [Iio_mem_nhds ht] with u hu using hD.zero u (le_of_lt hu)

theorem wall_small_lt : D.σ^2/2 < 2*D.σ^2 := by
  have := pow_pos hD.sigma 2
  linarith

theorem wall2_zero {r : ℝ} (hr : r < D.σ^2/2) : deriv (deriv D.wall) r = 0 := by
  have h : deriv D.wall =ᶠ[𝓝 r] fun _ => 0 := by
    have := (wall_zero_near hD hr).deriv
    simpa using this
  simpa using h.deriv_eq

theorem wallWeight_nonneg (ψ : PassProfile 1 2) (m : ℕ) (r : ℝ) : 0 ≤ wallWeight D ψ m r := by
  unfold wallWeight
  split_ifs with h
  · exact mul_nonneg (wall2_nonneg hD h) (sub_nonneg.2 (ψ.bounds _).2)
  · exact le_rfl

omit hD in
theorem wallWeight_zero_of_le (ψ : PassProfile 1 2) {m : ℕ} (hm : 1 ≤ m) {r : ℝ}
    (hr : 2*D.σ^2 - 1/m ≤ r) : wallWeight D ψ m r = 0 := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  unfold wallWeight
  split_ifs with h
  · have h1 : (m : ℝ)*(2*D.σ^2 - r) ≤ 1 := by
      have h2 : 2*D.σ^2 - r ≤ 1/m := by linarith
      rw [le_div_iff₀ hm'] at h2
      linarith
    rw [ψ.one _ h1, sub_self, mul_zero]
  · rfl

theorem wallWeight_zero_of_small (ψ : PassProfile 1 2) (m : ℕ) {r : ℝ} (hr : r < D.σ^2/2) :
    wallWeight D ψ m r = 0 := by
  unfold wallWeight
  rw [wall2_zero hD hr, zero_mul, ite_self]

theorem wallWeight_contDiff (ψ : PassProfile 1 2) (m : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (wallWeight D ψ m) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have h0 : wallWeight D ψ 0 = fun _ => 0 := by
      funext r
      simp [wallWeight, ψ.one 0 zero_le_one]
    rw [h0]
    exact contDiff_const
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  refine contDiff_iff_contDiffAt.2 fun r => ?_
  by_cases hr : r < 2*D.σ^2
  · have hψ : ContDiffAt ℝ (⊤ : ℕ∞) (fun u => 1 - ψ.f (m*(2*D.σ^2 - u))) r :=
      (contDiff_const.sub (ψ.smooth.comp
        (contDiff_const.mul (contDiff_const.sub contDiff_id)))).contDiffAt
    refine ((wall2_contDiffAt hD hr).mul hψ).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hr] with u hu
    have hu' : u < 2*D.σ^2 := hu
    simp [wallWeight, hu']
  · have hlt : 2*D.σ^2 - 1/m < r := by
      have : (0 : ℝ) < 1/m := by positivity
      linarith [not_lt.1 hr]
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hlt] with u hu
    exact wallWeight_zero_of_le ψ hm (le_of_lt hu)

theorem wall_taylor {s : ℝ} (hs : 0 ≤ s) (h : s < 2*D.σ^2) :
    prim (deriv (deriv D.wall)) s = D.wall s := by
  have hlt : ∀ t ∈ uIcc 0 s, t < 2*D.σ^2 := by
    intro t ht
    rw [uIcc_of_le hs] at ht
    exact ht.2.trans_lt h
  have h0 : (0 : ℝ) < D.σ^2/2 := by
    have := pow_pos hD.sigma 2
    positivity
  refine prim_eq (G := deriv D.wall)
    (fun t ht => ((wall_contDiffAt hD (hlt t ht)).differentiableAt (by simp)).hasDerivAt)
    (fun t ht => ((wall1_contDiffAt hD (hlt t ht)).differentiableAt (by simp)).hasDerivAt)
    (fun t ht => (wall2_contDiffAt hD (hlt t ht)).continuousAt.continuousWithinAt)
    (wall_zero_near hD h0).self_of_nhds ?_
  rw [(wall_zero_near hD h0).deriv_eq, deriv_const]

/-- Away from the top the approximation is the wall itself. -/
theorem wallApprox_eq_wall (ψ : PassProfile 1 2) {m : ℕ} (hm : 1 ≤ m) {s : ℝ}
    (h : s ≤ 2*D.σ^2 - 2/m) : wallApprox D ψ m s = D.wall s := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h2m : (0 : ℝ) < 2/m := by positivity
  rw [wallApprox_eq]
  rcases le_total 0 s with hs | hs
  · have hlt : s < 2*D.σ^2 := by linarith
    rw [← wall_taylor hD hs hlt]
    unfold prim
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hs] at ht
    have h2 : 2 ≤ (m : ℝ)*(2*D.σ^2 - t) := by
      have : 2/(m : ℝ) ≤ 2*D.σ^2 - t := by linarith [ht.2]
      rw [div_le_iff₀ hm'] at this
      linarith
    simp only [wallWeight, ite_eq_left (ht.2.trans_lt hlt), ψ.zero _ h2, sub_zero, mul_one]
  · have h0 : (0 : ℝ) < D.σ^2/2 := by
      have := pow_pos hD.sigma 2
      positivity
    rw [hD.zero s (hs.trans h0.le)]
    unfold prim
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)), intervalIntegral.integral_zero]
    intro t ht
    rw [uIcc_of_ge hs] at ht
    simp only [wallWeight_zero_of_small hD ψ m (ht.2.trans_lt h0), mul_zero]

/-- The second derivative of the wall blows up at most cubically, with all its derivatives. -/
theorem wall2_jets : ∃ C : ℝ, 1 ≤ C ∧ ∀ m : ℕ, 1 ≤ m → ∀ r, D.σ^2/2 ≤ r →
    r ≤ 2*D.σ^2 - 1/m → JetAt 8 (deriv (deriv D.wall)) r (C * (m : ℝ)^11) := by
  obtain ⟨a, ha, c₁, c₂, hw⟩ := hD.top
  set b := (max a (D.σ^2/2) + 2*D.σ^2)/2 with hb
  have hmax : max a (D.σ^2/2) < 2*D.σ^2 := max_lt ha (wall_small_lt hD)
  have hab : a < b := by
    have := le_max_left a (D.σ^2/2)
    linarith
  have hbA : b < 2*D.σ^2 := by linarith
  have h8 := natCast_le_smooth 8
  obtain ⟨B, hB, hc⟩ := JetAt.compact (r := 8) (isCompact_Icc (a := D.σ^2/2) (b := b))
    fun x hx => (wall2_contDiffAt hD (hx.2.trans_lt hbA)).of_le h8
  refine ⟨max B (Nat.factorial 10), le_trans hB (le_max_left _ _), fun m hm r h1 h2 => ?_⟩
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hC : (0 : ℝ) ≤ max B (Nat.factorial 10) := le_trans (by positivity) (le_max_right _ _)
  have h1m : (0 : ℝ) < 1/m := by positivity
  have hrA : r < 2*D.σ^2 := by linarith
  by_cases hrb : r ≤ b
  · exact (hc r ⟨h1, hrb⟩).mono ((le_max_left _ _).trans
      (le_mul_of_one_le_right hC (one_le_pow₀ hm')))
  have har : a < r := hab.trans (not_le.1 hrb)
  refine jetAt_of_iteratedDeriv ((wall2_contDiffAt hD hrA).of_le h8) fun j hj => ?_
  have he : D.wall =ᶠ[𝓝 r] fun u => (2*D.σ^2 - u)⁻¹ + (c₁*u + c₂) := by
    filter_upwards [Ioo_mem_nhds har hrA] with u hu
    rw [hw u hu, add_assoc]
  have hj2 : iteratedDeriv j (deriv (deriv D.wall)) = iteratedDeriv (j+2) D.wall := by
    rw [iteratedDeriv_succ', iteratedDeriv_succ']
  have hx : 2*D.σ^2 - r ≠ 0 := by linarith
  have hinv : ContDiffAt ℝ (j+2 : ℕ) (fun u => (2*D.σ^2 - u)⁻¹) r :=
    (contDiffAt_const.sub contDiffAt_id).inv hx
  have haff : ContDiffAt ℝ (j+2 : ℕ) (fun u => c₁*u + c₂) r :=
    (contDiffAt_const.mul contDiffAt_id).add contDiffAt_const
  have hz : iteratedDeriv (j+2) (fun u => c₁*u + c₂) r = 0 := by
    have hd : deriv (fun u : ℝ => c₁*u + c₂) = fun _ => c₁ := by
      funext u
      simp
    rw [iteratedDeriv_succ', hd, iteratedDeriv_const, ite_eq_right (by omega)]
  have hval : iteratedDeriv (j+2) (fun u => (2*D.σ^2 - u)⁻¹) r =
      ((j+2).factorial : ℝ) * ((2*D.σ^2 - r)⁻¹)^(j+3) := by
    rw [iteratedDeriv_comp_const_sub (j+2) (fun x : ℝ => x⁻¹)]
    simp only [smul_eq_mul, iteratedDeriv_eq_iterate]
    rw [iter_deriv_inv, ← mul_assoc, ← mul_assoc, ← mul_pow]
    have hz : (-1 - ((j+2 : ℕ) : ℤ)) = -((j+3 : ℕ) : ℤ) := by push_cast; ring
    rw [hz, zpow_neg, zpow_natCast, inv_pow]
    norm_num
  rw [hj2, he.iteratedDeriv_eq (j+2), iteratedDeriv_fun_add hinv haff, hz, add_zero, hval,
    abs_of_nonneg (mul_nonneg (by positivity) (pow_nonneg (inv_nonneg.2 (by linarith)) _))]
  have hinvm : (2*D.σ^2 - r)⁻¹ ≤ (m : ℝ) := by
    have : 1/(m : ℝ) ≤ 2*D.σ^2 - r := by linarith
    have := inv_anti₀ h1m this
    rwa [one_div, inv_inv] at this
  refine mul_le_mul ?_ ?_ (pow_nonneg (inv_nonneg.2 (by linarith)) _) hC
  · refine le_trans ?_ (le_max_right _ _)
    exact_mod_cast Nat.factorial_le (show j+2 ≤ 10 by omega)
  · exact (pow_le_pow_left₀ (inv_nonneg.2 (by linarith)) hinvm _).trans
      (pow_le_pow_right₀ hm' (by omega))

/-- Uniform polynomial jet bounds for the cut weights. -/
theorem wallWeight_jets (ψ : PassProfile 1 2) : ∃ C : ℝ, 1 ≤ C ∧ ∀ m : ℕ, 1 ≤ m → ∀ r,
    JetAt 8 (wallWeight D ψ m) r (C * (m : ℝ)^19) := by
  obtain ⟨C, hC, h2⟩ := wall2_jets hD
  obtain ⟨B, hB, hχ⟩ := jets_bounded_of_const_outside 8 (f := fun t => 1 - ψ.f t)
    (contDiff_const.sub ψ.smooth) (a := 1) (b := 2) (c := 0) (c' := 1)
    (fun t ht => by rw [ψ.one t ht.le, sub_self])
    (fun t ht => by rw [ψ.zero t ht.le, sub_zero])
  refine ⟨2^8 * C * B, ?_, fun m hm r => ?_⟩
  · exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hC) hB
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hpos : (0 : ℝ) ≤ 2^8 * C * B * (m : ℝ)^19 :=
    mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (zero_le_one.trans hC))
      (zero_le_one.trans hB)) (by positivity)
  have hzero : ∀ {r : ℝ}, wallWeight D ψ m =ᶠ[𝓝 r] (fun _ => 0) →
      JetAt 8 (wallWeight D ψ m) r (2^8 * C * B * (m : ℝ)^19) := by
    intro r he
    exact ((JetAt.const 8 (0 : ℝ) r).congr he).mono (by rwa [norm_zero])
  by_cases h1 : r < D.σ^2/2
  · refine hzero ?_
    filter_upwards [Iio_mem_nhds h1] with u hu using wallWeight_zero_of_small hD ψ m hu
  by_cases h3 : 2*D.σ^2 - 1/m < r
  · refine hzero ?_
    filter_upwards [Ioi_mem_nhds h3] with u hu using wallWeight_zero_of_le ψ hm (le_of_lt hu)
  have h1m : (0 : ℝ) < 1/m := by positivity
  have hrA : r < 2*D.σ^2 := by linarith [not_lt.1 h3]
  have hA := h2 m hm r (not_lt.1 h1) (not_lt.1 h3)
  let L : ℝ →L[ℝ] ℝ := (-(m : ℝ)) • ContinuousLinearMap.id ℝ ℝ
  have hχ' : JetAt 8 (fun t => 1 - ψ.f t) ((m : ℝ)*(2*D.σ^2) + L r) B := hχ _
  have hcomp := JetAt.affine L ((m : ℝ)*(2*D.σ^2)) hχ'
  have hL : max 1 ‖L‖ ≤ (m : ℝ) := by
    refine max_le hm' ?_
    refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
    rw [norm_neg, Real.norm_natCast]
    exact mul_le_of_le_one_right hm0.le ContinuousLinearMap.norm_id_le
  have hcomp' := hcomp.mono (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (le_trans zero_le_one (le_max_left _ _)) hL 8) (zero_le_one.trans hB))
  have he : wallWeight D ψ m =ᶠ[𝓝 r] fun u =>
      deriv (deriv D.wall) u * (1 - ψ.f ((m : ℝ)*(2*D.σ^2) + L u)) := by
    filter_upwards [Iio_mem_nhds hrA] with u hu
    have hu' : u < 2*D.σ^2 := hu
    have harg : (m : ℝ)*(2*D.σ^2) + L u = m*(2*D.σ^2 - u) := by
      change (m : ℝ)*(2*D.σ^2) + (-(m : ℝ)) * u = m*(2*D.σ^2 - u)
      ring
    simp only [wallWeight, ite_eq_left hu', harg]
  exact ((hA.mul hcomp').congr he).mono (le_of_eq (by ring))

end Wall

/-- The factor of one site in the approximating weight. -/
@[expose] def wallExp (D : Tests) (ψ : PassProfile 1 2) (m : ℕ) (s : ℝ) : ℝ :=
  Real.exp (-wallApprox D ψ m s)

/-- Its limit, the literal wall factor. -/
@[expose] def wallLim (D : Tests) (s : ℝ) : ℝ :=
  if s < 2*D.σ^2 then Real.exp (-D.wall s) else 0

section Limit

variable {D : Tests} (hD : WallFacts D)
include hD

theorem wallExp_contDiff (ψ : PassProfile 1 2) (m : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (wallExp D ψ m) :=
  (prim_contDiff (wallWeight_contDiff hD ψ m)).neg.exp

theorem wallLim_contDiff : ContDiff ℝ (⊤ : ℕ∞) (wallLim D) := by
  obtain ⟨a, ha, c₁, c₂, hw⟩ := hD.top
  refine contDiff_iff_contDiffAt.2 fun s => ?_
  by_cases hs : s < 2*D.σ^2
  · refine ((wall_contDiffAt hD hs).neg.exp).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hs] with u hu
    have hu' : u < 2*D.σ^2 := hu
    simp [wallLim, hu']
  · have has : a < s := ha.trans_le (not_lt.1 hs)
    have hg : ContDiff ℝ (⊤ : ℕ∞) fun u =>
        expNegInvGlue (2*D.σ^2 - u) * Real.exp (-(c₁*u + c₂)) :=
      (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id)).mul
        ((contDiff_const.mul contDiff_id).add contDiff_const).neg.exp
    refine hg.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds has] with u hu
    unfold wallLim
    split_ifs with h
    · have hp : ¬ 2*D.σ^2 - u ≤ 0 := by linarith
      rw [hw u ⟨hu, h⟩, expNegInvGlue, ite_eq_right hp, ← Real.exp_add]
      congr 1
      ring
    · rw [expNegInvGlue.zero_of_nonpos (by linarith [not_lt.1 h]), zero_mul]

theorem wallLim_jets : ∃ B : ℝ, 1 ≤ B ∧ ∀ t, JetAt 8 (wallLim D) t B := by
  refine jets_bounded_of_const_outside 8 (wallLim_contDiff hD) (a := D.σ^2/2)
    (b := 2*D.σ^2) (c := 1) (c' := 0) (fun t ht => ?_) (fun t ht => ?_)
  · rw [wallLim, ite_eq_left (ht.trans (wall_small_lt hD)), hD.zero t ht.le, neg_zero,
      Real.exp_zero]
  · rw [wallLim, ite_eq_right (not_lt.2 ht.le)]

/-- All derivatives of the limit factor are small near and above the wall. -/
theorem wallLim_small {ε : ℝ} (hε : 0 < ε) : ∃ η > 0, ∀ t, 2*D.σ^2 - η < t →
    ∀ j ≤ 8, |iteratedDeriv j (wallLim D) t| ≤ ε := by
  have hs := wallLim_contDiff hD
  have hzero : ∀ j : ℕ, ∀ t, 2*D.σ^2 ≤ t → iteratedDeriv j (wallLim D) t = 0 := by
    intro j
    have hc : Continuous (iteratedDeriv j (wallLim D)) :=
      hs.continuous_iteratedDeriv j (by exact_mod_cast le_top)
    have hopen : EqOn (iteratedDeriv j (wallLim D)) (fun _ => 0) (Ioi (2*D.σ^2)) := by
      intro t ht
      have he : wallLim D =ᶠ[𝓝 t] fun _ => 0 := by
        filter_upwards [Ioi_mem_nhds ht] with u hu
        rw [wallLim, ite_eq_right (not_lt.2 (le_of_lt hu))]
      rw [he.iteratedDeriv_eq j, iteratedDeriv_const, ite_self]
    have := hopen.closure hc continuous_const
    rw [closure_Ioi] at this
    exact fun t ht => this ht
  have hev : ∀ j ∈ Finset.range 9, ∀ᶠ t in 𝓝 (2*D.σ^2),
      |iteratedDeriv j (wallLim D) t| ≤ ε := by
    intro j _
    have hc : Continuous (iteratedDeriv j (wallLim D)) :=
      hs.continuous_iteratedDeriv j (by exact_mod_cast le_top)
    have := (hc.abs.tendsto (2*D.σ^2))
    rw [hzero j _ le_rfl, abs_zero] at this
    exact this.eventually (Iic_mem_nhds hε)
  obtain ⟨η, hη, h⟩ := Metric.eventually_nhds_iff.1
    ((Finset.eventually_all (Finset.range 9)).2 hev)
  refine ⟨η, hη, fun t ht j hj => ?_⟩
  by_cases hA : 2*D.σ^2 ≤ t
  · rw [hzero j t hA, abs_zero]
    exact hε.le
  refine h ?_ j (Finset.mem_range.2 (by omega))
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith [not_le.1 hA]⟩

/-- The approximating factors are small near and above the wall, and decay there with any
exponential rate. -/
theorem wallExp_small (ψ : PassProfile 1 2) {K₀ : ℝ} (hK₀ : 0 ≤ K₀) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ t, 2*D.σ^2 - 2/m ≤ t →
      JetAt 8 (wallExp D ψ m) t (ε * Real.exp (-K₀ * t)) := by
  obtain ⟨C, hC, hj⟩ := wallWeight_jets hD ψ
  obtain ⟨a, ha, c₁, c₂, hw⟩ := hD.top
  set A := 2*D.σ^2 with hA
  have hApos : 0 < A := by
    have := pow_pos hD.sigma 2
    positivity
  set K : ℝ := max 1 A * C with hK
  have hK1 : 1 ≤ K := one_le_mul_of_one_le_of_one_le (le_max_left _ _) hC
  set E : ℝ := Real.exp (|c₁| * A + |c₂| + K₀ * A) with hE
  set F : ℝ := E * ((Nat.factorial 8 : ℕ) * K^8) with hF
  have hF0 : 0 ≤ F := by
    have : 0 ≤ K := zero_le_one.trans hK1
    positivity
  have hlim : Tendsto (fun m : ℕ => F * ((m : ℝ)^152 * Real.exp (-(1/2) * m))) atTop (𝓝 0) := by
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 152 (1/2) (by norm_num)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    have h' := h.const_mul F
    rw [mul_zero] at h'
    refine h'.congr fun m => ?_
    simp only [Function.comp_apply]
    rw [show (152 : ℝ) = ((152 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hbig : ∀ᶠ m : ℕ in atTop, 2/(m : ℝ) < A - max a (D.σ^2/2) := by
    have : Tendsto (fun m : ℕ => 2/(m : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    exact this.eventually (Iio_mem_nhds (sub_pos.2 (max_lt ha (wall_small_lt hD))))
  have hslope : ∀ᶠ m : ℕ in atTop, K₀ ≤ (m : ℝ)^2/4 + c₁ := by
    have h : Tendsto (fun m : ℕ => (m : ℝ)^2/4 + c₁) atTop atTop :=
      tendsto_atTop_add_const_right _ _
        (((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop).atTop_div_const
          (by norm_num))
    exact h.eventually_ge_atTop K₀
  filter_upwards [hbig, hlim.eventually (Iic_mem_nhds hε), eventually_ge_atTop 1, hslope]
    with m h2 hsmall hm hsl t ht
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have h2m : (0 : ℝ) < 2/m := by positivity
  set p := A - 2/(m : ℝ) with hp
  have hap : a < p := by
    have := le_max_left a (D.σ^2/2)
    linarith
  have hsp : D.σ^2/2 < p := by
    have := le_max_right a (D.σ^2/2)
    linarith
  have hpA : p < A := by linarith
  have hp0 : 0 ≤ p := le_trans (by positivity) hsp.le
  have ht0 : 0 ≤ t := hp0.trans ht
  have hsc := wallWeight_contDiff hD ψ m
  have hc := hsc.continuous
  have hnn := wallWeight_nonneg hD ψ m
  set B : ℝ := K * (m : ℝ)^19 with hB
  have hB1 : 1 ≤ B := one_le_mul_of_one_le_of_one_le hK1 (one_le_pow₀ hm')
  have hbd : ∀ r, |wallWeight D ψ m r| ≤ C * (m : ℝ)^19 := by
    intro r
    have := abs_iteratedDeriv_le (hj m hm r) (j := 0) (by omega)
    simpa using this
  have hCm : 0 ≤ C * (m : ℝ)^19 := mul_nonneg (zero_le_one.trans hC) (by positivity)
  have hCB : C * (m : ℝ)^19 ≤ B := by
    rw [hB, hK]
    exact mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left (zero_le_one.trans hC) (le_max_left _ _)) (by positivity)
  have hint : |∫ r in (0 : ℝ)..t, wallWeight D ψ m r| ≤ B := by
    have hsplit : ∫ r in (0 : ℝ)..t, wallWeight D ψ m r =
        ∫ r in (0 : ℝ)..(min t A), wallWeight D ψ m r := by
      rcases le_total t A with h | h
      · rw [min_eq_left h]
      rw [min_eq_right h, ← intervalIntegral.integral_add_adjacent_intervals
        (hc.intervalIntegrable 0 A) (hc.intervalIntegrable A t)]
      have h0 : ∫ r in A..t, wallWeight D ψ m r = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)),
          intervalIntegral.integral_zero]
        intro r hr
        rw [uIcc_of_le h] at hr
        have h1m : (0 : ℝ) < 1/m := by positivity
        exact wallWeight_zero_of_le ψ hm (by linarith [hr.1])
      rw [h0, add_zero]
    have hmin0 : 0 ≤ min t A := le_min ht0 hApos.le
    rw [hsplit]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := min t A)
      (C := C * (m : ℝ)^19) (f := wallWeight D ψ m) fun r _ => hbd r
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hmin0] at this
    refine this.trans ?_
    calc C * (m : ℝ)^19 * min t A ≤ C * (m : ℝ)^19 * max 1 A :=
          mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (le_max_right _ _)) hCm
      _ = B := by rw [hB, hK]; ring
  have hjet := jetAt_exp_neg_prim (r := 8) hsc hB1 hint
    fun j hj' => (abs_iteratedDeriv_le (hj m hm t) hj').trans hCB
  have h0D : (0 : ℝ) < D.σ^2/2 := by
    have := pow_pos hD.sigma 2
    positivity
  have hder : K₀ ≤ ∫ r in (0 : ℝ)..p, wallWeight D ψ m r := by
    have hlt : ∀ u ∈ uIcc 0 p, u < 2*D.σ^2 := by
      intro u hu
      rw [uIcc_of_le hp0] at hu
      exact hu.2.trans_lt (hA ▸ hpA)
    have h1 : ∫ r in (0 : ℝ)..p, wallWeight D ψ m r =
        ∫ r in (0 : ℝ)..p, deriv (deriv D.wall) r := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      have hu' := hlt u hu
      rw [uIcc_of_le hp0] at hu
      have h3 : 2 ≤ (m : ℝ)*(2*D.σ^2 - u) := by
        have : 2/(m : ℝ) ≤ 2*D.σ^2 - u := by linarith [hu.2]
        rw [div_le_iff₀ hm0] at this
        linarith
      simp only [wallWeight, ite_eq_left hu', ψ.zero _ h3, sub_zero, mul_one]
    have h2' : ∫ r in (0 : ℝ)..p, deriv (deriv D.wall) r = deriv D.wall p - deriv D.wall 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun u hu => ((wall1_contDiffAt hD (hlt u hu)).differentiableAt (by simp)).hasDerivAt)
        (ContinuousOn.intervalIntegrable fun u hu =>
          (wall2_contDiffAt hD (hlt u hu)).continuousAt.continuousWithinAt)
    have h3 : deriv D.wall 0 = 0 := by
      rw [(wall_zero_near hD h0D).deriv_eq, deriv_const]
    have h4 : deriv D.wall p = (m : ℝ)^2/4 + c₁ := by
      have he : D.wall =ᶠ[𝓝 p] fun u => (A - u)⁻¹ + c₁*u + c₂ := by
        filter_upwards [Ioo_mem_nhds hap hpA] with u hu using hw u hu
      have hx : A - p ≠ 0 := by
        have : 0 < A - p := by linarith
        exact this.ne'
      have hd : HasDerivAt (fun u => (A - u)⁻¹ + c₁*u + c₂) (-(-1) / (A - p)^2 + c₁*1) p :=
        ((((hasDerivAt_id p).const_sub A).inv hx).add
          ((hasDerivAt_id p).const_mul c₁)).add_const c₂
      rw [he.deriv_eq, hd.deriv]
      have h5 : A - p = 2/(m : ℝ) := by
        rw [hp]
        ring
      rw [h5]
      field_simp
      ring
    rw [h1, h2', h3, h4, sub_zero]
    exact hsl
  have hgrow : prim (wallWeight D ψ m) p + K₀ * (t - p) ≤ prim (wallWeight D ψ m) t := by
    have hd : ∀ x, HasDerivAt (fun x => prim (wallWeight D ψ m) x - K₀ * x)
        ((∫ r in (0 : ℝ)..x, wallWeight D ψ m r) - K₀) x := fun x =>
      (prim_hasDerivAt hc x).sub (by simpa using (hasDerivAt_id x).const_mul K₀)
    have hmono : MonotoneOn (fun x => prim (wallWeight D ψ m) x - K₀ * x) (Ici p) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici p)
        (fun x _ => (hd x).continuousAt.continuousWithinAt)
        (fun x _ => (hd x).hasDerivWithinAt) fun x hx => ?_
      rw [interior_Ici] at hx
      have hx' : p < x := hx
      rw [sub_nonneg, ← intervalIntegral.integral_add_adjacent_intervals
        (hc.intervalIntegrable 0 p) (hc.intervalIntegrable p x)]
      exact hder.trans (le_add_of_nonneg_right
        (intervalIntegral.integral_nonneg hx'.le fun u _ => hnn u))
    have := hmono (show p ∈ Ici p from le_rfl) (show t ∈ Ici p from ht) ht
    simp only at this
    linarith
  have hval : (m : ℝ)/2 - (|c₁| * A + |c₂|) + K₀ * (t - p) ≤ prim (wallWeight D ψ m) t := by
    have h1 : prim (wallWeight D ψ m) p = D.wall p := by
      rw [← wallApprox_eq]
      exact wallApprox_eq_wall hD ψ hm le_rfl
    refine le_trans ?_ hgrow
    refine add_le_add ?_ le_rfl
    rw [h1, hw p ⟨hap, hpA⟩]
    have h3 : (2*D.σ^2 - p)⁻¹ = (m : ℝ)/2 := by
      rw [← hA, hp, sub_sub_cancel, inv_div]
    rw [h3]
    have h4 : -(|c₁| * A) ≤ c₁ * p := by
      have h5 : |c₁ * p| ≤ |c₁| * A := by
        rw [abs_mul, abs_of_nonneg hp0]
        exact mul_le_mul_of_nonneg_left hpA.le (abs_nonneg _)
      exact (neg_le_neg h5).trans (neg_abs_le _)
    linarith [neg_abs_le c₂]
  have hexp : Real.exp (-prim (wallWeight D ψ m) t) ≤
      E * Real.exp (-(1/2) * m) * Real.exp (-K₀ * t) := by
    rw [hE, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    have := mul_le_mul_of_nonneg_left hpA.le hK₀
    linarith
  have hB0 : 0 ≤ B := zero_le_one.trans hB1
  refine hjet.mono ?_
  refine (mul_le_mul_of_nonneg_right hexp (by positivity)).trans ?_
  have hsmall' : F * ((m : ℝ)^152 * Real.exp (-(1/2) * m)) ≤ ε := hsmall
  refine le_trans (le_of_eq ?_)
    (mul_le_mul_of_nonneg_right hsmall' (Real.exp_pos (-K₀ * t)).le)
  rw [hF, hB]
  ring

/-- Uniform exponential decay of the approximating factors with any rate. -/
theorem wallExp_decay (ψ : PassProfile 1 2) {K₀ : ℝ} (hK₀ : 0 ≤ K₀) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ m : ℕ in atTop, ∀ t,
      JetAt 8 (wallExp D ψ m) t (B * Real.exp (-K₀ * t)) ∧
      JetAt 8 (wallLim D) t (B * Real.exp (-K₀ * t)) := by
  have h8 := natCast_le_smooth 8
  obtain ⟨B₀, hB₀, hl⟩ := wallLim_jets hD
  set B := B₀ * Real.exp (K₀ * (2*D.σ^2)) with hB
  have hexp1 : 1 ≤ Real.exp (K₀ * (2*D.σ^2)) :=
    Real.one_le_exp (mul_nonneg hK₀ (by positivity))
  have hB1 : 1 ≤ B := one_le_mul_of_one_le_of_one_le hB₀ hexp1
  have hlim : ∀ t, JetAt 8 (wallLim D) t (B * Real.exp (-K₀ * t)) := by
    intro t
    by_cases ht : t ≤ 2*D.σ^2
    · refine (hl t).mono ?_
      rw [hB, mul_assoc, ← Real.exp_add]
      refine le_mul_of_one_le_right (zero_le_one.trans hB₀) (Real.one_le_exp ?_)
      have := mul_le_mul_of_nonneg_left ht hK₀
      linarith
    · have he : wallLim D =ᶠ[𝓝 t] fun _ => 0 := by
        filter_upwards [Ioi_mem_nhds (not_le.1 ht)] with u hu
        rw [wallLim, ite_eq_right (not_lt.2 (le_of_lt hu))]
      refine ((JetAt.const 8 (0 : ℝ) t).congr he).mono ?_
      rw [norm_zero]
      exact mul_nonneg (zero_le_one.trans hB1) (Real.exp_pos _).le
  refine ⟨B, hB1, ?_⟩
  filter_upwards [wallExp_small hD ψ hK₀ one_pos, eventually_ge_atTop 1] with m hex hm t
  refine ⟨?_, hlim t⟩
  by_cases ht : t < 2*D.σ^2 - 2/m
  · have he : wallExp D ψ m =ᶠ[𝓝 t] wallLim D := by
      filter_upwards [Iio_mem_nhds ht] with u (hu : u < 2*D.σ^2 - 2/m)
      have huA : u < 2*D.σ^2 := hu.trans_le (sub_le_self _ (by positivity))
      rw [wallExp, wallApprox_eq_wall hD ψ hm hu.le, wallLim, ite_eq_left huA]
    exact (hlim t).congr he
  · refine (hex t (not_lt.1 ht)).mono ?_
    exact mul_le_mul_of_nonneg_right hB1 (Real.exp_pos _).le

/-- The wall factors converge to the limit factor with all derivatives through order eight,
uniformly on the line. -/
theorem wall_jets (ψ : PassProfile 1 2) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ m : ℕ in atTop, ∀ t,
      JetAt 8 (fun s => wallExp D ψ m s - wallLim D s) t (ε m) := by
  have h8 := natCast_le_smooth 8
  have hsm : ∀ m t, ContDiffAt ℝ 8 (fun s => wallExp D ψ m s - wallLim D s) t := fun m t =>
    (((wallExp_contDiff hD ψ m).sub (wallLim_contDiff hD)).contDiffAt).of_le h8
  have key : ∀ δ > 0, ∀ᶠ m : ℕ in atTop, ∀ t,
      JetAt 8 (fun s => wallExp D ψ m s - wallLim D s) t δ := by
    intro δ hδ
    obtain ⟨η, hη, hlim⟩ := wallLim_small hD (half_pos hδ)
    have hbig : ∀ᶠ m : ℕ in atTop, 2/(m : ℝ) < η := by
      have : Tendsto (fun m : ℕ => 2/(m : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      exact this.eventually (Iio_mem_nhds hη)
    filter_upwards [wallExp_small hD ψ le_rfl (half_pos hδ), hbig, eventually_ge_atTop 1]
      with m hex h2 hm t
    by_cases ht : t < 2*D.σ^2 - 2/m
    · have he : (fun s => wallExp D ψ m s - wallLim D s) =ᶠ[𝓝 t] fun _ => 0 := by
        filter_upwards [Iio_mem_nhds ht] with u (hu : u < 2*D.σ^2 - 2/m)
        have huA : u < 2*D.σ^2 := hu.trans_le (sub_le_self _ (by positivity))
        rw [wallExp, wallApprox_eq_wall hD ψ hm hu.le, wallLim, ite_eq_left huA, sub_self]
      exact ((JetAt.const 8 (0 : ℝ) t).congr he).mono (by rw [norm_zero]; exact hδ.le)
    have hl : JetAt 8 (wallLim D) t (δ/2) :=
      jetAt_of_iteratedDeriv ((wallLim_contDiff hD).contDiffAt.of_le h8)
        (hlim t (by linarith [not_lt.1 ht]))
    have hex' : JetAt 8 (wallExp D ψ m) t (δ/2) := (hex t (not_lt.1 ht)).mono (by simp)
    exact (hex'.sub hl).mono (by linarith)
  have hsmall : ∀ δ > 0, ∀ᶠ m : ℕ in atTop, ∀ (t : ℝ), ∀ j ≤ 8,
      ‖iteratedFDeriv ℝ j (fun s => wallExp D ψ m s - wallLim D s) t‖ ≤ δ :=
    fun δ hδ => (key δ hδ).mono fun m h t => (h t).norm_le
  -- the supremum of all jets
  let S : ℕ → Set ℝ := fun m => {y | ∃ t : ℝ, ∃ j ≤ 8,
    y = ‖iteratedFDeriv ℝ j (fun s => wallExp D ψ m s - wallLim D s) t‖}
  have hS0 : ∀ m, 0 ≤ sSup (S m) := fun m =>
    Real.sSup_nonneg fun y ⟨t, j, _, hy⟩ => hy ▸ norm_nonneg _
  have hSle : ∀ δ > 0, ∀ᶠ m : ℕ in atTop, sSup (S m) ≤ δ ∧ BddAbove (S m) := by
    intro δ hδ
    filter_upwards [hsmall δ hδ] with m h
    have hb : ∀ y ∈ S m, y ≤ δ := fun y ⟨t, j, hj, hy⟩ => hy ▸ h t j hj
    exact ⟨Real.sSup_le hb hδ.le, ⟨δ, hb⟩⟩
  refine ⟨fun m => sSup (S m), ?_, ?_⟩
  · rw [Metric.tendsto_nhds]
    intro δ hδ
    filter_upwards [hSle (δ/2) (half_pos hδ)] with m h
    rw [Real.dist_0_eq_abs, abs_of_nonneg (hS0 m)]
    linarith [h.1]
  · filter_upwards [hSle 1 one_pos] with m h t
    exact ⟨hsm m t, fun j hj => le_csSup h.2 ⟨t, j, hj, rfl⟩⟩

end Limit

end

end SigmaModel.ConditionalWallLimit
