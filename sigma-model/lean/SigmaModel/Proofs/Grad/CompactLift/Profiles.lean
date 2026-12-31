module

public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Distribution.TemperateGrowth
public import SigmaModel.Defs.Stiff.Potential
public import SigmaModel.Proofs.Compact.Profiles.Growth
public import SigmaModel.Proofs.Grad.CompactLift.Mean

/-!
The radial functions of the unbounded-mass potential of the target `GradCompactLift.Stmt`
(Paper 2, P2:L2465–2497): smoothness, polynomial growth of all derivatives, and positivity of
the penalty.
-/

public section

namespace SigmaModel.GradCompactLift

open MeasureTheory Set Filter Metric Function SigmaModel.Stiff SigmaModel.Compact
open scoped Topology

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-! ## Twice-integrated profiles -/

/-- The function with second derivative `g`, value and slope zero at the origin. -/
@[expose] noncomputable def prim2 (g : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..s, (s - r) * g r

theorem prim2_eq {g : ℝ → ℝ} {a : Set ℝ} (hc : a.OrdConnected) (hg : ContinuousOn g a)
    (h0 : (0 : ℝ) ∈ a) {s : ℝ} (hs : s ∈ a) :
    prim2 g s = s * (∫ r in (0 : ℝ)..s, g r) - ∫ r in (0 : ℝ)..s, r * g r := by
  have h1 : ContinuousOn g (uIcc 0 s) := hg.mono (hc.uIcc_subset h0 hs)
  have i1 : IntervalIntegrable (fun r => s * g r) volume 0 s :=
    (continuousOn_const.mul h1).intervalIntegrable
  have i2 : IntervalIntegrable (fun r => r * g r) volume 0 s :=
    (continuousOn_id.mul h1).intervalIntegrable
  rw [prim2, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub i1 i2]
  exact intervalIntegral.integral_congr fun r _ => by ring

theorem prim2_hasDerivAt {g : ℝ → ℝ} {a : Set ℝ} (ho : IsOpen a) (hc : a.OrdConnected)
    (hg : ContinuousOn g a) (h0 : (0 : ℝ) ∈ a) {s : ℝ} (hs : s ∈ a) :
    HasDerivAt (prim2 g) (∫ r in (0 : ℝ)..s, g r) s := by
  have h1 := CompactProfiles.primitive_hasDerivAt ho hc hg h0 hs
  have h2 := CompactProfiles.primitive_hasDerivAt ho hc (continuousOn_id.mul hg) h0 hs
  have h3 := ((hasDerivAt_id s).mul h1).sub h2
  simp only [id_eq, one_mul, Pi.mul_apply, add_sub_cancel_right] at h3
  refine h3.congr_of_eventuallyEq ?_
  filter_upwards [ho.mem_nhds hs] with t ht
  exact prim2_eq hc hg h0 ht

theorem prim2_contDiffOn {g : ℝ → ℝ} {a : Set ℝ} (ho : IsOpen a) (hc : a.OrdConnected)
    (hg : ContDiffOn ℝ ∞ g a) (h0 : (0 : ℝ) ∈ a) : ContDiffOn ℝ ∞ (prim2 g) a := by
  have h1 := CompactProfiles.primitive_smoothOn ho hc hg h0
  have h2 := CompactProfiles.primitive_smoothOn ho hc (contDiffOn_id.mul hg) h0
  refine ((contDiffOn_id.mul h1).sub h2).congr fun s hs => ?_
  exact prim2_eq hc hg.continuousOn h0 hs

/-- A nonnegative smooth second derivative with support in `[0, A]`. -/
structure Bump2 (g : ℝ → ℝ) (A : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ g
  nonneg : ∀ r, 0 ≤ g r
  left : ∀ r ≤ 0, g r = 0
  right : ∀ r, A ≤ r → g r = 0

theorem Bump2.hasCompactSupport {g : ℝ → ℝ} {A : ℝ} (h : Bump2 g A) : HasCompactSupport g := by
  refine HasCompactSupport.intro (isCompact_Icc (a := 0) (b := A)) fun r hr => ?_
  rcases le_total r 0 with h0 | h0
  · exact h.left r h0
  · refine h.right r (not_lt.mp fun hA => hr ⟨h0, hA.le⟩)

private theorem temperate_of_deriv {f f' : ℝ → ℝ} (hd : ∀ s, HasDerivAt f (f' s) s)
    (hf' : f'.HasTemperateGrowth) {k : ℕ} {C : ℝ} (hb : ∀ s, ‖f s‖ ≤ C * (1 + ‖s‖) ^ k) :
    f.HasTemperateGrowth := by
  refine HasTemperateGrowth.of_fderiv ?_ (fun s => (hd s).differentiableAt) (k := k) (C := C) hb
  have he : fderiv ℝ f = fun s => (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ)
      (E := ℝ)) (f' s) := by
    funext s
    rw [(hd s).hasFDerivAt.fderiv]
    rfl
  rw [he]
  exact (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ)
    (E := ℝ)).hasTemperateGrowth.comp hf'

theorem Bump2.prim2_facts {g : ℝ → ℝ} {A : ℝ} (h : Bump2 g A) :
    ContDiff ℝ ∞ (prim2 g) ∧ (prim2 g).HasTemperateGrowth ∧ (∀ s, 0 ≤ prim2 g s) ∧
      (∀ s, HasDerivAt (prim2 g) (∫ r in (0 : ℝ)..s, g r) s) ∧
      (fun s => ∫ r in (0 : ℝ)..s, g r).HasTemperateGrowth ∧
      ∃ M, 0 ≤ M ∧ ∀ s, |∫ r in (0 : ℝ)..s, g r| ≤ M := by
  have hg := h.smooth
  have hc := h.hasCompactSupport
  have hi : Integrable g := hg.continuous.integrable_of_hasCompactSupport hc
  have hsm : ContDiff ℝ ∞ (prim2 g) := contDiffOn_univ.mp
    (prim2_contDiffOn isOpen_univ ordConnected_univ hg.contDiffOn (mem_univ _))
  have hd (s : ℝ) : HasDerivAt (prim2 g) (∫ r in (0 : ℝ)..s, g r) s :=
    prim2_hasDerivAt isOpen_univ ordConnected_univ hg.continuous.continuousOn (mem_univ _)
      (mem_univ _)
  set M : ℝ := ∫ r, g r with hM
  have hM0 : 0 ≤ M := integral_nonneg h.nonneg
  have hb (s : ℝ) : |∫ r in (0 : ℝ)..s, g r| ≤ M := by
    rw [← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_integral_norm_uIoc.trans ?_
    have he : (fun r => ‖g r‖) = g := funext fun r => Real.norm_of_nonneg (h.nonneg r)
    rw [he]
    exact setIntegral_le_integral hi (Eventually.of_forall h.nonneg)
  have h1 : (fun s => ∫ r in (0 : ℝ)..s, g r).HasTemperateGrowth := by
    refine temperate_of_deriv (f' := g) (fun s => ?_) (hc.hasTemperateGrowth hg)
      (k := 0) (C := M) fun s => ?_
    · exact CompactProfiles.primitive_hasDerivAt isOpen_univ ordConnected_univ
        hg.continuous.continuousOn (mem_univ _) (mem_univ _)
    · rw [pow_zero, mul_one, Real.norm_eq_abs]
      exact hb s
  refine ⟨hsm, temperate_of_deriv hd h1 (k := 1) (C := M) (fun s => ?_), fun s => ?_, hd, h1,
    M, hM0, hb⟩
  · rw [pow_one]
    have h2 : ‖prim2 g s‖ ≤ M * ‖s - 0‖ := by
      have h3 : prim2 g 0 = 0 := by simp [prim2]
      have h4 := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := prim2 g) (fun x _ => (hd x).hasDerivWithinAt)
        (fun x _ => (Real.norm_eq_abs _).le.trans (hb x)) (mem_univ 0) (mem_univ s)
      rwa [h3, sub_zero] at h4
    rw [sub_zero] at h2
    exact h2.trans (mul_le_mul_of_nonneg_left (by linarith [norm_nonneg s]) hM0)
  · rcases le_total 0 s with hs | hs
    · refine intervalIntegral.integral_nonneg hs fun r hr => ?_
      exact mul_nonneg (sub_nonneg.mpr hr.2) (h.nonneg r)
    · have h2 : prim2 g s = 0 := by
        unfold prim2
        refine (intervalIntegral.integral_congr (g := fun _ => 0) fun r hr => ?_).trans
          intervalIntegral.integral_zero
        rw [uIcc_of_ge hs] at hr
        rw [h.left r hr.2, mul_zero]
      rw [h2]

/-! ## The radial extension -/

private noncomputable def gRad (χ : PassProfile (1/4) (1/2)) (t : ℝ) : ℝ :=
  χ.f t * (1 - t ^ 2) ^ (-(3 / 2 : ℝ)) + (1 - χ.f t)

private theorem radialG_eq (χ : PassProfile (1/4) (1/2)) : radialG χ = prim2 (gRad χ) := rfl

private theorem gRad_contDiffOn (χ : PassProfile (1/4) (1/2)) :
    ContDiffOn ℝ ∞ (gRad χ) (Ioi (-1)) := by
  intro t ht
  have ht' : -1 < t := ht
  refine ContDiffAt.contDiffWithinAt ?_
  rcases lt_or_ge t (3 / 4) with h | h
  · have h1 : 1 - t ^ 2 ≠ 0 := by
      have : t ^ 2 < 1 := by nlinarith
      linarith
    have h2 : ContDiffAt ℝ ∞ (fun t : ℝ => 1 - t ^ 2) t :=
      contDiffAt_const.sub (contDiffAt_id.pow 2)
    exact (χ.smooth.contDiffAt.mul (h2.rpow_const_of_ne h1)).add
      (contDiffAt_const.sub χ.smooth.contDiffAt)
  · have h1 : gRad χ =ᶠ[𝓝 t] fun _ => 1 := by
      filter_upwards [Ioi_mem_nhds (show (1 / 2 : ℝ) < t by linarith)] with s hs
      rw [gRad, χ.zero s (le_of_lt hs)]
      ring
    exact contDiffAt_const.congr_of_eventuallyEq h1

private theorem radialG_contDiffOn (χ : PassProfile (1/4) (1/2)) :
    ContDiffOn ℝ ∞ (radialG χ) (Ioi (-1)) :=
  prim2_contDiffOn isOpen_Ioi ordConnected_Ioi (gRad_contDiffOn χ) (by simp)

private theorem radialG_small (χ : PassProfile (1/4) (1/2)) {r : ℝ} (h1 : -(1/4) < r)
    (h2 : r < 1/4) : radialG χ r = 1 - Real.sqrt (1 - r ^ 2) := by
  have hsub : uIcc 0 r ⊆ Ioo (-(1/4) : ℝ) (1/4) :=
    ordConnected_Ioo.uIcc_subset (by constructor <;> norm_num) ⟨h1, h2⟩
  have hpos (x : ℝ) (hx : x ∈ Ioo (-(1/4) : ℝ) (1/4)) : 0 < 1 - x ^ 2 := by
    nlinarith [hx.1, hx.2]
  have hsq (x : ℝ) (hx : x ∈ Ioo (-(1/4) : ℝ) (1/4)) :
      HasDerivAt (fun x => Real.sqrt (1 - x ^ 2)) (-x / Real.sqrt (1 - x ^ 2)) x := by
    have h3 := (((hasDerivAt_pow 2 x).const_sub 1).sqrt (hpos x hx).ne')
    refine h3.congr_deriv ?_
    have := (Real.sqrt_pos.mpr (hpos x hx)).ne'
    field_simp
    ring
  -- the first integral
  have hfirst (x : ℝ) (hx : x ∈ Ioo (-(1/4) : ℝ) (1/4)) :
      ∫ t in (0 : ℝ)..x, gRad χ t = x / Real.sqrt (1 - x ^ 2) := by
    have hsx : uIcc 0 x ⊆ Ioo (-(1/4) : ℝ) (1/4) :=
      ordConnected_Ioo.uIcc_subset (by constructor <;> norm_num) hx
    have hd : ∀ t ∈ uIcc 0 x, HasDerivAt (fun t => t / Real.sqrt (1 - t ^ 2)) (gRad χ t) t := by
      intro t ht
      have ht' := hsx ht
      have hp := hpos t ht'
      have hs0 := (Real.sqrt_pos.mpr hp).ne'
      have h3 := (hasDerivAt_id t).div (hsq t ht') hs0
      refine h3.congr_deriv ?_
      have e1 : gRad χ t = (1 - t ^ 2) ^ (-(3 / 2 : ℝ)) := by
        rw [gRad, χ.one t ht'.2.le]
        ring
      have e2 : (1 - t ^ 2) ^ (-(3 / 2 : ℝ)) =
          (Real.sqrt (1 - t ^ 2) ^ 3)⁻¹ := by
        rw [Real.rpow_neg hp.le, Real.sqrt_eq_rpow, ← Real.rpow_natCast
          ((1 - t ^ 2) ^ (1 / 2 : ℝ)) 3, ← Real.rpow_mul hp.le]
        norm_num
      rw [e1, e2, id_eq]
      have e3 : Real.sqrt (1 - t ^ 2) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt hp.le
      field_simp
      linear_combination e3
    have hi : IntervalIntegrable (gRad χ) volume 0 x := by
      refine ContinuousOn.intervalIntegrable ((gRad_contDiffOn χ).continuousOn.mono ?_)
      intro t ht
      have := (hsx ht).1
      exact mem_Ioi.mpr (by linarith)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
    simp
  have hd : ∀ x ∈ uIcc 0 r, HasDerivAt (radialG χ) (x / Real.sqrt (1 - x ^ 2)) x := by
    intro x hx
    have hx' := hsub hx
    have h3 := prim2_hasDerivAt isOpen_Ioi ordConnected_Ioi (gRad_contDiffOn χ).continuousOn
      (show (0 : ℝ) ∈ Ioi (-1) by simp) (show x ∈ Ioi (-1) from by
        have := hx'.1
        exact mem_Ioi.mpr (by linarith))
    rw [hfirst x hx'] at h3
    rw [radialG_eq]
    exact h3
  have hd' : ∀ x ∈ uIcc 0 r, HasDerivAt (fun x => 1 - Real.sqrt (1 - x ^ 2))
      (x / Real.sqrt (1 - x ^ 2)) x := by
    intro x hx
    refine ((hsq x (hsub hx)).const_sub 1).congr_deriv ?_
    ring
  have hi : IntervalIntegrable (fun x => x / Real.sqrt (1 - x ^ 2)) volume 0 r := by
    refine ContinuousOn.intervalIntegrable ?_
    refine continuousOn_id.div (by fun_prop) fun x hx => ?_
    exact (Real.sqrt_pos.mpr (hpos x (hsub hx))).ne'
  have e1 := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  have e2 := intervalIntegral.integral_eq_sub_of_hasDerivAt hd' hi
  have e3 : radialG χ 0 = 0 := by simp [radialG]
  have e4 : (1 : ℝ) - Real.sqrt (1 - 0 ^ 2) = 0 := by simp
  rw [e3, sub_zero] at e1
  rw [e4, sub_zero] at e2
  rw [← e1, e2]

private theorem radialG_large (χ : PassProfile (1/4) (1/2)) : ∃ c1 c0 : ℝ, ∀ r : ℝ, 1/2 ≤ r →
    radialG χ r = r ^ 2 / 2 + c1 * r + c0 := by
  refine ⟨(∫ t in (0 : ℝ)..(1/2), gRad χ t) - 1/2,
    1/8 - ∫ t in (0 : ℝ)..(1/2), t * gRad χ t, fun r hr => ?_⟩
  have hmem {x : ℝ} (hx : 0 ≤ x) : x ∈ Ioi (-1 : ℝ) := mem_Ioi.mpr (by linarith)
  have hcont := (gRad_contDiffOn χ).continuousOn
  have hi (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : IntervalIntegrable (gRad χ) volume a b :=
    (hcont.mono (ordConnected_Ioi.uIcc_subset (hmem ha) (hmem hb))).intervalIntegrable
  have hi' (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
      IntervalIntegrable (fun t => t * gRad χ t) volume a b :=
    ((continuousOn_id.mul hcont).mono
      (ordConnected_Ioi.uIcc_subset (hmem ha) (hmem hb))).intervalIntegrable
  have hone : EqOn (gRad χ) (fun _ => 1) (uIcc (1/2) r) := by
    intro t ht
    rw [uIcc_of_le hr] at ht
    rw [gRad, χ.zero t ht.1]
    ring
  have hone' : EqOn (fun t => t * gRad χ t) (fun t => t) (uIcc (1/2) r) := fun t ht => by
    simp only [hone ht, mul_one]
  have hr0 : (0 : ℝ) ≤ r := le_trans (by norm_num) hr
  rw [radialG_eq, prim2_eq ordConnected_Ioi hcont (hmem le_rfl) (hmem hr0),
    ← intervalIntegral.integral_add_adjacent_intervals (hi 0 (1/2) le_rfl (by norm_num))
      (hi (1/2) r (by norm_num) hr0),
    ← intervalIntegral.integral_add_adjacent_intervals (hi' 0 (1/2) le_rfl (by norm_num))
      (hi' (1/2) r (by norm_num) hr0),
    intervalIntegral.integral_congr hone, intervalIntegral.integral_congr hone',
    intervalIntegral.integral_const, integral_id, smul_eq_mul]
  ring

/-- The radial extension as a function on a Euclidean space. -/
@[expose] noncomputable def radial {d : ℕ} (χ : PassProfile (1/4) (1/2)) (z : Amb d) : ℝ :=
  radialG χ ‖z‖

theorem contDiff_radial {d : ℕ} (χ : PassProfile (1/4) (1/2)) :
    ContDiff ℝ ∞ (radial (d := d) χ) := by
  refine contDiff_iff_contDiffAt.mpr fun z => ?_
  rcases lt_or_ge ‖z‖ (1/4) with h | h
  · have h1 : radial χ =ᶠ[𝓝 z] fun y : Amb d => 1 - Real.sqrt (1 - ‖y‖ ^ 2) := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds h] with y hy
      exact radialG_small χ (lt_of_lt_of_le (by norm_num) (norm_nonneg y)) hy
    have h2 : 1 - ‖z‖ ^ 2 ≠ 0 := by
      have : ‖z‖ ^ 2 < 1 := by nlinarith [norm_nonneg z]
      linarith
    exact (contDiffAt_const.sub ((contDiffAt_const.sub
      (contDiff_norm_sq ℝ).contDiffAt).sqrt h2)).congr_of_eventuallyEq h1
  · have hz : z ≠ 0 := by
      rintro rfl
      norm_num at h
    have h1 : ContDiffAt ℝ ∞ (radialG χ) ‖z‖ :=
      (radialG_contDiffOn χ).contDiffAt (Ioi_mem_nhds (by linarith [norm_nonneg z]))
    exact h1.comp z (contDiffAt_norm ℝ hz)

/-- The radial function in the variable `1 + r²`. -/
private noncomputable def kRad (χ : PassProfile (1/4) (1/2)) (y : ℝ) : ℝ :=
  if y < 1 + 1/32 then 1 - Real.sqrt (2 - y) else radialG χ (Real.sqrt (y - 1))

private theorem sqrt_lt_quarter {y : ℝ} (h : y < 1 + 1/16) : Real.sqrt (y - 1) < 1/4 := by
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num
  linarith

private theorem kRad_radial (χ : PassProfile (1/4) (1/2)) {y : ℝ} (h : 1 ≤ y) :
    kRad χ y = radialG χ (Real.sqrt (y - 1)) := by
  unfold kRad
  split_ifs with h1
  · rw [radialG_small χ (lt_of_lt_of_le (by norm_num) (Real.sqrt_nonneg _))
      (sqrt_lt_quarter (by linarith)), Real.sq_sqrt (by linarith)]
    congr 2
    ring
  · rfl

private theorem kRad_contDiffOn (χ : PassProfile (1/4) (1/2)) :
    ContDiffOn ℝ ∞ (kRad χ) (Ioi (1/2)) := by
  intro y hy
  refine ContDiffAt.contDiffWithinAt ?_
  rcases lt_or_ge y (1 + 1/48) with h | h
  · have h1 : kRad χ =ᶠ[𝓝 y] fun y => 1 - Real.sqrt (2 - y) := by
      filter_upwards [Iio_mem_nhds (show y < 1 + 1/32 by linarith)] with t ht
      exact ite_eq_left ht
    have h2 : (2 : ℝ) - y ≠ 0 := by linarith
    exact (contDiffAt_const.sub ((contDiffAt_const.sub contDiffAt_id).sqrt h2)
      ).congr_of_eventuallyEq h1
  · have h1 : kRad χ =ᶠ[𝓝 y] fun y => radialG χ (Real.sqrt (y - 1)) := by
      filter_upwards [Ioi_mem_nhds (show 1 < y by linarith)] with t ht
      exact kRad_radial χ (le_of_lt ht)
    have h2 : y - 1 ≠ 0 := by
      have : 0 < y - 1 := by linarith
      exact this.ne'
    have h3 : ContDiffAt ℝ ∞ (radialG χ) (Real.sqrt (y - 1)) :=
      (radialG_contDiffOn χ).contDiffAt (Ioi_mem_nhds
        (lt_of_lt_of_le (by norm_num) (Real.sqrt_nonneg _)))
    have h4 : ContDiffAt ℝ ∞ (fun y : ℝ => radialG χ (Real.sqrt (y - 1))) y :=
      h3.comp y ((contDiffAt_id.sub contDiffAt_const).sqrt h2)
    exact h4.congr_of_eventuallyEq h1

private theorem iteratedDeriv_shift_rpow {y : ℝ} (hy : 2 ≤ y) (a : ℝ) (n : ℕ)
    (ha : a ≤ n) : ‖iteratedDeriv n (fun y : ℝ => (y - 1) ^ a) y‖ ≤
      ‖(descPochhammer ℝ n).eval a‖ := by
  have h1 : 1 ≤ y - 1 := by linarith
  rw [iteratedDeriv_comp_sub_const (f := fun x : ℝ => x ^ a), iteratedDeriv_eq_iterate]
  dsimp only
  rw [Real.iter_deriv_rpow_const, norm_mul]
  refine mul_le_of_le_one_right (norm_nonneg _) ?_
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)]
  exact Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith)

private theorem kRad_bounds (χ : PassProfile (1/4) (1/2)) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ, 3/4 < y → ‖iteratedDeriv n (kRad χ) y‖ ≤ C * (1 + ‖y‖) := by
  obtain ⟨c1, c0, hlarge⟩ := radialG_large χ
  have hco : ContinuousOn (iteratedDeriv n (kRad χ)) (Icc (3/4) 2) := by
    have h1 := (kRad_contDiffOn χ).continuousOn_iteratedDerivWithin (m := n)
      (by exact_mod_cast le_top) isOpen_Ioi.uniqueDiffOn
    refine (h1.congr fun y hy => ?_).mono fun y hy => mem_Ioi.mpr (by linarith [hy.1])
    exact (iteratedDerivWithin_of_isOpen isOpen_Ioi hy).symm
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hco
  -- the explicit form for large `y`
  have hform {y : ℝ} (hy : 2 < y) : kRad χ =ᶠ[𝓝 y]
      fun y => (y - 1) / 2 + c1 * (y - 1) ^ (1/2 : ℝ) + c0 := by
    filter_upwards [Ioi_mem_nhds (show (5/4 : ℝ) < y by linarith)] with t ht
    have ht' : (5/4 : ℝ) < t := ht
    have h1 : (1/2 : ℝ) ≤ Real.sqrt (t - 1) := by
      rw [Real.le_sqrt (by norm_num) (by linarith)]
      norm_num
      linarith
    rw [kRad_radial χ (by linarith), hlarge _ h1, Real.sq_sqrt (by linarith),
      Real.sqrt_eq_rpow]
  have hderiv {y : ℝ} (hy : 2 < y) : deriv (kRad χ) =ᶠ[𝓝 y]
      fun y => 1/2 + (c1 / 2) * (y - 1) ^ (-(1/2) : ℝ) := by
    filter_upwards [Ioi_mem_nhds hy] with t ht
    have ht' : (2 : ℝ) < t := ht
    rw [(hform ht).deriv_eq]
    have h0 : t - 1 ≠ 0 := by
      have : 0 < t - 1 := by linarith
      exact this.ne'
    have h1 := ((hasDerivAt_id t).sub_const 1).rpow_const (p := (1/2 : ℝ)) (Or.inl h0)
    have h2 := ((((hasDerivAt_id t).sub_const 1).div_const 2).add (h1.const_mul c1)).add_const c0
    refine h2.deriv.trans ?_
    norm_num
    ring
  cases n with
  | zero =>
    refine ⟨|M| + 1 + |c1| + |c0|, by positivity, fun y hy => ?_⟩
    have hy0 : (0 : ℝ) ≤ y := by linarith
    have h1 : 1 ≤ 1 + ‖y‖ := by linarith [norm_nonneg y]
    rcases le_or_gt y 2 with h | h
    · refine (hM y ⟨hy.le, h⟩).trans ?_
      refine le_trans ?_ (le_mul_of_one_le_right (by positivity) h1)
      linarith [le_abs_self M, abs_nonneg c1, abs_nonneg c0]
    · rw [iteratedDeriv_zero, (hform h).eq_of_nhds, Real.norm_eq_abs,
        Real.norm_of_nonneg hy0, ← Real.sqrt_eq_rpow]
      have h2 : |(y - 1) / 2| ≤ y := by
        rw [abs_of_nonneg (by linarith)]
        linarith
      have h3 : |c1 * Real.sqrt (y - 1)| ≤ |c1| * y := by
        rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rw [Real.sqrt_le_left hy0]
        nlinarith
      refine (abs_add_three _ _ _).trans ?_
      nlinarith [abs_nonneg M, abs_nonneg c1, abs_nonneg c0, mul_nonneg (abs_nonneg M) hy0,
        mul_nonneg (abs_nonneg c0) hy0]
  | succ m =>
    set P : ℝ := ‖(descPochhammer ℝ m).eval (-(1/2) : ℝ)‖ with hP
    refine ⟨|M| + 1/2 + |c1 / 2| * P + |c1 / 2|, by positivity, fun y hy => ?_⟩
    have h1 : 1 ≤ 1 + ‖y‖ := by linarith [norm_nonneg y]
    refine le_trans ?_ (le_mul_of_one_le_right (by positivity) h1)
    have hPn : 0 ≤ |c1 / 2| * P := mul_nonneg (abs_nonneg _) (norm_nonneg _)
    rcases le_or_gt y 2 with h | h
    · exact (hM y ⟨hy.le, h⟩).trans (by linarith [le_abs_self M, abs_nonneg (c1 / 2)])
    · rw [iteratedDeriv_succ', (hderiv h).iteratedDeriv_eq m]
      cases m with
      | zero =>
        rw [iteratedDeriv_zero]
        have h2 : (y - 1) ^ (-(1/2) : ℝ) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
        have h3 : 0 ≤ (y - 1) ^ (-(1/2) : ℝ) := Real.rpow_nonneg (by linarith) _
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, Real.norm_of_nonneg h3, Real.norm_eq_abs (c1 / 2),
          Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2)]
        have := mul_le_of_le_one_right (abs_nonneg (c1 / 2)) h2
        linarith [abs_nonneg M]
      | succ j =>
        rw [iteratedDeriv_const_add (Nat.succ_pos j), iteratedDeriv_const_mul_field, norm_mul,
          Real.norm_eq_abs (c1 / 2)]
        have h2 := iteratedDeriv_shift_rpow h.le (-(1/2) : ℝ) (j + 1)
          (by
            have : (0 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
            linarith)
        rw [← hP] at h2
        exact (mul_le_mul_of_nonneg_left h2 (abs_nonneg _)).trans
          (by linarith [abs_nonneg M, abs_nonneg (c1 / 2)])

theorem temperate_radial {d : ℕ} (χ : PassProfile (1/4) (1/2)) :
    (radial (d := d) χ).HasTemperateGrowth := by
  have he : radial (d := d) χ = kRad χ ∘ fun z : Amb d => 1 + ‖z‖ ^ 2 := by
    funext z
    have h1 : (1 : ℝ) ≤ 1 + ‖z‖ ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
    rw [Function.comp_apply, kRad_radial χ h1, add_sub_cancel_left,
      Real.sqrt_sq (norm_nonneg _)]
    rfl
  rw [he]
  have ho : IsOpen (Ioi (3/4 : ℝ)) := isOpen_Ioi
  refine HasTemperateGrowth.comp' (t := Ioi (3/4 : ℝ)) ?_ ho.uniqueDiffOn
    ((kRad_contDiffOn χ).mono (Ioi_subset_Ioi (by norm_num))) (fun N => ?_) ?_
  · rintro - ⟨z, rfl⟩
    exact mem_Ioi.mpr (lt_of_lt_of_le (by norm_num) (le_add_of_nonneg_right (sq_nonneg ‖z‖)))
  · choose C hC0 hC using kRad_bounds χ
    refine ⟨1, ∑ n ∈ Finset.range (N + 1), C n, Finset.sum_nonneg fun n _ => hC0 n,
      fun n hn y hy => ?_⟩
    rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin,
      iteratedDerivWithin_of_isOpen ho hy, pow_one]
    refine (hC n y hy).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact Finset.single_le_sum (fun m _ => hC0 m) (Finset.mem_range.mpr (by omega))
  · exact (HasTemperateGrowth.const 1).add (hasTemperateGrowth_norm_sq (Amb d))

/-! ## The cut coordinate -/

theorem contDiff_cutCoord {d : ℕ} (χ : PassProfile (1/32) (1/16)) {τ : ℝ} (hτ : 0 < τ) :
    ContDiff ℝ ∞ (cutCoord (d := d) χ τ) := by
  refine contDiff_iff_contDiffAt.mpr fun z => ?_
  rcases lt_or_ge ‖z‖ (τ / 32) with h | h
  · have h1 : cutCoord χ τ =ᶠ[𝓝 z] (id : Amb d → Amb d) := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds h] with y hy
      have h2 : ‖y‖ / τ ≤ 1/32 := by
        rw [div_le_iff₀ hτ]
        have : ‖y‖ < τ / 32 := hy
        linarith
      rw [cutCoord, χ.one _ h2, one_smul, id_eq]
    exact contDiffAt_id.congr_of_eventuallyEq h1
  · have hz : z ≠ 0 := by
      rintro rfl
      rw [norm_zero] at h
      linarith
    exact (χ.smooth.contDiffAt.comp z ((contDiffAt_norm ℝ hz).div_const τ)).smul contDiffAt_id

theorem hasCompactSupport_cutCoord {d : ℕ} (χ : PassProfile (1/32) (1/16)) {τ : ℝ}
    (hτ : 0 < τ) : HasCompactSupport (cutCoord (d := d) χ τ) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Amb d) (τ / 16)) fun z hz => ?_
  rw [mem_closedBall_zero_iff, not_le] at hz
  have h1 : 1/16 ≤ ‖z‖ / τ := by
    rw [le_div_iff₀ hτ]
    linarith
  rw [cutCoord, χ.zero _ h1, zero_smul]

/-! ## The penalty -/

/-- The density of the regularized penalty. -/
@[expose] noncomputable def penDensity (D : Tests) (χ : PassProfile (2*D.σ^2) (4*D.σ^2))
    (ψ : PassProfile 1 2) (b : ℝ) (M : ℕ) (r : ℝ) : ℝ :=
  χ.f r * deriv (deriv fun r => D.ζ * D.B (D.kpen*D.δ) (Real.sqrt (2*r))) r +
    (if r < 2*D.σ^2 then deriv (deriv D.wall) r * (1-ψ.f (M*(2*D.σ^2-r))) else 0) / b

private theorem pen_primitive (D : Tests) (hD : D.Valid) :
    (fun r => D.ζ * D.B (D.kpen*D.δ) (Real.sqrt (2*r))) =
      fun r => ∫ v in (0 : ℝ)..r,
        D.ζ * (growth (fun v => 1 - D.penProfile.f v) (v / (D.kpen*D.δ)) - 1) := by
  have hs : 0 < D.kpen * D.δ := mul_pos hD.2.1 hD.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hzero (v : ℝ) (hv : v ≤ 0) :
      growth (fun v => 1 - D.penProfile.f v) (v / (D.kpen*D.δ)) - 1 = 0 := by
    rw [CompactProfiles.growth_one D.penProfile
      (le_trans (div_nonpos_of_nonpos_of_nonneg hv hs.le) zero_le_one), sub_self]
  funext r
  rw [intervalIntegral.integral_const_mul]
  congr 1
  unfold Tests.B penalty
  rcases le_total 0 r with hr | hr
  · rw [Real.sq_sqrt (by linarith), show 2 * r / 2 = r by ring]
  · rw [Real.sqrt_eq_zero_of_nonpos (by linarith), zero_pow two_ne_zero, zero_div,
      intervalIntegral.integral_same]
    refine Eq.symm ((intervalIntegral.integral_congr (g := fun _ => 0) fun v hv => ?_).trans
      intervalIntegral.integral_zero)
    rw [uIcc_of_ge hr] at hv
    exact hzero v hv.2

/-- The second derivative of the compact penalty. -/
private theorem pen_second (D : Tests) (hD : D.Valid) :
    deriv (deriv fun r => D.ζ * D.B (D.kpen*D.δ) (Real.sqrt (2*r))) =
      fun r => D.ζ * (growth (fun v => 1 - D.penProfile.f v) (r / (D.kpen*D.δ)) *
        (1 / 4 * ((1 - D.penProfile.f (r / (D.kpen*D.δ))) / (r / (D.kpen*D.δ)))) *
          (D.kpen*D.δ)⁻¹) := by
  set s : ℝ := D.kpen * D.δ with hs
  set k : ℝ → ℝ := growth (fun v => 1 - D.penProfile.f v) with hk
  have hks : ContDiff ℝ ∞ k := CompactProfiles.growth_smooth D.penProfile
  have hcont : Continuous fun v => D.ζ * (k (v / s) - 1) :=
    continuous_const.mul ((hks.continuous.comp (continuous_id.div_const s)).sub
      continuous_const)
  have h1 : deriv (fun r => D.ζ * D.B (D.kpen*D.δ) (Real.sqrt (2*r))) =
      fun r => D.ζ * (k (r / s) - 1) := by
    rw [pen_primitive D hD]
    funext r
    exact (CompactProfiles.primitive_hasDerivAt isOpen_univ ordConnected_univ
      hcont.continuousOn (mem_univ 0) (mem_univ r)).deriv
  rw [h1]
  funext r
  have h2 : HasDerivAt k (k (r / s) * (1 / 4 * ((1 - D.penProfile.f (r / s)) / (r / s))))
      (r / s) := by
    have h3 := ((hks.differentiable (by simp)) (r / s)).hasDerivAt
    rwa [CompactProfiles.growth_deriv D.penProfile] at h3
  have h4 := ((h2.comp r ((hasDerivAt_id r).div_const s)).sub_const 1).const_mul D.ζ
  rw [one_div s] at h4
  exact h4.deriv

theorem bump2_penDensity (D : Tests) (hD : D.Valid) (χ : PassProfile (2*D.σ^2) (4*D.σ^2))
    (ψ : PassProfile 1 2) {b : ℝ} (hb : 0 < b) (M : ℕ) :
    Bump2 (penDensity D χ ψ b M) (4*D.σ^2) := by
  have h2 := pen_second D hD
  have hD' := hD
  obtain ⟨-, hk, hζ, -, -, -, -, -, -, -, hσ, -, -, hδ, hw, -, hconv, hw0, -⟩ := hD
  set s : ℝ := D.kpen * D.δ with hs
  have hs0 : 0 < s := mul_pos hk hδ
  have hσ2 : 0 < D.σ ^ 2 := pow_pos hσ 2
  set f := fun r => D.ζ * D.B (D.kpen*D.δ) (Real.sqrt (2*r)) with hf
  set w : ℝ → ℝ := fun r => if r < 2*D.σ^2 then
    deriv (deriv D.wall) r * (1-ψ.f (M*(2*D.σ^2-r))) else 0 with hwdef
  have hpen : penDensity D χ ψ b M = fun r => χ.f r * deriv (deriv f) r + w r / b := rfl
  -- the compact penalty
  have hfs : ContDiff ℝ ∞ (deriv (deriv f)) := by
    have h1 : ContDiff ℝ ∞ f := by
      rw [hf, pen_primitive D hD']
      have hks := CompactProfiles.growth_smooth D.penProfile
      have hc : ContDiff ℝ ∞ fun v => D.ζ *
          (growth (fun v => 1 - D.penProfile.f v) (v / s) - 1) :=
        contDiff_const.mul ((hks.comp (contDiff_id.div_const s)).sub contDiff_const)
      exact contDiffOn_univ.mp (CompactProfiles.primitive_smoothOn isOpen_univ
        ordConnected_univ hc.contDiffOn (mem_univ _))
    have h3 : ContDiff ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.mp h1).2
    exact (contDiff_infty_iff_deriv.mp h3).2
  have hf0 (r : ℝ) : 0 ≤ deriv (deriv f) r := by
    rw [h2]
    have h1 : 0 ≤ (1 - D.penProfile.f (r / s)) / (r / s) := by
      rcases le_or_gt (r / s) 1 with h | h
      · rw [D.penProfile.one _ h, sub_self, zero_div]
      · exact div_nonneg (sub_nonneg.mpr (D.penProfile.bounds _).2) (by linarith)
    exact mul_nonneg hζ.le (mul_nonneg (mul_nonneg (Real.exp_pos _).le
      (mul_nonneg (by norm_num) h1)) (inv_nonneg.mpr hs0.le))
  have hfl (r : ℝ) (hr : r ≤ 0) : deriv (deriv f) r = 0 := by
    rw [h2]
    have h1 : r / s ≤ 1 := le_trans (div_nonpos_of_nonpos_of_nonneg hr hs0.le) zero_le_one
    dsimp only
    rw [D.penProfile.one _ h1]
    simp
  -- the wall
  have hwalls : ContDiffOn ℝ ∞ (deriv (deriv D.wall)) (Iio (2 * D.σ ^ 2)) := by
    have h1 := (contDiffOn_infty_iff_deriv_of_isOpen isOpen_Iio).mp hw
    exact ((contDiffOn_infty_iff_deriv_of_isOpen isOpen_Iio).mp h1.2).2
  have hM0 : (0 : ℝ) < M + 1 := by positivity
  have hwzero (r : ℝ) (hr : 2 * D.σ ^ 2 - (M + 1 : ℝ)⁻¹ < r) : w r = 0 := by
    simp only [hwdef]
    split_ifs with h
    · have h1 : (M : ℝ) * (2 * D.σ ^ 2 - r) ≤ 1 := by
        have h3 : 2 * D.σ ^ 2 - r ≤ (M + 1 : ℝ)⁻¹ := by linarith
        refine (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)).trans ?_
        rw [← div_eq_mul_inv, div_le_one hM0]
        linarith
      rw [ψ.one _ h1, sub_self, mul_zero]
    · rfl
  have hws : ContDiff ℝ ∞ w := by
    refine contDiff_iff_contDiffAt.mpr fun r => ?_
    rcases lt_or_ge r (2 * D.σ ^ 2) with h | h
    · have h1 : w =ᶠ[𝓝 r] fun r => deriv (deriv D.wall) r * (1-ψ.f (M*(2*D.σ^2-r))) := by
        filter_upwards [Iio_mem_nhds h] with t ht
        exact ite_eq_left ht
      refine ContDiffAt.congr_of_eventuallyEq ?_ h1
      refine (hwalls.contDiffAt (Iio_mem_nhds h)).mul (contDiffAt_const.sub ?_)
      exact ψ.smooth.contDiffAt.comp r
        (contDiffAt_const.mul (contDiffAt_const.sub contDiffAt_id))
    · have h1 : w =ᶠ[𝓝 r] fun _ => 0 := by
        have h3 : 2 * D.σ ^ 2 - (M + 1 : ℝ)⁻¹ < r := by
          have := inv_pos.mpr hM0
          linarith
        filter_upwards [Ioi_mem_nhds h3] with t ht using hwzero t ht
      exact contDiffAt_const.congr_of_eventuallyEq h1
  have hw0' (r : ℝ) : 0 ≤ w r := by
    simp only [hwdef]
    split_ifs with h
    · refine mul_nonneg ?_ (sub_nonneg.mpr (ψ.bounds _).2)
      have h1 : MonotoneOn (deriv D.wall) (Iio (2 * D.σ ^ 2)) :=
        hconv.monotoneOn_deriv fun x hx =>
          (hw.contDiffAt (Iio_mem_nhds hx)).differentiableAt (by simp)
      have h3 := h1.derivWithin_nonneg (x := r)
      rwa [derivWithin_of_isOpen isOpen_Iio h] at h3
    · exact le_rfl
  have hwl (r : ℝ) (hr : r ≤ 0) : w r = 0 := by
    have h1 : r < D.σ ^ 2 / 2 := lt_of_le_of_lt hr (by positivity)
    have h3 : D.wall =ᶠ[𝓝 r] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds h1] with t ht using hw0 t (le_of_lt ht)
    have h4 : deriv (deriv D.wall) r = 0 := by
      rw [h3.deriv.deriv_eq]
      simp
    simp [hwdef, h4]
  have hwr (r : ℝ) (hr : 4 * D.σ ^ 2 ≤ r) : w r = 0 :=
    ite_eq_right (not_lt.mpr (by linarith))
  rw [hpen]
  refine ⟨(χ.smooth.mul hfs).add (hws.div_const b), fun r => ?_, fun r hr => ?_,
    fun r hr => ?_⟩
  · exact add_nonneg (mul_nonneg (χ.bounds r).1 (hf0 r)) (div_nonneg (hw0' r) hb.le)
  · rw [hfl r hr, hwl r hr, mul_zero, zero_div, add_zero]
  · rw [χ.zero r hr, hwr r hr, zero_mul, zero_div, add_zero]

theorem penalty_eq (D : Tests) (hD : D.Valid) (χ : PassProfile (2*D.σ^2) (4*D.σ^2))
    (ψ : PassProfile 1 2) {b : ℝ} (hb : 0 < b) (M : ℕ) (s : ℝ) :
    penExtension D χ s + wallApprox D ψ M s / b = prim2 (penDensity D χ ψ b M) s := by
  set f := fun r => D.ζ * D.B (D.kpen*D.δ) (Real.sqrt (2*r)) with hf
  set w : ℝ → ℝ := fun r => if r < 2*D.σ^2 then
    deriv (deriv D.wall) r * (1-ψ.f (M*(2*D.σ^2-r))) else 0 with hwdef
  have h1 : penExtension D χ s = prim2 (fun r => χ.f r * deriv (deriv f) r) s := by
    unfold penExtension prim2
    exact intervalIntegral.integral_congr fun r _ => by
      dsimp only
      ring
  have h2 : wallApprox D ψ M s = prim2 w s := rfl
  have hc1 : Continuous fun r => χ.f r * deriv (deriv f) r := by
    have h3 : (fun r => χ.f r * deriv (deriv f) r) = penDensity D χ ψ 1 0 := by
      funext r
      have h4 : ψ.f ((0 : ℕ) * (2*D.σ^2-r)) = 1 := by
        rw [Nat.cast_zero, zero_mul, ψ.one 0 zero_le_one]
      simp only [penDensity, h4, sub_self, mul_zero, ite_self, zero_div, add_zero, hf]
    rw [h3]
    exact (bump2_penDensity D hD χ ψ one_pos 0).smooth.continuous
  have hc2 : Continuous w := by
    have h3 : w = fun r => (penDensity D χ ψ b M r - χ.f r * deriv (deriv f) r) * b := by
      funext r
      have : penDensity D χ ψ b M r = χ.f r * deriv (deriv f) r + w r / b := rfl
      rw [this, add_sub_cancel_left, div_mul_cancel₀ _ hb.ne']
    rw [h3]
    exact ((bump2_penDensity D hD χ ψ hb M).smooth.continuous.sub hc1).mul continuous_const
  have i1 : IntervalIntegrable (fun r => (s - r) * (χ.f r * deriv (deriv f) r)) volume 0 s :=
    ((continuous_const.sub continuous_id).mul hc1).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun r => (s - r) * w r / b) volume 0 s :=
    (((continuous_const.sub continuous_id).mul hc2).div_const b).intervalIntegrable _ _
  rw [h1, h2]
  unfold prim2
  rw [← intervalIntegral.integral_div, ← intervalIntegral.integral_add i1 i2]
  refine intervalIntegral.integral_congr fun r _ => ?_
  have : penDensity D χ ψ b M r = χ.f r * deriv (deriv f) r + w r / b := rfl
  rw [this]
  ring

end SigmaModel.GradCompactLift
