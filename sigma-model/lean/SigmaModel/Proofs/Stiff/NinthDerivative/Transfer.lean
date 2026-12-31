module

public import SigmaModel.Statements.Stiff.Regular
public import SigmaModel.Proofs.Stiff.WallLimit.Change
public import SigmaModel.Proofs.Stiff.DiskCovariance.Profiles
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The wall moments under the regular integrand (P2:L2540, L2602, L2697)

`RegularNinthDerivative.Stmt` assumes a moment bound of order twenty for the wall factors under
the Gibbs laws of the potentials `WM`. Here the wall index is removed: the same bound holds for
the hard wall under the regular integrand on the sphere (dominated convergence for the partition
functions, Fatou for the moments, and the graph coordinates of the product sphere measure).
-/

public section

open MeasureTheory Filter Set Metric
open SigmaModel.Compact SigmaModel.Stiff SigmaModel.Pred SigmaModel.ConditionalWallLimit
open scoped Topology ENNReal NNReal

namespace SigmaModel.RegularNinthDerivative

noncomputable section

/-! ## The approximate wall -/

/-- The wall below the wall point, and zero beyond. -/
@[expose] def wallAt (D : Tests) (s : ℝ) : ℝ := if s < 2 * D.σ ^ 2 then D.wall s else 0

theorem wallApprox_of_nonpos {D : Tests} (hD : D.Valid) (ψ : PassProfile 1 2) (m : ℕ) {s : ℝ}
    (hs : s ≤ 0) : wallApprox D ψ m s = 0 := by
  have hF := wallFacts hD
  have h0 : (0 : ℝ) < D.σ ^ 2 / 2 := by
    have := pow_pos hF.sigma 2
    positivity
  rw [ConditionalWallLimit.wallApprox_eq]
  unfold prim
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)), intervalIntegral.integral_zero]
  intro t ht
  rw [uIcc_of_ge hs] at ht
  simp only [wallWeight_zero_of_small hF ψ m (ht.2.trans_lt h0), mul_zero]

theorem wallApprox_nonneg' {D : Tests} (hD : D.Valid) (ψ : PassProfile 1 2) (m : ℕ) (s : ℝ) :
    0 ≤ wallApprox D ψ m s := by
  rcases le_total 0 s with hs | hs
  · exact DiskCovariance.wallApprox_nonneg hD ψ m hs
  · rw [wallApprox_of_nonpos hD ψ m hs]

theorem wallApprox_continuous {D : Tests} (hD : D.Valid) (ψ : PassProfile 1 2) (m : ℕ) :
    Continuous (wallApprox D ψ m) :=
  (prim_contDiff (wallWeight_contDiff (wallFacts hD) ψ m)).continuous

theorem wallApprox_mono {D : Tests} (hD : D.Valid) (ψ : PassProfile 1 2) {m m' : ℕ}
    (h : m ≤ m') (s : ℝ) : wallApprox D ψ m s ≤ wallApprox D ψ m' s := by
  have hF := wallFacts hD
  rcases le_total s 0 with hs | hs
  · rw [wallApprox_of_nonpos hD ψ m hs, wallApprox_of_nonpos hD ψ m' hs]
  refine DiskCovariance.remainder_le (wallWeight_contDiff hF ψ m).continuous.continuousOn
    (wallWeight_contDiff hF ψ m').continuous.continuousOn hs fun r _ => ?_
  unfold wallWeight
  split_ifs with hr
  · refine mul_le_mul_of_nonneg_left (sub_le_sub_left (ψ.anti ?_) _) (wall2_nonneg hF hr)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by linarith)
  · exact le_rfl

theorem wallAt_nonneg {D : Tests} (hD : D.Valid) (s : ℝ) : 0 ≤ wallAt D s := by
  unfold wallAt
  split_ifs with h
  · have hF := wallFacts hD
    rcases le_total 0 s with hs | hs
    · rw [← wall_taylor hF hs h]
      refine intervalIntegral.integral_nonneg hs fun t ht => ?_
      exact mul_nonneg (sub_nonneg.2 ht.2) (wall2_nonneg hF (ht.2.trans_lt h))
    · have h0 : (0 : ℝ) < D.σ ^ 2 / 2 := by
        have := pow_pos hF.sigma 2
        positivity
      rw [hF.zero s (hs.trans h0.le)]
  · exact le_rfl

theorem measurable_wallAt {D : Tests} (hD : D.Valid) : Measurable (wallAt D) := by
  have hF := wallFacts hD
  have h : wallAt D = (Iio (2 * D.σ ^ 2)).piecewise D.wall (fun _ => 0) := by
    funext s
    simp [wallAt, piecewise]
  rw [h]
  exact ContinuousOn.measurable_piecewise hF.smooth.continuousOn continuousOn_const
    measurableSet_Iio

/-! ## Sphere points near a centre -/

/-- A unit vector close to the base point lies in its open hemisphere. -/
theorem inner_pos_of_close {n : ℕ} {T q : Amb n} (hT : ‖T‖ = 1) (hq : ‖q‖ = 1)
    (h : ‖q - T‖ < 1) : 0 < inner ℝ T q := by
  have h1 := norm_sub_sq_real q T
  rw [hq, hT, real_inner_comm] at h1
  nlinarith [norm_nonneg (q - T)]

variable {g : Grid} {d : ℕ}

/-- The extended half chord of the wall at the site `x`. -/
@[expose] def siteChord (D : ConditionalData g d) (V : Config g.Y (d+1)) (E : Frame d g.X)
    (x : g.X) (z : EuclidCoords g.X d) : ℝ :=
  radialChord D.radial (euclidSite z x) (D.centreCoord V E x)

theorem continuous_euclidSite (x : g.X) :
    Continuous fun z : EuclidCoords g.X d => euclidSite z x :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun a => continuous_apply (x, a))

theorem continuous_siteChord (D : ConditionalData g d) (V : Config g.Y (d+1)) (E : Frame d g.X)
    (x : g.X) : Continuous (siteChord D V E x) := by
  have hc := continuous_euclidSite (d := d) x
  have hG : Continuous fun z : EuclidCoords g.X d => radialG D.radial ‖euclidSite z x‖ :=
    (radialG_continuousOn D.radial).comp_continuous hc.norm fun z => norm_nonneg _
  exact (continuous_const.add (continuous_const.mul hG)).sub (continuous_const.inner hc)

/-- The data at one coarse field with a frame. -/
structure Base (D : ConditionalData g d) (V : Config g.Y (d+1)) (E : Frame d g.X) : Prop where
  valid : D.tests.Valid
  frame : Stiff.IsFrame (D.pred V) E
  sigma_small : D.tests.σ < 1/100
  b_pos : 0 < D.b
  close : ∀ x, ‖(D.centres V x : Amb (d+1)) - D.pred V x‖ + 2 * D.tests.σ < D.tests.τ / 32
  support : ∀ q, (∀ x, residualChord q (D.centres V) x ≤ 2 * D.tests.σ) → q ∈ chart D.tests.τ
  positive : ∀ q ∈ chart D.tests.τ, 0 < D.Z (q, V)

namespace Base

variable {D : ConditionalData g d} {V : Config g.Y (d+1)} {E : Frame d g.X}

theorem tau_pos (h : Base D V E) : 0 < D.tests.τ := h.valid.2.2.2.2.1
theorem tau_lt (h : Base D V E) : D.tests.τ < 1 := h.valid.2.2.2.2.2.1
theorem sigma_pos (h : Base D V E) : 0 < D.tests.σ := h.valid.2.2.2.2.2.2.2.2.2.2.1
theorem kd_pos (h : Base D V E) : 0 < D.tests.kpen * D.tests.δ :=
  mul_pos h.valid.2.1 h.valid.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem norm_pred (h : Base D V E) (x : g.X) : ‖D.pred V x‖ = 1 := (h.frame x).1

theorem centre_sub (h : Base D V E) (x : g.X) :
    ‖(D.centres V x : Amb (d+1)) - D.pred V x‖ < 1/32 := by
  have h1 := h.close x
  have h2 := h.sigma_pos
  have h3 := h.tau_lt
  linarith

/-- The spin with the uncut tangent coordinate. -/
theorem spin_facts (h : Base D V E) (x : g.X) {u : Amb d} (hu : ‖u‖ < 1) :
    ‖spinAt (D.pred V x) (E x) u‖ = 1 ∧ ‖u‖ ≤ ‖spinAt (D.pred V x) (E x) u - D.pred V x‖ ∧
      ‖spinAt (D.pred V x) (E x) u - (D.centres V x : Amb (d+1))‖ ^ 2 / 2 =
        1 - Real.sqrt (1 - ‖D.centreCoord V E x‖ ^ 2) *
          Real.sqrt (1 - ‖u‖ ^ 2) - inner ℝ (D.centreCoord V E x) u ∧
      ‖D.centreCoord V E x‖ ≤ ‖(D.centres V x : Amb (d+1)) - D.pred V x‖ := by
  obtain ⟨hT, ⟨e, he⟩, horth⟩ := h.frame x
  set T := D.pred V x with hTdef
  set S : Amb (d+1) := (D.centres V x : Amb (d+1)) with hSdef
  have hS : ‖S‖ = 1 := mem_sphere_zero_iff_norm.1 (D.centres V x).2
  have horth' (a : Amb d) : inner ℝ T (e a) = 0 := by
    rw [← show E x a = e a from congrFun he a]
    exact horth a
  have hcoord (a : Amb d) : inner ℝ (D.centreCoord V E x) a = inner ℝ (e a) S := by
    have h1 : D.centreCoord V E x = (ContinuousLinearMap.adjoint e.toContinuousLinearMap) S := by
      refine PiLp.ext fun k => ?_
      have h2 : ((ContinuousLinearMap.adjoint e.toContinuousLinearMap) S) k =
          inner ℝ (EuclideanSpace.single k (1 : ℝ))
            ((ContinuousLinearMap.adjoint e.toContinuousLinearMap) S) := by
        rw [EuclideanSpace.inner_single_left]
        simp
      rw [h2, ContinuousLinearMap.adjoint_inner_right]
      change inner ℝ (E x (WithLp.toLp 2 (Pi.single k 1))) S = _
      rw [he]
      rfl
    rw [h1, ContinuousLinearMap.adjoint_inner_left, real_inner_comm]
    rfl
  set c := D.centreCoord V E x with hc
  set a := inner ℝ T S with ha
  -- the decomposition of the centre
  have hperp : inner ℝ T (S - a • T) = 0 := by
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hT, ha]
    ring
  have hcS : ‖c‖ ^ 2 = inner ℝ (e c) S := by
    rw [← hcoord, real_inner_self_eq_norm_sq]
  have hcle : ‖c‖ ≤ ‖S - T‖ := by
    have h1 : inner ℝ (e c) (S - T) = ‖c‖ ^ 2 := by
      rw [inner_sub_right, ← hcS, real_inner_comm, horth', sub_zero]
    have h2 := real_inner_le_norm (e c) (S - T)
    rw [h1, e.norm_map, sq] at h2
    rcases (norm_nonneg c).eq_or_lt with h0 | h0
    · rw [← h0]
      exact norm_nonneg _
    · exact le_of_mul_le_mul_left h2 h0
  have hST : ‖S - T‖ < 1/32 := h.centre_sub x
  have hapos : 0 < a := by
    have h1 := norm_sub_sq_real S T
    rw [hS, hT, real_inner_comm] at h1
    nlinarith [norm_nonneg (S - T)]
  have hsu : 0 ≤ 1 - ‖u‖ ^ 2 := by nlinarith [norm_nonneg u]
  have hnorm : ‖spinAt T (E x) u‖ = 1 := by
    have h1 : ‖spinAt T (E x) u‖ ^ 2 = 1 := by
      rw [spinAt, he, norm_add_sq_real, real_inner_smul_left, horth', norm_smul, hT, e.norm_map,
        mul_one, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hsu]
      ring
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h1
  have htan : ‖u‖ ≤ ‖spinAt T (E x) u - T‖ := by
    have h1 : inner ℝ (e u) (spinAt T (E x) u - T) = ‖u‖ ^ 2 := by
      rw [spinAt, he, inner_sub_right, inner_add_right, real_inner_smul_right,
        real_inner_comm T, horth', real_inner_self_eq_norm_sq, e.norm_map]
      ring
    have h2 := real_inner_le_norm (e u) (spinAt T (E x) u - T)
    rw [h1, e.norm_map, sq] at h2
    rcases (norm_nonneg u).eq_or_lt with h0 | h0
    · rw [← h0]
      exact norm_nonneg _
    · exact le_of_mul_le_mul_left h2 h0
  refine ⟨hnorm, htan, ?_, hcle⟩
  have ha2 : Real.sqrt (1 - ‖c‖ ^ 2) = a := by
    -- the centre has no component off the tangent frame and the base point
    have hdim : S = a • T + e c := by
      have hrange : ∀ w : Amb (d+1), inner ℝ T w = 0 → ∃ y : Amb d, e y = w := by
        intro w hw
        have hT0 : T ≠ 0 := by
          intro h0
          rw [h0, norm_zero] at hT
          exact zero_ne_one hT
        have : Fact (Module.finrank ℝ (Amb (d+1)) = d + 1) :=
          ⟨finrank_euclideanSpace_fin⟩
        have hle : LinearMap.range e.toLinearMap ≤ (ℝ ∙ T)ᗮ := by
          rintro _ ⟨y, rfl⟩
          exact Submodule.mem_orthogonal_singleton_iff_inner_right.2 (horth' y)
        have heq : LinearMap.range e.toLinearMap = (ℝ ∙ T)ᗮ := by
          refine Submodule.eq_of_le_of_finrank_eq hle ?_
          rw [LinearMap.finrank_range_of_inj (f := e.toLinearMap) e.injective,
            Submodule.finrank_orthogonal_span_singleton (n := d) hT0, finrank_euclideanSpace_fin]
        have : w ∈ LinearMap.range e.toLinearMap := by
          rw [heq]
          exact Submodule.mem_orthogonal_singleton_iff_inner_right.2 hw
        exact this
      obtain ⟨y, hy⟩ := hrange _ hperp
      have hyc : y = c := by
        refine ext_inner_right ℝ fun a' => ?_
        rw [hcoord, ← e.inner_map_map y a', hy, inner_sub_left, real_inner_smul_left, horth',
          mul_zero, sub_zero, real_inner_comm]
      rw [← hyc, hy]
      abel
    have h1 : a ^ 2 + ‖c‖ ^ 2 = 1 := by
      have h2 := congrArg (fun w => ‖w‖ ^ 2) hdim
      simp only [norm_add_sq_real, real_inner_smul_left, horth', mul_zero, add_zero,
        norm_smul, hT, mul_one, e.norm_map, hS, one_pow] at h2
      rw [Real.norm_of_nonneg hapos.le] at h2
      linarith
    rw [show 1 - ‖c‖ ^ 2 = a ^ 2 by linarith, Real.sqrt_sq hapos.le]
  have hin : inner ℝ (spinAt T (E x) u) S =
      Real.sqrt (1 - ‖u‖ ^ 2) * a + inner ℝ c u := by
    rw [spinAt, he, inner_add_left, real_inner_smul_left, hcoord]
  have h3 := norm_sub_sq_real (spinAt T (E x) u) S
  rw [hnorm, hS, hin] at h3
  rw [h3, ha2]
  ring

/-- For small coordinates the extended half chord is half the squared chord. -/
theorem siteChord_eq (h : Base D V E) (x : g.X) {z : EuclidCoords g.X d}
    (hz : ‖euclidSite z x‖ ≤ 1/4) :
    siteChord D V E x z = ‖spinAt (D.pred V x) (E x) (euclidSite z x) -
      (D.centres V x : Amb (d+1))‖ ^ 2 / 2 := by
  have hu : ‖euclidSite z x‖ < 1 := by linarith
  have hG := DiskCovariance.radialG_eq D.radial (norm_nonneg (euclidSite z x)) hz
  rw [(h.spin_facts x hu).2.2.1, siteChord, radialChord, hG]
  ring

/-- A wall-finite coordinate is below the truncation radius. -/
theorem small_of_siteChord (h : Base D V E) (x : g.X) {z : EuclidCoords g.X d}
    (hz : siteChord D V E x z < 2 * D.tests.σ ^ 2) : ‖euclidSite z x‖ ≤ D.tests.τ / 32 := by
  set u := euclidSite z x with hudef
  set c := D.centreCoord V E x with hcdef
  have hσ := h.sigma_pos
  have hσ1 := h.sigma_small
  have hτ1 := h.tau_lt
  have hcle : ‖c‖ ≤ ‖(D.centres V x : Amb (d+1)) - D.pred V x‖ :=
    (h.spin_facts x (u := 0) (by simp)).2.2.2
  have hcl := h.close x
  have hc32 : ‖c‖ < 1/32 := hcle.trans_lt (h.centre_sub x)
  have hsmall : ‖u‖ ≤ 1/4 := by
    by_contra hn
    push Not at hn
    have hG14 : radialG D.radial (1/4) ≤ radialG D.radial ‖u‖ :=
      DiskCovariance.radialG_mono D.radial (by norm_num) hn.le
    -- the radial function grows at least quadratically
    have hquad : ‖u‖ ^ 2 / 2 ≤ radialG D.radial ‖u‖ := sq_le_radialG D.radial (norm_nonneg u)
    have hs : 1/128 ≤ siteChord D V E x z := by
      have ha1 : Real.sqrt (1 - ‖c‖ ^ 2) ≤ 1 :=
        Real.sqrt_le_one.2 (by nlinarith [sq_nonneg ‖c‖])
      have ha0 : 1/2 ≤ Real.sqrt (1 - ‖c‖ ^ 2) := by
        rw [Real.le_sqrt (by norm_num) (by nlinarith [norm_nonneg c])]
        nlinarith [norm_nonneg c]
      have hinner := real_inner_le_norm c u
      have hG0 : 0 ≤ radialG D.radial ‖u‖ :=
        DiskCovariance.radialG_nonneg D.radial (norm_nonneg u)
      change 1/128 ≤ 1 - Real.sqrt (1 - ‖c‖ ^ 2) +
        Real.sqrt (1 - ‖c‖ ^ 2) * radialG D.radial ‖u‖ - inner ℝ c u
      have h1 : (1/2) * radialG D.radial ‖u‖ ≤
          Real.sqrt (1 - ‖c‖ ^ 2) * radialG D.radial ‖u‖ :=
        mul_le_mul_of_nonneg_right ha0 hG0
      have h2 : ‖c‖ * ‖u‖ ≤ (1/32) * ‖u‖ :=
        mul_le_mul_of_nonneg_right hc32.le (norm_nonneg u)
      have h3 : ‖u‖ / 16 ≤ ‖u‖ ^ 2 / 4 := by nlinarith only [hn]
      linarith only [h1, h2, h3, hquad, hn, hinner, ha1]
    have hb : D.tests.σ ^ 2 < 1/1000 := by nlinarith only [hσ, hσ1]
    linarith only [hs, hz, hb]
  have hsq := h.siteChord_eq x (z := z) hsmall
  set p := spinAt (D.pred V x) (E x) u with hp
  set S : Amb (d+1) := (D.centres V x : Amb (d+1)) with hS
  have hchord : ‖p - S‖ < 2 * D.tests.σ := by
    have h1 : ‖p - S‖ ^ 2 < (2 * D.tests.σ) ^ 2 := by
      nlinarith only [hsq, hz]
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) h1
  have htan := (h.spin_facts x (u := u) (by linarith)).2.1
  have h2 := norm_sub_le_norm_sub_add_norm_sub p S (D.pred V x)
  linarith

/-- A spin configuration within the wall chord of the centres lies in the hemispheres. -/
theorem hemisphere (h : Base D V E) (q : Config g.X (d+1))
    (hq : ∀ x, residualChord q (D.centres V) x < 2 * D.tests.σ) (x : g.X) :
    ‖(q x : Amb (d+1)) - D.pred V x‖ < D.tests.τ / 32 ∧
      0 < inner ℝ (D.pred V x) (q x : Amb (d+1)) := by
  have h1 := norm_sub_le_norm_sub_add_norm_sub (q x : Amb (d+1)) (D.centres V x : Amb (d+1))
    (D.pred V x)
  have h2 := h.close x
  have h3 : ‖(q x : Amb (d+1)) - (D.centres V x : Amb (d+1))‖ < 2 * D.tests.σ := hq x
  have h4 : ‖(q x : Amb (d+1)) - D.pred V x‖ < D.tests.τ / 32 := by linarith
  have h5 := h.tau_lt
  exact ⟨h4, inner_pos_of_close (h.norm_pred x) (mem_sphere_zero_iff_norm.1 (q x).2)
    (by linarith)⟩

end Base

/-! ## The limit of the wall index -/

/-- The regular integrand, cut to the fine chart. -/
@[expose] def cutIntegrand (D : ConditionalData g d) (V : Config g.Y (d+1))
    (q : Config g.X (d+1)) : ℝ :=
  (chart D.tests.τ).indicator
    (fun q => g.regularIntegrand D.φ D.tests D.b D.incoming.U D.centres D.Z q V) q

/-- The wall factor of one site. -/
@[expose] def wallFactor (D : ConditionalData g d) (V : Config g.Y (d+1)) (x : g.X)
    (q : Config g.X (d+1)) : ℝ :=
  1 + wallAt D.tests (residualChord q (D.centres V) x ^ 2 / 2)

/-- The potential at wall index zero, with the other wall indices added. -/
theorem WM_eq (D : ConditionalData g d) (V : Config g.Y (d+1)) (E : Frame d g.X) (N : ℕ)
    (z : EuclidCoords g.X d) :
    D.WM V E N z = D.WM V E 0 z +
      (∑ x, wallApprox D.tests D.wallCut N (siteChord D V E x z)) / D.b := by
  simp only [ConditionalData.WM, ConditionalData.J, Pi.add_apply,
    DiskCovariance.wallApprox_zero, zero_div, add_zero, Finset.sum_add_distrib, Finset.sum_div,
    siteChord]
  ring

theorem exp_WM_eq {D : ConditionalData g d} (hb : 0 < D.b) (V : Config g.Y (d+1))
    (E : Frame d g.X) (N : ℕ) (z : EuclidCoords g.X d) :
    Real.exp (-D.b * D.WM V E N z) = Real.exp (-D.b * D.WM V E 0 z) *
      Real.exp (-∑ x, wallApprox D.tests D.wallCut N (siteChord D V E x z)) := by
  rw [WM_eq D V E N z, ← Real.exp_add]
  congr 1
  field_simp
  ring

/-- At a wall-finite coordinate the limit is the regular integrand with the density of the
graph coordinates. -/
theorem limit_eq {D : ConditionalData g d} {V : Config g.Y (d+1)} {E : Frame d g.X}
    (h : Base D V E) {z : EuclidCoords g.X d}
    (hz : ∀ x, siteChord D V E x z < 2 * D.tests.σ ^ 2) (p : Config g.X (d+1))
    (hp : ∀ x, (p x : Amb (d+1)) = spinAt (D.pred V x) (E x) (euclidSite z x)) :
    Real.exp (-D.b * D.WM V E 0 z) *
        Real.exp (-∑ x, D.tests.wall (siteChord D V E x z)) =
      cutIntegrand D V p * ∏ x, (Real.sqrt (1 - ‖euclidSite z x‖ ^ 2))⁻¹ := by
  have hτ := h.tau_pos
  have hτ1 := h.tau_lt
  have hu (x : g.X) : ‖euclidSite z x‖ ≤ D.tests.τ / 32 := h.small_of_siteChord x (hz x)
  have hu1 (x : g.X) : ‖euclidSite z x‖ ≤ 1/4 := (hu x).trans (by linarith)
  have hcut (x : g.X) :
      cutCoord D.trunc D.tests.τ (euclidSite z x) = euclidSite z x := by
    have h1 : ‖euclidSite z x‖ / D.tests.τ ≤ 1/32 := by
      rw [div_le_iff₀ hτ]
      linarith [hu x]
    rw [cutCoord, D.trunc.one _ h1, one_smul]
  have hq : D.q V E z = fun x => (p x : Amb (d+1)) := by
    funext x
    rw [ConditionalData.q, hcut, hp]
  have hs (x : g.X) : siteChord D V E x z = residualChord p (D.centres V) x ^ 2 / 2 := by
    rw [h.siteChord_eq x (hu1 x), residualChord, hp]
  have hchord (x : g.X) : residualChord p (D.centres V) x < 2 * D.tests.σ := by
    have h1 := hz x
    rw [hs] at h1
    have h2 : residualChord p (D.centres V) x ^ 2 < (2 * D.tests.σ) ^ 2 := by linarith
    exact lt_of_pow_lt_pow_left₀ 2 (by linarith [h.sigma_pos]) h2
  have hchart : p ∈ chart D.tests.τ := h.support p fun x => (hchord x).le
  have hZ := h.positive p hchart
  have hsqrt (x : g.X) : residualChord p (D.centres V) x =
      Real.sqrt (2 * siteChord D V E x z) := by
    rw [hs, show 2 * (residualChord p (D.centres V) x ^ 2 / 2) =
      residualChord p (D.centres V) x ^ 2 by ring, Real.sqrt_sq]
    exact norm_nonneg _
  have hs0 (x : g.X) : 0 ≤ siteChord D V E x z := by
    rw [hs]
    positivity
  have hpen (x : g.X) : penExtension D.tests D.penCut (siteChord D V E x z) =
      D.tests.ζ * D.tests.B (D.tests.kpen * D.tests.δ) (residualChord p (D.centres V) x) := by
    rw [DiskCovariance.penExtension_eq h.kd_pos D.penCut (hs0 x) (hz x).le, hsqrt]
  have hwall (x : g.X) : D.tests.ξ (residualChord p (D.centres V) x) =
      Real.exp (-D.tests.wall (siteChord D V E x z)) := by
    have h1 := hz x
    rw [hs] at h1 ⊢
    rw [Tests.ξ, ite_eq_left h1]
  -- the potential at wall index zero
  have hW : D.WM V E 0 z = D.incoming.U p + g.Wzero D.φ p V +
      (∑ x, Real.log (1 - ‖euclidSite z x‖ ^ 2)) / (2 * D.b) +
      (-Real.log (D.Z (p, V)) / D.b +
        ∑ x, penExtension D.tests D.penCut (siteChord D V E x z)) := by
    have hquad : (fun x => cutCoord D.trunc D.tests.τ (euclidSite z x)) = euclidSite z :=
      funext hcut
    simp only [ConditionalData.WM, ConditionalData.W, ConditionalData.J, Pi.add_apply,
      DiskCovariance.wallApprox_zero, zero_div, add_zero, hcut, hq, siteChord]
    rw [CompactLocalCentres.normalizedExtension_coe
        (fun q => D.incoming.U q + g.Wzero D.φ q V) p,
      CompactLocalCentres.normalizedExtension_coe (fun q => D.Z (q, V)) p]
    ring
  have hroot (x : g.X) : Real.exp (-(Real.log (1 - ‖euclidSite z x‖ ^ 2)) / 2) =
      (Real.sqrt (1 - ‖euclidSite z x‖ ^ 2))⁻¹ := by
    have h0 : 0 < 1 - ‖euclidSite z x‖ ^ 2 := by
      nlinarith [norm_nonneg (euclidSite z x), hu1 x]
    rw [neg_div, Real.exp_neg, ← Real.log_sqrt h0.le, Real.exp_log (Real.sqrt_pos.2 h0)]
  rw [cutIntegrand, indicator_of_mem hchart, Grid.regularIntegrand, Tests.Dres]
  simp only [hwall, ← hroot]
  rw [← Real.exp_sum, ← Real.exp_sum, hW]
  conv_rhs => rw [show D.Z (p, V) = Real.exp (Real.log (D.Z (p, V))) from (Real.exp_log hZ).symm]
  simp only [← Real.exp_add]
  congr 1
  have hb := h.b_pos.ne'
  simp only [hpen, ← Finset.mul_sum, neg_div, Finset.sum_neg_distrib, ← Finset.sum_div]
  field_simp
  ring

/-- The wall moments of the potentials `WM` pass to the regular integrand on the sphere. -/
theorem wall_moment {D : ConditionalData g d} {V : Config g.Y (d+1)} {E : Frame d g.X}
    (h : Base D V E) (hcont : Continuous (cutIntegrand D V)) (N₀ : ℕ)
    (hint : ∀ N ≥ N₀, Integrable (fun z => Real.exp (-D.b * D.WM V E N z))) {B : ℝ}
    (hB : 0 ≤ B) (x : g.X)
    (hmom : ∀ N, MemLp (fun z => 1 + wallApprox D.tests D.wallCut N (siteChord D V E x z)) 20
        (euclidLaw D.b (D.WM V E N)) ∧
      euclidLp (euclidLaw D.b (D.WM V E N)) 20
        (fun z => 1 + wallApprox D.tests D.wallCut N (siteChord D V E x z)) ≤ B) :
    Integrable (fun q => wallFactor D V x q ^ 20 * cutIntegrand D V q) (productUnif g.X (d+1)) ∧
      ∫ q, wallFactor D V x q ^ 20 * cutIntegrand D V q ∂productUnif g.X (d+1) ≤
        B ^ 20 * ∫ q, cutIntegrand D V q ∂productUnif g.X (d+1) := by
  have hb := h.b_pos
  have hσ := h.sigma_pos
  have hD := h.valid
  choose e he using fun y => (h.frame y).2.1
  have hperp (y : g.X) (a : Amb d) : inner ℝ (D.pred V y) (e y a) = 0 := by
    rw [← show E y a = e y a from congrFun (he y) a]
    exact (h.frame y).2.2 a
  set G : Set (EuclidCoords g.X d) := {z | ∀ y, siteChord D V E y z < 2 * D.tests.σ ^ 2}
    with hG
  set hN : ℕ → EuclidCoords g.X d → ℝ := fun N z => Real.exp (-D.b * D.WM V E N z) with hhN
  set fN : ℕ → EuclidCoords g.X d → ℝ :=
    fun N z => 1 + wallApprox D.tests D.wallCut N (siteChord D V E x z) with hfN
  set lim : EuclidCoords g.X d → ℝ := G.indicator fun z => Real.exp (-D.b * D.WM V E 0 z) *
    Real.exp (-∑ y, D.tests.wall (siteChord D V E y z)) with hlim
  have hf1 (N : ℕ) (z) : 1 ≤ fN N z :=
    le_add_of_nonneg_right (wallApprox_nonneg' hD D.wallCut N _)
  have hs0 (z : EuclidCoords g.X d) (hz : z ∈ G) (y : g.X) : 0 ≤ siteChord D V E y z := by
    have h1 := h.small_of_siteChord y (hz y)
    have h2 := h.tau_lt
    rw [h.siteChord_eq y (by linarith)]
    positivity
  have hev (z : EuclidCoords g.X d) (hz : z ∈ G) :
      ∀ᶠ N : ℕ in atTop, ∀ y, wallApprox D.tests D.wallCut N (siteChord D V E y z) =
        D.tests.wall (siteChord D V E y z) :=
    eventually_all.2 fun y =>
      DiskCovariance.wallApprox_eventually hD hσ D.wallCut (hs0 z hz y) (hz y)
  -- the pointwise limit of the densities
  have htend (z : EuclidCoords g.X d) : Tendsto (fun N => hN N z) atTop (𝓝 (lim z)) := by
    by_cases hz : z ∈ G
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev z hz] with N hNz
      simp only [hlim, indicator_of_mem hz, hhN]
      rw [exp_WM_eq hb V E N]
      simp only [hNz]
    · rw [hlim, indicator_of_notMem hz]
      obtain ⟨y, hy⟩ : ∃ y, 2 * D.tests.σ ^ 2 ≤ siteChord D V E y z := by
        by_contra hn
        push Not at hn
        exact hz hn
      have h1 : Tendsto (fun N : ℕ => ∑ y, wallApprox D.tests D.wallCut N (siteChord D V E y z))
          atTop atTop := by
        refine tendsto_atTop_mono (fun N => ?_)
          (DiskCovariance.wallApprox_tendsto hD hσ D.wallCut hy)
        exact Finset.single_le_sum
          (f := fun y => wallApprox D.tests D.wallCut N (siteChord D V E y z))
          (fun _ _ => wallApprox_nonneg' hD D.wallCut N _) (Finset.mem_univ y)
      have h2 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul
        (Real.exp (-D.b * D.WM V E 0 z))
      rw [mul_zero] at h2
      refine h2.congr fun N => ?_
      change _ = Real.exp (-D.b * D.WM V E N z)
      rw [exp_WM_eq hb V E N]
      rfl
  have hmono (N : ℕ) (hNN : N₀ ≤ N) (z) : hN N z ≤ hN N₀ z := by
    change Real.exp (-D.b * D.WM V E N z) ≤ Real.exp (-D.b * D.WM V E N₀ z)
    rw [exp_WM_eq hb V E N, exp_WM_eq hb V E N₀]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) (Real.exp_nonneg _)
    exact Finset.sum_le_sum fun y _ => wallApprox_mono hD D.wallCut hNN _
  have hmeas (N : ℕ) (hNN : N₀ ≤ N) : AEStronglyMeasurable (hN N) volume :=
    (hint N hNN).aestronglyMeasurable
  have hpart : Tendsto (fun N => ∫ z, hN N z) atTop (𝓝 (∫ z, lim z)) := by
    have h1 := tendsto_integral_filter_of_dominated_convergence (μ := volume) (F := hN) (f := lim)
      (l := atTop) (hN N₀) ((eventually_ge_atTop N₀).mono hmeas)
      ((eventually_ge_atTop N₀).mono fun N hNN => Eventually.of_forall fun z => by
        rw [Real.norm_of_nonneg (show 0 ≤ hN N z from Real.exp_nonneg _)]
        exact hmono N hNN z)
      (hint N₀ le_rfl) (Eventually.of_forall htend)
    exact h1
  have hlim0 (z) : 0 ≤ lim z := by
    rw [hlim]
    exact indicator_nonneg (fun _ _ => by positivity) z
  have hlimm : AEStronglyMeasurable lim volume := by
    have h1 : ∀ N, AEStronglyMeasurable (hN (N + N₀)) volume := fun N => hmeas _ (by omega)
    exact aestronglyMeasurable_of_tendsto_ae atTop h1
      (Eventually.of_forall fun z => (htend z).comp (tendsto_add_atTop_nat N₀))
  have hlimi : Integrable lim := by
    refine (hint N₀ le_rfl).mono' hlimm (Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (hlim0 z)]
    exact le_of_tendsto (htend z)
      ((eventually_ge_atTop N₀).mono fun N hNN => hmono N hNN z)
  have hfc (N : ℕ) : Continuous (fN N) :=
    continuous_const.add
      ((wallApprox_continuous hD D.wallCut N).comp (continuous_siteChord D V E x))
  -- the moment bound at a finite wall index
  have hbound (N : ℕ) (hNN : N₀ ≤ N) : ∫⁻ z, ENNReal.ofReal (fN N z ^ 20 * hN N z) ≤
      ENNReal.ofReal (B ^ 20) * ENNReal.ofReal (∫ z, hN N z) := by
    have hZ : 0 < ∫ z, hN N z := integral_exp_pos (hint N hNN)
    have h1 : eLpNorm (fN N) 20 (euclidLaw D.b (D.WM V E N)) ≤ ENNReal.ofReal B := by
      obtain ⟨hm, hle⟩ := hmom N
      have h2 := hm.eLpNorm_lt_top.ne
      rw [← ENNReal.ofReal_toReal h2]
      exact ENNReal.ofReal_le_ofReal hle
    have h3 : ∫⁻ z, ‖fN N z‖ₑ ^ (20 : ℝ) ∂euclidLaw D.b (D.WM V E N) ≤
        ENNReal.ofReal B ^ (20 : ℝ) := by
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
        (hfc N).aestronglyMeasurable] at h1
      have h4 := ENNReal.rpow_le_rpow h1 (show (0 : ℝ) ≤ 20 by norm_num)
      rw [ENNReal.toReal_ofNat, ← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num),
        ENNReal.rpow_one] at h4
      exact h4
    have h5 : ∫⁻ z, ‖fN N z‖ₑ ^ (20 : ℝ) ∂euclidLaw D.b (D.WM V E N) =
        ENNReal.ofReal (∫ z, hN N z)⁻¹ *
          ∫⁻ z, ENNReal.ofReal (fN N z ^ 20 * hN N z) := by
      rw [euclidLaw, lintegral_smul_measure, smul_eq_mul,
        lintegral_withDensity_eq_lintegral_mul_non_measurable₀ volume
          (f := fun z => ENNReal.ofReal (Real.exp (-D.b * D.WM V E N z)))
          (hmeas N hNN).aemeasurable.ennreal_ofReal
          (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      congr 1
      refine lintegral_congr fun z => ?_
      have h0 : 0 ≤ fN N z := zero_le_one.trans (hf1 N z)
      rw [Pi.mul_apply, show (20 : ℝ) = (20 : ℕ) by norm_num, ENNReal.rpow_natCast,
        Real.enorm_of_nonneg h0, ← ENNReal.ofReal_pow h0, mul_comm (fN N z ^ 20),
        ENNReal.ofReal_mul (Real.exp_nonneg _)]
    rw [h5, ENNReal.ofReal_inv_of_pos hZ, ENNReal.inv_mul_le_iff
      (ENNReal.ofReal_pos.2 hZ).ne' ENNReal.ofReal_ne_top,
      show (20 : ℝ) = (20 : ℕ) by norm_num, ENNReal.rpow_natCast,
      ← ENNReal.ofReal_pow hB, mul_comm] at h3
    exact h3
  -- Fatou
  set L : EuclidCoords g.X d → ℝ :=
    fun z => (1 + wallAt D.tests (siteChord D V E x z)) ^ 20 * lim z with hL
  have hL0 (z) : 0 ≤ L z :=
    mul_nonneg (pow_nonneg (add_nonneg zero_le_one (wallAt_nonneg hD _)) _) (hlim0 z)
  have hfatou : ∫⁻ z, ENNReal.ofReal (L z) ≤
      ENNReal.ofReal (B ^ 20) * ENNReal.ofReal (∫ z, lim z) := by
    set F : ℕ → EuclidCoords g.X d → ℝ≥0∞ :=
      fun N z => ENNReal.ofReal (fN (N + N₀) z ^ 20 * hN (N + N₀) z) with hF
    have h1 (z) : ENNReal.ofReal (L z) ≤ liminf (fun N => F N z) atTop := by
      by_cases hz : z ∈ G
      · have h2 : Tendsto (fun N => F N z) atTop (𝓝 (ENNReal.ofReal (L z))) := by
          refine ENNReal.tendsto_ofReal (Tendsto.mul (tendsto_const_nhds.congr' ?_)
            ((htend z).comp (tendsto_add_atTop_nat N₀)))
          filter_upwards [(tendsto_add_atTop_nat N₀).eventually (hev z hz)] with N hNz
          have h3 : siteChord D V E x z < 2 * D.tests.σ ^ 2 := hz x
          simp only [hfN, hNz x, wallAt, ite_eq_left h3]
        exact h2.liminf_eq.ge
      · have h0 : L z = 0 := by rw [hL]; simp only [hlim, indicator_of_notMem hz, mul_zero]
        rw [h0, ENNReal.ofReal_zero]
        exact zero_le
    have hFm (N : ℕ) : AEMeasurable (F N) volume :=
      (((hfc _).aemeasurable.pow_const 20).mul
        (hmeas _ (by omega)).aemeasurable).ennreal_ofReal
    refine (lintegral_mono h1).trans ((lintegral_liminf_le' hFm).trans ?_)
    have h2 : Tendsto (fun N => ENNReal.ofReal (B ^ 20) * ENNReal.ofReal (∫ z, hN (N + N₀) z))
        atTop (𝓝 (ENNReal.ofReal (B ^ 20) * ENNReal.ofReal (∫ z, lim z))) :=
      ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal
        (hpart.comp (tendsto_add_atTop_nat N₀))) (Or.inr ENNReal.ofReal_ne_top)
    refine (liminf_le_liminf (Eventually.of_forall fun N => ?_)).trans h2.liminf_eq.le
    exact hbound _ (by omega)
  -- the change of variables
  set area : ℝ := (((volume : Measure (Amb (d+1))).toSphere univ).toReal) ^ Fintype.card g.X
    with harea
  have harea0 : 0 < area := by
    refine pow_pos (ENNReal.toReal_pos ?_ (measure_ne_top _ _)) _
    rw [Measure.toSphere_apply_univ, finrank_euclideanSpace_fin]
    exact mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero d) (measure_ball_pos _ _ one_pos).ne'
  set cv : (Config g.X (d+1) → ℝ) → EuclidCoords g.X d → ℝ := fun Φ z =>
    (univ.pi fun _ : g.X => ball (0 : Amb d) 1).indicator
      (fun s => normalizedExtension Φ (fun y => spinAt (D.pred V y) (e y) (s y)) *
        ∏ y, (Real.sqrt (1 - ‖s y‖ ^ 2))⁻¹) (fun y => euclidSite z y) with hcv
  have hchange (Φ : Config g.X (d+1) → ℝ) (hΦ : ∀ q, Φ q ≠ 0 → cutIntegrand D V q ≠ 0) :
      ∫ z, cv Φ z = area * ∫ q, Φ q ∂productUnif g.X (d+1) := by
    refine integral_tangent_coords (D.pred V) e h.norm_pred hperp Φ fun q hq y => ?_
    have h1 := hΦ q hq
    refine (h.hemisphere q (fun y' => ?_) y).2
    have h2 : D.tests.ξ (residualChord q (D.centres V) y') ≠ 0 := by
      intro h0
      refine h1 ?_
      have h3 : ∏ y, D.tests.ξ (residualChord q (D.centres V) y) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ y') h0
      rw [cutIntegrand, indicator_apply_eq_zero]
      intro _
      rw [Grid.regularIntegrand, h3, mul_zero]
    have h3 : residualChord q (D.centres V) y' ^ 2 / 2 < 2 * D.tests.σ ^ 2 := by
      by_contra hn
      exact h2 (by rw [Tests.ξ, ite_eq_right hn])
    exact lt_of_pow_lt_pow_left₀ 2 (by linarith) (by linarith)
  have hspin (Φ : Config g.X (d+1) → ℝ) (z : EuclidCoords g.X d)
      (hz : ∀ y, ‖euclidSite z y‖ < 1) : ∃ p : Config g.X (d+1),
      (∀ y, (p y : Amb (d+1)) = spinAt (D.pred V y) (E y) (euclidSite z y)) ∧
      cv Φ z = Φ p * ∏ y, (Real.sqrt (1 - ‖euclidSite z y‖ ^ 2))⁻¹ := by
    refine ⟨fun y => ⟨spinAt (D.pred V y) (E y) (euclidSite z y),
      mem_sphere_zero_iff_norm.2 (h.spin_facts y (hz y)).1⟩, fun _ => rfl, ?_⟩
    have hm : (fun y => euclidSite z y) ∈ univ.pi fun _ : g.X => ball (0 : Amb d) 1 :=
      fun y _ => mem_ball_zero_iff.2 (hz y)
    simp only [hcv, indicator_of_mem hm]
    congr 1
    have he' : (fun y => spinAt (D.pred V y) (e y) (euclidSite z y)) =
        fun y => spinAt (D.pred V y) (E y) (euclidSite z y) := by
      funext y
      rw [he y]
    rw [he']
    exact CompactLocalCentres.normalizedExtension_coe Φ
      (fun y => ⟨spinAt (D.pred V y) (E y) (euclidSite z y),
        mem_sphere_zero_iff_norm.2 (h.spin_facts y (hz y)).1⟩)
  have hG1 (z) (hz : z ∈ G) (y : g.X) : ‖euclidSite z y‖ < 1 := by
    have h1 := h.small_of_siteChord y (hz y)
    have h2 := h.tau_lt
    linarith
  -- the densities in the two descriptions
  have hcvG (z) (hcv0 : cv (cutIntegrand D V) z ≠ 0) : z ∈ G := by
    have hz : ∀ y, ‖euclidSite z y‖ < 1 := by
      intro y
      by_contra hn
      refine hcv0 (indicator_of_notMem (fun hm => hn ?_) _)
      exact mem_ball_zero_iff.1 (hm y (mem_univ y))
    obtain ⟨p, hp, hcvp⟩ := hspin (cutIntegrand D V) z hz
    have hne : cutIntegrand D V p ≠ 0 := fun h0 => hcv0 (by rw [hcvp, h0, zero_mul])
    have hchord (y : g.X) : residualChord p (D.centres V) y < 2 * D.tests.σ := by
      have h2 : D.tests.ξ (residualChord p (D.centres V) y) ≠ 0 := by
        intro h0
        refine hne ?_
        have h3 : ∏ y, D.tests.ξ (residualChord p (D.centres V) y) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ y) h0
        rw [cutIntegrand, indicator_apply_eq_zero]
        intro _
        rw [Grid.regularIntegrand, h3, mul_zero]
      have h3 : residualChord p (D.centres V) y ^ 2 / 2 < 2 * D.tests.σ ^ 2 := by
        by_contra hn
        exact h2 (by rw [Tests.ξ, ite_eq_right hn])
      exact lt_of_pow_lt_pow_left₀ 2 (by linarith) (by linarith)
    intro y
    have h1 := (h.hemisphere p hchord y).1
    have h2 := (h.spin_facts y (hz y)).2.1
    rw [← hp y] at h2
    have h4 := h.tau_lt
    have h5 : ‖euclidSite z y‖ ≤ 1/4 := by linarith
    have h6 := hchord y
    have h7 : 0 ≤ residualChord p (D.centres V) y := norm_nonneg _
    rw [h.siteChord_eq y h5, ← hp y]
    change residualChord p (D.centres V) y ^ 2 / 2 < 2 * D.tests.σ ^ 2
    nlinarith
  have hcvlim : cv (cutIntegrand D V) = lim := by
    funext z
    by_cases hz : z ∈ G
    · obtain ⟨p, hp, hcvp⟩ := hspin (cutIntegrand D V) z (hG1 z hz)
      rw [hcvp, hlim, indicator_of_mem hz]
      exact (limit_eq h hz p hp).symm
    · rw [hlim, indicator_of_notMem hz]
      exact not_not.1 fun h0 => hz (hcvG z h0)
  -- the truncated wall factors
  have hsm : Measurable fun q : Config g.X (d+1) => wallFactor D V x q := by
    have hc : Continuous fun q : Config g.X (d+1) =>
        residualChord q (D.centres V) x ^ 2 / 2 := by
      unfold residualChord
      fun_prop
    exact measurable_const.add ((measurable_wallAt hD).comp hc.measurable)
  have hw1 (q) : 1 ≤ wallFactor D V x q := le_add_of_nonneg_right (wallAt_nonneg hD _)
  have hΨ0 (q) : 0 ≤ cutIntegrand D V q := by
    refine indicator_nonneg (fun q hq => ?_) q
    refine mul_nonneg (mul_nonneg (Real.exp_nonneg _) (h.positive q hq).le)
      (Finset.prod_nonneg fun y _ => ?_)
    unfold Tests.ξ
    split_ifs <;> positivity
  have : IsProbabilityMeasure (sphUnif (d+1)) := isProbabilityMeasure_sphUnif (Nat.succ_pos d)
  have : IsProbabilityMeasure (productUnif g.X (d+1)) := by
    unfold productUnif
    infer_instance
  have hΨi : Integrable (cutIntegrand D V) (productUnif g.X (d+1)) :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hI0 : ∫ z, lim z = area * ∫ q, cutIntegrand D V q ∂productUnif g.X (d+1) := by
    rw [← hcvlim]
    exact hchange _ fun _ h => h
  set Φ : ℕ → Config g.X (d+1) → ℝ :=
    fun K q => min (wallFactor D V x q) K ^ 20 * cutIntegrand D V q with hΦ
  have hmin0 (K : ℕ) (q) : 0 ≤ min (wallFactor D V x q) K :=
    le_min (zero_le_one.trans (hw1 q)) (Nat.cast_nonneg K)
  have hΦi (K : ℕ) : Integrable (Φ K) (productUnif g.X (d+1)) := by
    refine hΨi.bdd_mul (c := (K : ℝ) ^ 20)
      ((hsm.min measurable_const).pow_const 20).aestronglyMeasurable
      (Eventually.of_forall fun q => ?_)
    rw [Real.norm_of_nonneg (pow_nonneg (hmin0 K q) _)]
    exact pow_le_pow_left₀ (hmin0 K q) (min_le_right _ _) _
  have htrunc (K : ℕ) : ∫ q, Φ K q ∂productUnif g.X (d+1) ≤
      B ^ 20 * ∫ q, cutIntegrand D V q ∂productUnif g.X (d+1) := by
    have h1 : ∫ z, cv (Φ K) z = area * ∫ q, Φ K q ∂productUnif g.X (d+1) :=
      hchange _ fun q hq h0 => hq (by simp only [hΦ, h0, mul_zero])
    have h2 (z) : 0 ≤ cv (Φ K) z ∧ cv (Φ K) z ≤ L z := by
      by_cases hz : ∀ y, ‖euclidSite z y‖ < 1
      · obtain ⟨p, hp, hcvp⟩ := hspin (Φ K) z hz
        obtain ⟨p', hp', hcvp'⟩ := hspin (cutIntegrand D V) z hz
        have hpp : p' = p := funext fun y => Subtype.ext ((hp' y).trans (hp y).symm)
        have h3 : cv (Φ K) z = min (wallFactor D V x p) K ^ 20 * lim z := by
          rw [hcvp, ← hcvlim, hcvp', hpp]
          simp only [hΦ]
          ring
        rw [h3]
        refine ⟨mul_nonneg (pow_nonneg (hmin0 K p) _) (hlim0 z), ?_⟩
        by_cases hzG : z ∈ G
        · have h4 : siteChord D V E x z = residualChord p (D.centres V) x ^ 2 / 2 := by
            have h5 := h.small_of_siteChord x (hzG x)
            have h6 := h.tau_lt
            rw [h.siteChord_eq x (by linarith), ← hp x]
            rfl
          refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hmin0 K p) ?_ _) (hlim0 z)
          rw [h4]
          exact min_le_left _ _
        · have h4 : lim z = 0 := by rw [hlim, indicator_of_notMem hzG]
          simp only [hL, h4, mul_zero, le_refl]
      · have h3 : cv (Φ K) z = 0 := by
          obtain ⟨y, hy⟩ := not_forall.1 hz
          exact indicator_of_notMem (fun hm : (fun y => euclidSite z y) ∈
            univ.pi (fun _ : g.X => ball (0 : Amb d) 1) =>
            hy (mem_ball_zero_iff.1 (hm y (mem_univ y)))) _
        rw [h3]
        exact ⟨le_rfl, hL0 z⟩
    have hLm : AEStronglyMeasurable L volume := by
      refine AEStronglyMeasurable.mul ?_ hlimm
      exact ((measurable_const.add ((measurable_wallAt hD).comp
        (continuous_siteChord D V E x).measurable)).pow_const 20).aestronglyMeasurable
    have hLi : Integrable L := by
      refine ⟨hLm, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hL0)]
      exact hfatou.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
    have hLle : ∫ z, L z ≤ B ^ 20 * ∫ z, lim z := by
      rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hL0) hLm]
      refine ENNReal.toReal_le_of_le_ofReal
        (mul_nonneg (pow_nonneg hB _) (integral_nonneg hlim0)) ?_
      rw [ENNReal.ofReal_mul (pow_nonneg hB _)]
      exact hfatou
    have h3 : ∫ z, cv (Φ K) z ≤ ∫ z, L z :=
      integral_mono_of_nonneg (Eventually.of_forall fun z => (h2 z).1) hLi
        (Eventually.of_forall fun z => (h2 z).2)
    have h4 := h3.trans hLle
    rw [h1, hI0, mul_left_comm] at h4
    exact le_of_mul_le_mul_left h4 harea0
  -- remove the truncation
  have hfull : ∫⁻ q, ENNReal.ofReal (wallFactor D V x q ^ 20 * cutIntegrand D V q)
        ∂productUnif g.X (d+1) ≤
      ENNReal.ofReal (B ^ 20 * ∫ q, cutIntegrand D V q ∂productUnif g.X (d+1)) := by
    have hmonoK : Monotone fun (K : ℕ) q => ENNReal.ofReal (Φ K q) := by
      intro K K' hK q
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (hmin0 K q) (min_le_min_left _ (by exact_mod_cast hK)) _) (hΨ0 q))
    have hsup (q) : ⨆ K : ℕ, ENNReal.ofReal (Φ K q) =
        ENNReal.ofReal (wallFactor D V x q ^ 20 * cutIntegrand D V q) := by
      refine tendsto_nhds_unique (tendsto_atTop_iSup fun K K' hK => hmonoK hK q) ?_
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (wallFactor D V x q)]
        with K hK
      simp only [hΦ, min_eq_left hK]
    simp_rw [← hsup]
    rw [lintegral_iSup' (fun K => (hΦi K).aemeasurable.ennreal_ofReal)
      (Eventually.of_forall fun q K K' hK => hmonoK hK q)]
    refine iSup_le fun K => ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hΦi K)
      (Eventually.of_forall fun q => mul_nonneg (pow_nonneg (hmin0 K q) _) (hΨ0 q))]
    exact ENNReal.ofReal_le_ofReal (htrunc K)
  have h0 (q) : 0 ≤ wallFactor D V x q ^ 20 * cutIntegrand D V q :=
    mul_nonneg (pow_nonneg (zero_le_one.trans (hw1 q)) _) (hΨ0 q)
  have hm : AEStronglyMeasurable (fun q => wallFactor D V x q ^ 20 * cutIntegrand D V q)
      (productUnif g.X (d+1)) :=
    ((hsm.pow_const 20).aestronglyMeasurable).mul hΨi.aestronglyMeasurable
  have hi : Integrable (fun q => wallFactor D V x q ^ 20 * cutIntegrand D V q)
      (productUnif g.X (d+1)) := by
    refine ⟨hm, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall h0)]
    exact hfull.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hi, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall h0) hm]
  exact ENNReal.toReal_le_of_le_ofReal
    (mul_nonneg (pow_nonneg hB _) (integral_nonneg hΨ0)) hfull

end

end SigmaModel.RegularNinthDerivative
