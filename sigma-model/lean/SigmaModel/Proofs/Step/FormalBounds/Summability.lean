module

public import SigmaModel.Proofs.Step.FormalBounds.ExponentNorm

/-!
# Absolute summability before the formal coefficient regrouping (L1943, L1962, L2050)
-/

public section

namespace SigmaModel.FormalBoundsEstimates

open ObsEnergy

variable {p : BoundParams}

private theorem zero_rate_one (d : BoundData p) (Y : d.X') (l : Leg d.X d.X') :
    anchorWeight d.I.grid d.I.fine d.I.coarse 0 Y l = 1 := by
  cases l <;> simp [anchorWeight]

private theorem location_zero (d : BoundData p) (D : ℝ) (Y : d.X') (x : d.X) :
    locationFactor d.I 0 D Y x = 1 := by simp [locationFactor]

theorem gather_summable {H : BoundData p → Type} {s : SiteMap H}
    {F : ∀ d, H d → Formal d.X d.X'} {w : ∀ d, d.X' → H d → ℝ}
    (hF : UniformScalar s F) (hw : UniformOriginWeight s w) (d : BoundData p) (Y : d.X') :
    Formal.SummableThrough 7 (fun i => w d Y i • F d i) := by
  obtain ⟨K, D, q, hK, hD, hq, hF⟩ := hF
  obtain ⟨M, R, _, _, hw⟩ := hw
  intro j hj
  have hF' (i : H d) : TruncatedNormLe (F d i)
      (anchorWeight d.I.grid d.I.fine d.I.coarse 0 Y) K := by
    simpa only [location_zero, mul_one] using hF d 0 le_rfl hq.le Y i
  have hω := anchorWeight_one_le d.I.grid d.I.fine d.I.coarse le_rfl Y
  exact summable_family hω (fun i => trunc_smul (hF' i) (w d Y i) j hj)
    ((hw d Y).1.mul_right K)

theorem formalKernel_reduce_summable {F : FormalSiteKernel p} (hF : UniformFormalKernel F)
    (d : BoundData p) (x : d.X) : Formal.SummableThrough 7 (F d x) := by
  obtain ⟨K, D, r, q, hK, hD, hr, hq, hF⟩ := hF
  let Y : d.X' := 0
  have hω := anchorWeight_one_le d.I.grid d.I.fine d.I.coarse le_rfl Y
  obtain ⟨hs, _⟩ := DriftHighPrediction.dist_exp_mass d.I.fine hr x
  have h (y : d.X) : TruncatedNormLe (F d x y)
      (anchorWeight d.I.grid d.I.fine d.I.coarse 0 Y) (K * Real.exp (-r * d.I.fine.dist x y)) := by
    simpa only [location_zero, mul_one] using hF d 0 le_rfl hq.le Y x y
  exact fun j hj => summable_family hω (fun y => h y j hj) (hs.mul_left _)

theorem formalKernel_comp_summable {F H : FormalSiteKernel p}
    (hF : UniformFormalKernel F) (hH : UniformFormalKernel H)
    (d : BoundData p) (x y : d.X) :
    Formal.SummableThrough 7 (fun z => F d x z * H d z y) := by
  obtain ⟨K, D, r, q, hK, hD, hr, hq, hF⟩ := hF
  obtain ⟨L, E, s, u, hL, hE, hs, hu, hH⟩ := hH
  let Y : d.X' := 0
  have hω := anchorWeight_one_le d.I.grid d.I.fine d.I.coarse le_rfl Y
  obtain ⟨hsm, _⟩ := DriftHighPrediction.dist_exp_mass d.I.fine hr x
  have h1 (z : d.X) : TruncatedNormLe (F d x z)
      (anchorWeight d.I.grid d.I.fine d.I.coarse 0 Y) (K * Real.exp (-r * d.I.fine.dist x z)) := by
    simpa only [location_zero, mul_one] using hF d 0 le_rfl hq.le Y x z
  have h2 (z : d.X) : TruncatedNormLe (H d z y)
      (anchorWeight d.I.grid d.I.fine d.I.coarse 0 Y) L := by
    have h := hH d 0 le_rfl hu.le Y z y
    rw [location_zero, mul_one] at h
    exact trunc_mono h (mul_le_of_le_one_right hL (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs.le) (dist_nonneg d.I.fine _ _))))
  have hterm (z : d.X) : TruncatedNormLe (F d x z * H d z y)
      (anchorWeight d.I.grid d.I.fine d.I.coarse 0 Y)
      (8 * (K * L) * Real.exp (-r * d.I.fine.dist x z)) := by
    convert trunc_mul (h1 z) (h2 z) using 1
    ring
  exact fun j hj => summable_family hω (fun z => hterm z j hj) (hsm.mul_left _)

theorem formalKernel_right_summable {F : FormalSiteKernel p}
    {H : ∀ d : BoundData p, d.X → Formal d.X d.X'}
    (hF : UniformFormalKernel F) (hH : UniformScalar fineSite H)
    (d : BoundData p) (x : d.X) :
    Formal.SummableThrough 7 (fun y => F d x y * H d y) :=
  formalKernel_reduce_summable (uniform_formalKernel_right hF hH) d x

theorem vector_kernel_summable {H J : BoundData p → Type} {s : SiteMap H} {t : SiteMap J}
    {A : ∀ d, H d → J d → ℝ} {U : ∀ d, J d → FormalVec d.X d.X'}
    (hA : UniformKernel s t A) (hU : UniformVector t U) (d : BoundData p) :
    FormalVec.HasKernelSums (A d) (U d) := by
  obtain ⟨R, C, r, hR, hC, hr, hA⟩ := hA
  obtain ⟨K, D, q, hK, hD, hq, hU⟩ := hU
  intro x l j hj
  let Y : d.X' := 0
  have hω := anchorWeight_one_le d.I.grid d.I.fine d.I.coarse le_rfl Y
  have hu (y : J d) : TruncatedNormLe (U d y l)
      (anchorWeight d.I.grid d.I.fine d.I.coarse 0 Y) K := by
    obtain ⟨b, hb, hs, hn, hu⟩ := hU d 0 le_rfl hq.le Y y
    rw [location_zero, mul_one] at hn
    apply trunc_mono (hu l)
    rw [zero_rate_one, div_one]
    exact ((hs.le_tsum l (fun _ _ => hb _)).trans hn)
  have hs := (hA d).1 x
  have hle (y : J d) : |A d x y| ≤ Real.exp (r * d.I.fine.dist (s d x) (t d y)) * ‖A d x y‖ := by
    rw [Real.norm_eq_abs]
    exact le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_exp
      (mul_nonneg hr.le (dist_nonneg d.I.fine _ _)))
  have hs' := hs.1.of_nonneg_of_le (fun y => abs_nonneg _) hle
  exact summable_family hω (fun y => trunc_smul (hu y) (A d x y) j hj) (hs'.mul_right K)

end SigmaModel.FormalBoundsEstimates
