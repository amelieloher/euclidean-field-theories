module

public import SigmaModel.Defs.Stiff.Disk
public import SigmaModel.Proofs.Compact.Truncation.PenaltyBasics

/-!
# DiskRepresentation: one site in projection coordinates (P2:L2783–2796)

The disk radius, the chord of a spin from its centre, and the sign and continuity of the site
term `diskSite` on the disk.
-/

public section

namespace SigmaModel.DiskRepresentation

open Compact Stiff
open scoped RealInnerProductSpace

variable {d : ℕ}

theorem diskRadius_le_two_mul {σ : ℝ} (hσ : 0 ≤ σ) : diskRadius σ ≤ 2 * σ := by
  unfold diskRadius
  rw [Real.sqrt_le_left (by linarith)]
  nlinarith [sq_nonneg (σ ^ 2)]

theorem diskRadius_pos {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ < 1) : 0 < diskRadius σ := by
  unfold diskRadius
  apply Real.sqrt_pos.mpr
  have h1 : 0 < σ ^ 2 := by positivity
  have h2 : σ ^ 2 < 1 := pow_lt_one₀ hσ.le hσ1 two_ne_zero
  nlinarith [mul_pos h1 (sub_pos.mpr h2)]

/-- The disk is the set where the chord `s` is below the outer cap of the wall. -/
theorem norm_lt_diskRadius_iff {σ : ℝ} (hσ : 0 ≤ 1 - 2 * σ ^ 2) (u : Amb d) :
    ‖u‖ < diskRadius σ ↔ 1 - Real.sqrt (1 - ‖u‖ ^ 2) < 2 * σ ^ 2 := by
  unfold diskRadius
  rw [Real.lt_sqrt (norm_nonneg u), sub_lt_comm (a := (1 : ℝ)) (c := 2 * σ ^ 2),
    Real.lt_sqrt hσ]
  constructor <;> intro h <;> linarith

theorem norm_spinAt_sq {T : Amb (d+1)} (e : Amb d →ₗᵢ[ℝ] Amb (d+1)) (hT : ‖T‖ = 1)
    (he : ∀ a, ⟪T, e a⟫ = 0) {u : Amb d} (hu : ‖u‖ ≤ 1) : ‖spinAt T e u‖ = 1 := by
  have hs : Real.sqrt (1 - ‖u‖ ^ 2) ^ 2 = 1 - ‖u‖ ^ 2 :=
    Real.sq_sqrt (sub_nonneg.mpr (pow_le_one₀ (norm_nonneg u) hu))
  have h : ‖spinAt T e u‖ ^ 2 = 1 := by
    rw [spinAt, norm_add_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hs,
      real_inner_smul_left, he, hT, e.norm_map]
    ring
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h

theorem norm_spinAt_sub_sq {T : Amb (d+1)} (e : Amb d →ₗᵢ[ℝ] Amb (d+1)) (hT : ‖T‖ = 1)
    (he : ∀ a, ⟪T, e a⟫ = 0) {u : Amb d} (hu : ‖u‖ ≤ 1) :
    ‖spinAt T e u - T‖ ^ 2 = 2 * (1 - Real.sqrt (1 - ‖u‖ ^ 2)) := by
  have hi : ⟪spinAt T e u, T⟫ = Real.sqrt (1 - ‖u‖ ^ 2) := by
    rw [spinAt, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hT,
      real_inner_comm, he]
    ring
  rw [norm_sub_sq_real, norm_spinAt_sq e hT he hu, hi, hT]
  ring

theorem norm_spinAt_sub {T : Amb (d+1)} (e : Amb d →ₗᵢ[ℝ] Amb (d+1)) (hT : ‖T‖ = 1)
    (he : ∀ a, ⟪T, e a⟫ = 0) {u : Amb d} (hu : ‖u‖ ≤ 1) :
    ‖spinAt T e u - T‖ = Real.sqrt (2 * (1 - Real.sqrt (1 - ‖u‖ ^ 2))) := by
  rw [← norm_spinAt_sub_sq e hT he hu, Real.sqrt_sq (norm_nonneg _)]

theorem norm_spinAt_sub_le {T : Amb (d+1)} (e : Amb d →ₗᵢ[ℝ] Amb (d+1)) (hT : ‖T‖ = 1)
    (he : ∀ a, ⟪T, e a⟫ = 0) {u : Amb d} (hu : ‖u‖ ≤ 1) :
    ‖spinAt T e u - T‖ ≤ 2 * ‖u‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [norm_spinAt_sub_sq e hT he hu]
  have h1 : 0 ≤ 1 - ‖u‖ ^ 2 := sub_nonneg.mpr (pow_le_one₀ (norm_nonneg u) hu)
  have h2 : 1 - ‖u‖ ^ 2 ≤ Real.sqrt (1 - ‖u‖ ^ 2) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [sq]
    exact mul_le_of_le_one_left h1 (sub_le_self _ (sq_nonneg _))
  nlinarith [sq_nonneg ‖u‖]

theorem wall_nonneg {t : Tests} (ht : t.Valid) {s : ℝ} (hs : s < 2 * t.σ ^ 2) :
    0 ≤ t.wall s := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hσ, _, _, _, _, hmono, _, hzero, _⟩ := ht
  have h2 : 0 < t.σ ^ 2 := by positivity
  rcases le_total s (t.σ ^ 2 / 2) with h | h
  · rw [hzero s h]
  · have hm : t.σ ^ 2 / 2 ∈ Set.Iio (2 * t.σ ^ 2) := by
      change t.σ ^ 2 / 2 < 2 * t.σ ^ 2
      linarith
    have := hmono hm hs h
    rwa [hzero _ le_rfl] at this

theorem diskSite_nonneg {t : Tests} (ht : t.Valid) {b : ℝ} (hb : 0 ≤ b)
    (hσ : 0 ≤ 1 - 2 * t.σ ^ 2) {u : Amb d} (hu : ‖u‖ < diskRadius t.σ) :
    0 ≤ diskSite t b u := by
  have hs : 0 < t.kpen * t.δ := mul_pos ht.2.1 ht.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  unfold diskSite
  exact add_nonneg (mul_nonneg ht.2.2.1.le (penalty_nonneg t hs))
    (div_nonneg (wall_nonneg ht ((norm_lt_diskRadius_iff hσ u).mp hu)) hb)

theorem continuousOn_diskSite {t : Tests} (ht : t.Valid) (b : ℝ)
    (hσ : 0 ≤ 1 - 2 * t.σ ^ 2) :
    ContinuousOn (diskSite (d := d) t b) {u | ‖u‖ < diskRadius t.σ} := by
  have hwall : ContDiffOn ℝ (⊤ : ℕ∞) t.wall (Set.Iio (2 * t.σ ^ 2)) :=
    ht.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hs : Continuous (fun u : Amb d => 1 - Real.sqrt (1 - ‖u‖ ^ 2)) := by fun_prop
  unfold diskSite
  refine ContinuousOn.add (Continuous.continuousOn ?_) (ContinuousOn.div_const ?_ _)
  · exact continuous_const.mul ((penalty_smooth t _).continuous.comp
      (Real.continuous_sqrt.comp (continuous_const.mul hs)))
  · exact hwall.continuousOn.comp hs.continuousOn fun u hu =>
      (norm_lt_diskRadius_iff hσ u).mp hu

/-- The two factors of the fine integrand at one site. -/
theorem exp_neg_diskSite (t : Tests) {b : ℝ} (hb : b ≠ 0) (u : Amb d) :
    Real.exp (-b * diskSite t b u) =
      Real.exp (-b * (t.ζ * t.B (t.kpen * t.δ)
        (Real.sqrt (2 * (1 - Real.sqrt (1 - ‖u‖ ^ 2)))))) *
      Real.exp (-t.wall (1 - Real.sqrt (1 - ‖u‖ ^ 2))) := by
  rw [← Real.exp_add]
  congr 1
  unfold diskSite
  field_simp
  ring

theorem xi_chord (t : Tests) {s : ℝ} (hs : 0 ≤ s) :
    t.ξ (Real.sqrt (2 * s)) = if s < 2 * t.σ ^ 2 then Real.exp (-t.wall s) else 0 := by
  have h : Real.sqrt (2 * s) ^ 2 / 2 = s := by
    rw [Real.sq_sqrt (by positivity)]
    ring
  unfold Tests.ξ
  rw [h]

end SigmaModel.DiskRepresentation
