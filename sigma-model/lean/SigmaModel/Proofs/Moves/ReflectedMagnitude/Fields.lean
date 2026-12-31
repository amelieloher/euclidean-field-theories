module

public import SigmaModel.Proofs.Moves.ReflectedMagnitude.Geometry
public import SigmaModel.Proofs.Compact.LocalCentres.Retraction

/-! Clamped reflected fields and their chart margins, P2:L1212–1214. -/

public section

namespace SigmaModel.CompactReflectedMagnitude

open Compact

variable {R n : ℕ} [NeZero R]

/-- The double rectangle with either coordinate clamped toward the held endpoint. -/
@[expose] def clampedField (q : Config (Site R R) n) (a : Site R R) (m : ℕ)
    (b₁ b₂ : Bool) (j k : ℕ) : Config (Site R R) n :=
  fun x => q (clampAxis a.1 m b₁ j x.1, clampAxis a.2 m b₂ k x.2)

theorem clampedField_chart (q : Config (Site R R) n) (a : Site R R) (m : ℕ)
    (hm : 2 * m < R) (hR : 1 < R) (b₁ b₂ : Bool) (j k : ℕ) {τ : ℝ}
    (hq : q ∈ chart τ) : clampedField q a m b₁ b₂ j k ∈ chart τ := by
  let f : Site R R → Site R R := fun x =>
    (clampAxis a.1 m b₁ j x.1, clampAxis a.2 m b₂ k x.2)
  change q ∘ f ∈ chart τ
  refine CompactLocalCentres.chart_pullback_of_adjacent f (fun y i => ?_) q hq
  rw [Bg.PathGeometry.dist_comm]
  fin_cases i
  · simpa [f, siteDist, step] using clampAxis_adjacent a.1 m b₁ j hm hR y.1
  · simpa [f, siteDist, step] using clampAxis_adjacent a.2 m b₂ k hm hR y.2

omit [NeZero R] in
theorem clampedField_step_left (q : Config (Site R R) n) (a : Site R R) (m : ℕ)
    (b₁ b₂ : Bool) (j k : ℕ) {u : ℝ} (hu : 0 ≤ u)
    (hq : ∀ e, chord q e ≤ u) (x : Site R R) :
    ‖(clampedField q a m b₁ b₂ (j+1) k x : Amb n) -
      clampedField q a m b₁ b₂ j k x‖ ≤ u := by
  let y : Site R R := (clampAxis a.1 m b₁ j x.1, clampAxis a.2 m b₂ k x.2)
  let z : Site R R := (clampAxis a.1 m b₁ (j+1) x.1, clampAxis a.2 m b₂ k x.2)
  have hd : siteDist y z ≤ 1 := by
    rw [Bg.PathGeometry.dist_comm]
    simpa [y, z, siteDist] using clampAxis_succ a.1 m b₁ j x.1
  have hd' : (siteDist y z : ℝ) ≤ 1 := by exact_mod_cast hd
  exact (CompactQuartic.chord_distance q hq y z).trans
    (by simpa using mul_le_mul_of_nonneg_right hd' hu)

omit [NeZero R] in
theorem clampedField_step_right (q : Config (Site R R) n) (a : Site R R) (m : ℕ)
    (b₁ b₂ : Bool) (j k : ℕ) {u : ℝ} (hu : 0 ≤ u)
    (hq : ∀ e, chord q e ≤ u) (x : Site R R) :
    ‖(clampedField q a m b₁ b₂ j (k+1) x : Amb n) -
      clampedField q a m b₁ b₂ j k x‖ ≤ u := by
  let y : Site R R := (clampAxis a.1 m b₁ j x.1, clampAxis a.2 m b₂ k x.2)
  let z : Site R R := (clampAxis a.1 m b₁ j x.1, clampAxis a.2 m b₂ (k+1) x.2)
  have hd : siteDist y z ≤ 1 := by
    rw [Bg.PathGeometry.dist_comm]
    simpa [y, z, siteDist] using clampAxis_succ a.2 m b₂ k x.2
  have hd' : (siteDist y z : ℝ) ≤ 1 := by exact_mod_cast hd
  exact (CompactQuartic.chord_distance q hq y z).trans
    (by simpa using mul_le_mul_of_nonneg_right hd' hu)

theorem clampedField_left_outside (q : Config (Site R R) n) (a : Site R R) (m : ℕ)
    (b₁ b₂ : Bool) (j k : ℕ) (x : Site R R)
    (hx : x.1 ∉ doubleInterval a.1 m b₁) :
    clampedField q a m b₁ b₂ j k x = clampedField q a m b₁ b₂ 0 k x := by
  simp [clampedField, clampAxis_outside a.1 m b₁ j x.1 hx]

theorem clampedField_right_outside (q : Config (Site R R) n) (a : Site R R) (m : ℕ)
    (b₁ b₂ : Bool) (j k : ℕ) (x : Site R R)
    (hx : x.2 ∉ doubleInterval a.2 m b₂) :
    clampedField q a m b₁ b₂ j k x = clampedField q a m b₁ b₂ j 0 x := by
  simp [clampedField, clampAxis_outside a.2 m b₂ k x.2 hx]

end SigmaModel.CompactReflectedMagnitude
