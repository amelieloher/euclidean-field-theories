module

public import SigmaModel.Defs.Del.Path
public import SigmaModel.Proofs.Bg.Sphere.Shortest.Rotation
public import SigmaModel.Proofs.Del.SampleJoin.Margins

/-!
# Exact lattice profile jumps for DelSampleJoin

On a constant test square, literal profile replacement gives the prescribed
insertion map, as used in P2:L4509–4515.
-/

public section

namespace SigmaModel.DelSampleJoin

open Compact Del

variable {R : ℕ} [NeZero R]

private theorem profileAt_far {ψ : ℝ → ℝ} (hψ : InsertionCutoff ψ)
    {ρ s : ℝ} (hρ : 0 < ρ) (frame : Sph 3 → Sph 3) (b : Sph 3)
    (phase : Sph 2) (sign : Fin 2) {z : E2} (hz : 2 * ρ ≤ ‖z‖) :
    profileAt ψ ρ s frame b phase sign z = (b : Amb 3) := by
  have hz0 : ‖z‖ ≠ 0 := ne_of_gt ((by positivity : 0 < 2 * ρ).trans_le hz)
  have hc : ψ (‖z‖ / ρ) = 0 := hψ.2.2.2 _ ((le_div_iff₀ hρ).mpr hz)
  simp [profileAt, insertionProfile, hc, hz0]

private theorem rotate_base {b : Sph 3} {w : Amb 3} (hw : ‖w‖ = 1) :
    Bg.shortestRotation (b : Amb 3) w (b : Amb 3) = w := by
  have hb : ‖(b : Amb 3)‖ = 1 := norm_eq_of_mem_sphere b
  by_cases hn : -1 < inner ℝ (b : Amb 3) w
  · let w' : Sph 3 := ⟨w, mem_sphere_zero_iff_norm.mpr hw⟩
    exact (Bg.ShortestRotation.proof 3 b w' hn).2.1
  have h : ‖(b : Amb 3) + w‖ = 0 := by
    have he := norm_add_sq_real (b : Amb 3) w
    rw [hb, hw] at he
    nlinarith [norm_nonneg ((b : Amb 3) + w)]
  have he : w = -(b : Amb 3) :=
    eq_neg_of_add_eq_zero_right (norm_eq_zero.mp h)
  rw [he, Bg.Shortest.rotation_apply]
  simp [hb]
  module

/-- On a constant test square, sampling the profile is the same as applying the
fixed-phase insertion map. -/
theorem exactInsert_eq_insertionMap {ψ : ℝ → ℝ} (hψ : InsertionCutoff ψ)
    {D s : ℝ} (hDs : 0 < D * s) (frame : Sph 3 → Sph 3)
    (p base : Site R R) (phase : Sph 2) (sign : Fin 2) (q : Spins R 3)
    (hbase : base ∈ testSquare D s p)
    (hflat : ∀ x ∈ testSquare D s p, q x = q p)
    (hunit : ∀ x, ‖profileAt ψ (D * s) s frame (q p) phase sign (faceOffset p x)‖ = 1) :
    exactInsert ψ (D * s) s frame p 0 (q p) phase sign q =
      insertionMap ψ (D * s) s frame p base phase sign q := by
  funext x
  have hbase' : q base = q p := hflat base hbase
  set w := profileAt ψ (D * s) s frame (q p) phase sign (faceOffset p x)
  have hw : ‖w‖ = 1 := hunit x
  have hne : w ≠ 0 := norm_ne_zero_iff.mp (by simp [hw])
  unfold exactInsert insertionMap
  simp only [sub_zero, hbase']
  change (if _ : ‖faceOffset p x‖ < 2 * (D * s) then _ else _) =
    (if _ : Bg.shortestRotation (q p : Amb 3) w (q x : Amb 3) ≠ 0 then _ else _)
  by_cases hin : ‖faceOffset p x‖ < 2 * (D * s)
  · have hx : x ∈ testSquare D s p := by
      simp only [testSquare, Finset.mem_filter, Finset.mem_univ, true_and]
      intro i
      have hi : |faceOffset p x i| ≤ ‖faceOffset p x‖ := by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (faceOffset p x) i
      exact hi.trans (hin.le.trans ((by nlinarith : 2 * (D * s) ≤ 20 * D * s).trans
        (Nat.le_ceil _)))
    have hrot : Bg.shortestRotation (q p : Amb 3) w (q x : Amb 3) = w := by
      rw [hflat x hx, rotate_base hw]
    rw [dite_eq_left hin, dite_eq_left (ne_of_eq_of_ne hrot hne), dite_eq_left hne]
    apply Subtype.ext
    change hat w = hat (Bg.shortestRotation (q p : Amb 3) w (q x : Amb 3))
    rw [hrot]
  · have hfar : w = (q p : Amb 3) :=
      profileAt_far hψ hDs frame _ phase sign (le_of_not_gt hin)
    have hrot : Bg.shortestRotation (q p : Amb 3) w (q x : Amb 3) = (q x : Amb 3) := by
      rw [hfar, Bg.Shortest.rotation_self]
      rfl
    rw [dite_eq_right hin, dite_eq_left
      (ne_of_eq_of_ne hrot (ne_zero_of_mem_unit_sphere (q x)))]
    apply Subtype.ext
    change (q x : Amb 3) = hat (Bg.shortestRotation (q p : Amb 3) w (q x : Amb 3))
    rw [hrot]
    simp [hat]

theorem profileJump_exact {ψ : ℝ → ℝ} (hψ : InsertionCutoff ψ)
    {D s : ℝ} (hDs : 0 < D * s) (frame : Sph 3 → Sph 3)
    {faces : Finset (Site R R)} {p : Site R R} (hp : p ∈ faces)
    (phase : Sph 2) (sign : Fin 2) (q : Spins R 3)
    (hbase : baseSite D s p ∈ testSquare D s p)
    (hflat : ∀ x ∈ testSquare D s p, q x = q p)
    (hunit : ∀ x, ‖profileAt ψ (D * s) s frame (q p) phase sign (faceOffset p x)‖ = 1)
    {E : Spins R 3 → ℝ} {M eps δ : ℝ}
    (hδ : 2 * δ ≤ s ^ (-4 : ℝ)) (hE : E q ≤ M - 4 * Real.pi + 5 * eps) :
    profileJump ψ D s frame faces E M eps δ q
      (exactInsert ψ (D * s) s frame p 0 (q p) phase sign q) := by
  refine ⟨p, hp, phase, sign, q, _, Or.inl ⟨rfl, rfl⟩, ?_,
    marginInsertion_of_flat hflat hδ, hE⟩
  exact exactInsert_eq_insertionMap hψ hDs frame p _ phase sign q hbase hflat hunit

end SigmaModel.DelSampleJoin


