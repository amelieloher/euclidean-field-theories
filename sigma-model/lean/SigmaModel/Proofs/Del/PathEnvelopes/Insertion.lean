module

public import SigmaModel.Defs.Del.Insertion
public import SigmaModel.Defs.Del.Slice
public import SigmaModel.Proofs.Bg.Sphere.Shortest.Rotation

/-!
# Locality of the insertion map (P2:L3898–3912), used for `DelBallPathEnvelope`

The profile is the north pole outside the test square, and the base site lies inside it.  Hence
the insertion map commutes with a replacement of the exterior of any set containing the square.
-/

public section

namespace SigmaModel.DelBallPathEnvelope

open Compact Del

variable {R : ℕ} [NeZero R]

/-- Outside the test square the profile is the base spin. -/
private theorem profileAt_far {ψ : ℝ → ℝ} (hψ : InsertionCutoff ψ) {D s : ℝ} (hD : 1 ≤ D)
    (hs : 1 ≤ s) (frame : Sph 3 → Sph 3) (b : Sph 3) (v : Sph 2) (sign : Fin 2) {z : E2}
    (hz : ∃ i : Fin 2, (Nat.ceil (20 * D * s) : ℝ) < |z i|) :
    profileAt ψ (D * s) s frame b v sign z = (b : Amb 3) := by
  obtain ⟨i, hi⟩ := hz
  have hDs : 1 ≤ D * s := one_le_mul_of_one_le_of_one_le hD hs
  have h20 : 20 * (D * s) ≤ ‖z‖ := by
    have h1 : 20 * D * s ≤ (Nat.ceil (20 * D * s) : ℝ) := Nat.le_ceil _
    have h2 : ‖z i‖ ≤ ‖z‖ := PiLp.norm_apply_le z i
    rw [Real.norm_eq_abs] at h2
    linarith
  have hfar : ψ (‖z‖ / (D * s)) = 0 := by
    refine hψ.2.2.2 _ ?_
    rw [ge_iff_le, le_div_iff₀ (by linarith)]
    linarith
  have hz0 : ‖z‖ ≠ 0 := ne_of_gt (by linarith)
  have hprof : insertionProfile ψ (D * s) s (ContinuousLinearEquiv.refl ℝ E2) z =
      WithLp.toLp 2 ![0, 0, 1] := by
    simp [insertionProfile, hfar, hz0]
  simp [profileAt, hprof]

/-- The insertion map does not move a spin outside the test square. -/
private theorem insertionMap_far {ψ : ℝ → ℝ} (hψ : InsertionCutoff ψ) {D s : ℝ} (hD : 1 ≤ D)
    (hs : 1 ≤ s) (frame : Sph 3 → Sph 3) (p base : Site R R) (v : Sph 2) (sign : Fin 2)
    (q : Spins R 3) {x : Site R R} (hx : x ∉ testSquare D s p) :
    insertionMap ψ (D * s) s frame p base v sign q x = q x := by
  have hz : ∃ i : Fin 2, (Nat.ceil (20 * D * s) : ℝ) < |faceOffset p x i| := by
    simp only [testSquare, Finset.mem_filter, Finset.mem_univ, true_and, not_forall,
      not_le] at hx
    exact hx
  have ha : Bg.shortestRotation (q base : Amb 3)
      (profileAt ψ (D * s) s frame (q base) v sign (faceOffset p x)) (q x : Amb 3) =
      (q x : Amb 3) := by
    rw [profileAt_far hψ hD hs frame _ v sign hz, Bg.Shortest.rotation_self]
    rfl
  have h0 : (q x : Amb 3) ≠ 0 := ne_zero_of_mem_unit_sphere (q x)
  unfold insertionMap
  dsimp only
  rw [dite_eq_left (by rw [ha]; exact h0)]
  refine Subtype.ext ?_
  change hat _ = (q x : Amb 3)
  rw [ha, hat, norm_eq_of_mem_sphere (q x), inv_one, one_smul]

/-- The base site of a face lies in its test square. -/
private theorem baseSite_mem {D s : ℝ} (hD : 1 ≤ D) (hs : 1 ≤ s)
    (hR : 100000 * (D * s + 1) < R) (p : Site R R) : baseSite D s p ∈ testSquare D s p := by
  have hDs : 1 ≤ D * s := one_le_mul_of_one_le_of_one_le hD hs
  set m : ℕ := Nat.ceil (7 * D * s / 2) with hm
  have hmle : (m : ℝ) ≤ 7 * D * s / 2 + 1 :=
    (Nat.ceil_lt_add_one (by nlinarith)).le
  have h2m : m ≤ R / 2 := by
    rw [Nat.le_div_iff_mul_le two_pos]
    have : ((m * 2 : ℕ) : ℝ) ≤ R := by
      push_cast
      nlinarith
    exact_mod_cast this
  have h1 : (baseSite D s p).1 - p.1 = (m : ZMod R) := by simp [baseSite, hm]
  have h2 : (baseSite D s p).2 - p.2 = 0 := by simp [baseSite]
  have h20 : 20 * D * s ≤ (Nat.ceil (20 * D * s) : ℝ) := Nat.le_ceil _
  have h0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  simp only [testSquare, Finset.mem_filter, Finset.mem_univ, true_and]
  intro i
  rw [faceOffset, h1, h2, ZMod.valMinAbs_natCast_of_le_half h2m, ZMod.valMinAbs_zero]
  fin_cases i <;> simp only [faceSite, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
    Matrix.cons_val_one, Int.cast_natCast, Int.cast_zero, zero_add]
  · rw [abs_of_nonneg (by positivity)]
    nlinarith
  · rw [abs_of_nonneg (by positivity)]
    nlinarith

/-- A prescribed profile jump remains one after both ends receive the same new exterior. -/
theorem insertionMap_glue {ψ : ℝ → ℝ} (hψ : InsertionCutoff ψ) {D s : ℝ} (hD : 1 ≤ D)
    (hs : 1 ≤ s) (hR : 100000 * (D * s + 1) < R) (frame : Sph 3 → Sph 3)
    {P : Finset (Site R R)} {p : Site R R} (hP : testSquare D s p ⊆ P) (v : Sph 2)
    (sign : Fin 2) (ext q : Spins R 3) :
    insertionMap ψ (D * s) s frame p (baseSite D s p) v sign (Del.glue P ext q) =
      Del.glue P ext (insertionMap ψ (D * s) s frame p (baseSite D s p) v sign q) := by
  have hbase : baseSite D s p ∈ P := hP (baseSite_mem hD hs hR p)
  funext x
  by_cases hx : x ∈ P
  · have h1 : Del.glue P ext q (baseSite D s p) = q (baseSite D s p) :=
      Finset.piecewise_eq_of_mem _ _ _ hbase
    have h2 : Del.glue P ext q x = q x := Finset.piecewise_eq_of_mem _ _ _ hx
    have h3 : Del.glue P ext (insertionMap ψ (D * s) s frame p (baseSite D s p) v sign q) x =
        insertionMap ψ (D * s) s frame p (baseSite D s p) v sign q x :=
      Finset.piecewise_eq_of_mem _ _ _ hx
    rw [h3]
    unfold insertionMap
    dsimp only
    rw [h1, h2]
  · rw [insertionMap_far hψ hD hs frame p _ v sign _ (fun h => hx (hP h))]
    simp only [Del.glue, Finset.piecewise_eq_of_notMem _ _ _ hx]

end SigmaModel.DelBallPathEnvelope
