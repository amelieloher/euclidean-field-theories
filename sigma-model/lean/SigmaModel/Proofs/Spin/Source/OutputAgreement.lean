module

public import SigmaModel.Proofs.Spin.Source.OutputRoom
public import SigmaModel.Proofs.Lift.Gluing.PeriodGeometry

/-!
# Agreement of the output field with its auxiliary periodization
L3491–L3493. The centred lift is the original lattice displacement
throughout a square of radius r/L, and the omitted distance is at least
r/(2L) once the strength is sufficiently large.
-/

public section

namespace SigmaModel.SpinSource

open ObsTorus SpinContraction

/-- The central square lies below half the auxiliary coarse side. -/
theorem aux_output_lift_eq {L r : ℕ} [NeZero L] (O : Lattice)
    (y : spinWindow O (r / L)) :
    ((spinAux L r).per 1).lift (((spinAux L r).per 1).proj (y.1 - O)) = y.1 - O := by
  have hL : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  have hd := SpinLinearBounds.window_distance y
  have hd' : (↑(r / L) : ℝ) ≤ (r : ℝ) / L := by
    apply (le_div_iff₀ hL).2
    exact_mod_cast Nat.div_mul_le_self r L
  have hm : 8 * (r : ℝ) / L < spinAuxSide L r := by
    have h := Nat.le_ceil (4 * (r : ℝ) / L)
    unfold spinAuxSide
    push_cast
    linarith only [h, show 8 * (r : ℝ) / L = 2 * (4 * (r : ℝ) / L) by ring]
  have hsmall : 2 * euclNorm (y.1 - O) < spinAuxSide L r := by
    linarith only [hd, hd', hm, show 8 * (r : ℝ) / L =
      8 * ((r : ℝ) / L) by ring, show 0 ≤ (r : ℝ) / L by positivity]
  apply LiftGluingProof.square_lift_proj
  simpa [towerSide] using hsmall

/-- Any point outside the central square is at least r/(2L) from its centre. -/
theorem output_omitted_distance {L r : ℕ} [NeZero L] (hr : 2 * L ≤ r)
    (O : Lattice) (y : Lattice) (hy : y ∉ spinWindow O (r / L)) :
    (r : ℝ) / (2 * L) ≤ euclNorm (y - O) := by
  have hL : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  have hR : 2 * (L : ℝ) ≤ r := by exact_mod_cast hr
  have hdiv : (r : ℝ) / (2 * L) ≤ (r / L : ℕ) := by
    have h := Nat.mod_add_div r L
    have hmod : r % L < L := Nat.mod_lt r (NeZero.pos L)
    have h' : (r : ℝ) = (r % L : ℕ) + (L : ℝ) * (r / L : ℕ) := by
      exact_mod_cast h.symm
    have hmod' : (r % L : ℕ) < (L : ℝ) := by exact_mod_cast hmod
    apply (div_le_iff₀ (by positivity : 0 < 2 * (L : ℝ))).2
    nlinarith only [h', hmod', hR]
  refine hdiv.trans ?_
  by_contra! hd
  apply hy
  simp only [spinWindow, Fintype.mem_piFinset, Finset.mem_Icc]
  intro i
  have h := coord_abs_le (y - O) i
  rw [Pi.sub_apply, Int.cast_sub] at h
  obtain ⟨hlo, hhi⟩ := abs_le.mp (h.trans hd.le)
  let s : ℤ := (r / L : ℕ)
  have hs : (s : ℝ) = (r / L : ℕ) := Int.cast_natCast _
  have h₁ : (O i : ℝ) - (s : ℝ) ≤ y i := by linarith
  have h₂ : (y i : ℝ) ≤ O i + (s : ℝ) := by linarith
  exact ⟨by exact_mod_cast h₁, by exact_mod_cast h₂⟩

/-- Periodic extension of a lifted field agrees with its original values on
the central square. -/
theorem aux_output_field_agreement {L r : ℕ} [NeZero L] {E : Type} (O : Lattice)
    (F : Lattice → E) (y : Lattice) (hy : y ∈ spinWindow O (r / L)) :
    F (O + ((spinAux L r).per 1).lift (((spinAux L r).per 1).proj (y - O))) = F y := by
  rw [aux_output_lift_eq O ⟨y, hy⟩]
  congr 1
  abel

end SigmaModel.SpinSource
