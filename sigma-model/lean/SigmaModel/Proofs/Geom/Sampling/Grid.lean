module

public import SigmaModel.Statements.Geom.ProfileSampling
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Fintype.BigOperators

/-!
# Counting translated lattice support, P2:L3982–3990
The box count adapts SigmaModel/Proofs/Bg/Gauss/Cutoff/FlatCutoff.lean
in this repository to Euclidean coordinates.
-/

@[expose] public section

namespace SigmaModel.Sampling

noncomputable section

/-- Embedding of the integer lattice in the plane. -/
def latticeVector (p : Bg.Lattice) : E2 := WithLp.toLp 2 (fun i => (p i : ℝ))

theorem latticeVector_add (p q : Bg.Lattice) :
    latticeVector (p + q) = latticeVector p + latticeVector q := by
  unfold latticeVector
  rw [← WithLp.toLp_add]
  congr 1
  funext i
  simp

/-- Finite box containing all lattice sites in a translated Euclidean ball. -/
def gridBox (a : E2) (R : ℝ) : Finset Bg.Lattice :=
  Fintype.piFinset fun i => Finset.Icc ⌊a i - R⌋ ⌈a i + R⌉

theorem mem_gridBox {a : E2} {R : ℝ} {z : Bg.Lattice}
    (hz : ‖latticeVector z - a‖ ≤ R) : z ∈ gridBox a R := by
  apply Fintype.mem_piFinset.mpr
  intro i
  have hi := (PiLp.norm_apply_le (latticeVector z - a) i).trans hz
  have hi' : |(z i : ℝ) - a i| ≤ R := by simpa [latticeVector, Real.norm_eq_abs] using hi
  obtain ⟨hl, hu⟩ := abs_le.mp hi'
  exact Finset.mem_Icc.mpr
    ⟨Int.cast_le.mp ((Int.floor_le _).trans (by linarith)),
      Int.cast_le.mp ((show (z i : ℝ) ≤ a i + R by linarith).trans (Int.le_ceil _))⟩

theorem gridBox_card (a : E2) {R : ℝ} (hR : 0 ≤ R) :
    ((gridBox a R).card : ℝ) ≤ (2 * R + 3) ^ 2 := by
  have hcard (i : Fin 2) : ((Finset.Icc ⌊a i - R⌋ ⌈a i + R⌉).card : ℝ) ≤
      2 * R + 3 := by
    have hle : ⌊a i - R⌋ ≤ ⌈a i + R⌉ + 1 := by
      apply (Int.cast_le (R := ℝ)).mp
      push_cast
      linarith [Int.floor_le (a i - R), Int.le_ceil (a i + R)]
    have hh := congrArg (fun z : ℤ => (z : ℝ)) (Int.card_Icc_of_le _ _ hle)
    push_cast at hh
    rw [hh]
    linarith [Int.ceil_lt_add_one (a i + R), Int.lt_floor_add_one (a i - R)]
  unfold gridBox
  rw [Fintype.card_piFinset, Nat.cast_prod, Fin.prod_univ_two, pow_two]
  exact mul_le_mul (hcard 0) (hcard 1) (Nat.cast_nonneg _) (by positivity)

end
end SigmaModel.Sampling
