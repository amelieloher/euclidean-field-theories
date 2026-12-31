/-
Tests of the statements of the Bridge on simple cases. Nothing here proves a target.
-/
import YMFlowBridge.Assembly

namespace Bridge.Tests

open YMFlow YM YM.Lattice YM.RG YM.Wilson
open scoped Matrix.Norms.Frobenius

/-! ## The final statement and the axioms of the assembly -/

/-- The last statement is exactly the required one. -/
example : T11.Stmt = ∀ N, 2 ≤ N → ∀ ε, 0 < ε → ε ≤ 1/4 → Nonempty (YMFlow.Construction N ε) := rfl

#print axioms Bridge.bridge

/-! ## `N = 2` (`n = 0`) -/

/-- OpenAI's record `SU.group 0` has `2 × 2` matrices. -/
example : (G 0).repDim = 2 := rfl

/-- The statements elaborate at `n = 0`, and the assembly gives `SU(2)` with the paper's tolerance `1/4`. -/
example : Inputs 0 → Nonempty (Construction 2 (1 / 4)) := fun H => assembly 0 H (1 / 4) (by norm_num) le_rfl

/-! ## The flat field -/

/-- The read map sends the flat field to the flat field. -/
example (n : ℕ) (L : ℕ+) : read (1 : Field (Torus L) (SU (n + 2))) = 1 := rfl

/-- The flat cover field has trivial plaquettes, so it lies in the small-plaquette locus of every box, for every
`δ > 0` (the locus of T4.4a, T4.4b is not empty). -/
example (Gg : Gauge) (P : Patch) (i : Axis) (δ : ℝ) (hδ : 0 < δ) :
    PlaqSmall P i δ (1 : CoverConfig Gg) := by
  intro p _
  have h1 : faceValue (1 : CoverConfig Gg) p = 1 := by
    simp [faceValue, square, travel, Step.read]
  rw [h1]
  simpa [Gauge.chord, Gauge.mat, norm_zero] using hδ

/-! ## Depth `n = 1` -/

/-- With depth one, `U_{m+1}` is defined only for `m = 0`: the step clause of `Construction` and T9F concern one
step. -/
example (N b : ℕ) (βstar : ℝ) (βs : ℕ → ℝ) (m : ℕ) (h : Defined N b βstar 1 βs (m + 1)) : m = 0 := by
  have := h.1
  omega

/-- The period floor of a prefix family with `M = 0` is `20`. -/
example : max 20 (4 * (0 + 1)) = 20 := rfl

/-! ## Hypotheses are satisfiable, definitions behave as characterised -/

/-- The hypotheses of the first part of T10.1 are satisfiable: `h = 12`, `d = 1`, `βin = 13`, `α = 12`. -/
example : 0 < (1 : ℝ) ∧ (12 : ℝ) ≤ 12 ∧ 3 * (1 : ℝ) ≤ 12 ∧ (12 + 1) / 2 ≤ (13 : ℝ) ∧
    (13 : ℝ) ≤ 2 * (12 + 1) ∧ |(13 : ℝ) - 12 - 1| ≤ 1 / 4 := by
  norm_num

/-- With one tag the quantile rule returns that tag. -/
example (m : Unit → ℝ) (u : ℝ) : quantile m u = () := rfl

/-- The transported energy at equal sides is the energy. -/
example {n : ℕ} {s : ℕ+} (u : Rep (G n) s) (k : ℝ) : repEnergyAt u rfl k = repEnergy u k := rfl

/-- The cutoff is one near the flat field (A-correspondence.tex:204, "The functions~$\chi$ are equal to~$1$ near
the flat field"). -/
example : chi 0 = 1 := chi_of_le (by norm_num)

/-! ## Further definitions and combinations -/

/-- At `k = 0` the plane wave is the constant field `z`. -/
example (z : Dir → ℂ) (e : Link ℤ) : planeWave 0 z e = z e.2 := by simp [planeWave]

/-- The identity signed permutation gives the identity pull. -/
example (A : Link ℤ → ℂ) : pullLin (1, fun _ => false) A = A := by
  funext e
  have h : ({ perm := 1, flip := fun _ => false, shift := 0 } : Sym ℤ).apply e.1 = e.1 := by
    funext k
    simp only [Sym.apply, Sym.sgn, Bool.false_eq_true, if_false, one_mul, Pi.zero_apply, add_zero]
    rfl
  simp [pullLin, Sym.applyLink, SignedPerm.toSym, h]

/-- The Core's parametrisation of the signed permutations has 384 elements, as OpenAI's `Signed`. -/
example : Fintype.card SignedPerm = 384 := by
  simp [SignedPerm, Fintype.card_perm]
  decide

example : Fintype.card Signed = Fintype.card SignedPerm :=
  Fintype.card_congr ⟨fun s => (s.perm, s.flip), fun q => ⟨q.1, q.2⟩, fun _ => rfl, fun _ => rfl⟩

/-- The symbol `K̂₀` vanishes at `k = 0`, so its Hermitian form does too. -/
example (z : Dir → ℂ) : hform (symbolK0 0) z = 0 := by
  have h : hvec 0 = 0 := by
    funext i
    simp [hvec]
  simp [hform, symbolK0, hsq, h]

/-- The parts of T10.2b and T10.2c give the whole (proved in `Statements/Hessian.lean` and
`Statements/Admissible.lean`). -/
example (n : ℕ) : T10_2b1.Stmt n → T10_2b2.Stmt → T10_2b3.Stmt n → T10_2b4.Stmt n → T10_2b.Stmt n :=
  T10_2b.of_parts
example (n : ℕ) : T10_2c1.Stmt n → T10_2c2.Stmt → T10_2c.Stmt n := T10_2c.of_parts

#print axioms Bridge.T10_2b.of_parts
#print axioms Bridge.T10_2c.of_parts

end Bridge.Tests
