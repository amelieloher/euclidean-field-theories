/-
Uses OpenAI's library (`YM`, Apache License 2.0, commit 3456e5e7); nothing is copied from it.
-/
import YMFlowBridge.Defs.Energy

/-!
# Scalar Hessian multiplier

The displayed infinite sums use Lean's totalized `tsum`. For path data
satisfying `PathData.Bounds`, the row and loop series converge on bounded
fields. On that domain `wSesq` is the sesquilinear extension of the scalar
one-site Hessian. The plane waves and their signed pulls are bounded.
See T10.2b1 for the comparison with the Core symbol.
-/

noncomputable section

namespace Bridge

open YMFlow YM YM.Lattice YM.RG

/-- The real part of the Hermitian form `z* M z` of a `4 × 4` complex matrix. -/
def hform (M : Matrix Dir Dir ℂ) (z : Dir → ℂ) : ℝ := (star z ⬝ᵥ M.mulVec z).re

/-- The plane wave `(x, i) ↦ e^{i k·x} z_i`, with the phase of the Core's symbol (`LocalTerms.symbol`). -/
def planeWave (k : Dir → ℝ) (z : Dir → ℂ) : Link ℤ → ℂ :=
  fun e => Complex.exp (Complex.I * ∑ a, (k a : ℂ) * (e.1 a : ℂ)) * z e.2

/-- The signed permutations of the four coordinates (384 of them). -/
abbrev SignedPerm := Equiv.Perm Dir × (Dir → Bool)

/-- A signed permutation as a symmetry of `ℤ⁴` which fixes the origin. -/
def SignedPerm.toSym (σ : SignedPerm) : Sym ℤ := ⟨σ.1, σ.2, 0⟩

/-- The derivative at the flat field of the pull `Sym.pull` by `σ`: `(pullLin σ A)(e) = ± A(e')`, where `e'` is the
image of the link `e` and the sign is `-` if the image is traversed backwards (sections/07-large.tex:6-8). -/
def pullLin (σ : SignedPerm) (A : Link ℤ → ℂ) : Link ℤ → ℂ :=
  fun e => if (σ.toSym.applyLink e).2 then A (σ.toSym.applyLink e).1 else -A (σ.toSym.applyLink e).1

/-- `(curl A)(p)` at the plaquette `(a.offset, a.plaq)` of a slot. -/
def slotCurl (a : Slot) (A : Link ℤ → ℂ) : ℂ := curl A ((a.offset, a.plaq) : Plaq ℤ)

variable {Gg : Gauge}

/-- `Σ_i ν_{q,i} (curl A)(p_{q,i})`, the derivative at the flat field of `Φ_q` in the direction `A`. -/
def rowCurl (R : PathData Gg) (q : PlaqAxes) (A : Link ℤ → ℂ) : ℂ :=
  ∑' i : ℕ, ((R.row q i).1 : ℂ) * slotCurl (R.row q i).2 A

/-- `Σ_j coeff_k(j, j)`, the trace of the coefficients of the `k`-th quadratic atom. -/
def loopTrace (R : PathData Gg) (k : ℕ) : ℝ :=
  ∑ j : Gg.ColorIndex, (R.loop k).coeff fun _ => j

/-- The scalar second derivative of the identity channel, complexified as a
sesquilinear form on bounded fields with the path budgets (A:178–186). -/
def wSesq (R : PathData Gg) (c : Clip) (α : ℝ) (A B : Link ℤ → ℂ) : ℂ :=
  (c.direct : ℂ) * ∑ q : PlaqAxes, star (curl A (((0 : Pt ℤ), q) : Plaq ℤ)) * curl B (((0 : Pt ℤ), q) : Plaq ℤ) +
    ∑ q : PlaqAxes, star (rowCurl R q A) * rowCurl R q B +
    ((α⁻¹ * (Fintype.card Gg.ColorIndex : ℝ)⁻¹ : ℝ) : ℂ) *
      ∑' k : ℕ, (loopTrace R k : ℂ) *
        (star (slotCurl ((R.loop k).leg 0) A) * slotCurl ((R.loop k).leg 1) B +
          star (slotCurl ((R.loop k).leg 1) A) * slotCurl ((R.loop k).leg 0) B)

/-- The multiplier: `(wMult k)_{ii'}` is the average over the 384 signed permutations `σ` of
`wSesq (pullLin σ A_i) (pullLin σ A_{i'})`, `A_i = planeWave k (Pi.single i 1)` (A-correspondence.tex:186). -/
def wMult (R : PathData Gg) (c : Clip) (α : ℝ) (k : Dir → ℝ) : Matrix Dir Dir ℂ :=
  Matrix.of fun i i' => (((Fintype.card SignedPerm : ℝ)⁻¹ : ℝ) : ℂ) *
    ∑ σ : SignedPerm, wSesq R c α (pullLin σ (planeWave k (Pi.single i 1)))
      (pullLin σ (planeWave k (Pi.single i' 1)))

end Bridge
