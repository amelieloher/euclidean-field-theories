module

public import YMFlow.Paper.Defs.S11
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# The calculus of `t`-kernels (Section 11, l.covariant (iii)-(iv))

The paper, sections/11-coefficients.tex:114-141. The module `S11` defines kernels, `t`-kernels, their
product modulo `t³`, the adjoint, covariance, the symbol and the trace. Defined here:
* complex kernels and `t`-kernels (the resolvent `(λ - 𝒪)⁻¹` has complex coefficients), the identity
  `t`-kernel, blocks of `t`-kernels on sums of coordinate spaces;
* the inverse of a `t`-kernel (11:133 and the proof 11:155: the inverse of the translation invariant part
  `𝒪^{[0]}` by the inverse of its symbol, then the Neumann series in `t𝒪^{[1]} + t²𝒪^{[2]}` truncated at
  `t²`), and the resolvent;
* the holomorphic functional calculus `f(𝒪) = (2πi)⁻¹∮ f(λ)(λ - 𝒪)⁻¹ dλ` (11:133-137), on a circle in the
  right half plane around the eigenvalues of all `𝒪̂_0(k)` fixed by bounds of the symbol;
* `Tr log 𝒪` and `𝔧(𝒜) = ½ Tr log(𝒜𝒜*)` (11:138-141), coefficient by coefficient in `t`.
The rules of the calculus (multiplicativity, the trace derivative, independence of the contour by
Cauchy's theorem, `𝔧(𝒜𝒜') = 𝔧(𝒜) + 𝔧(𝒜')`) are statements (l.covariant).

Domains: compositions, symbols, inverses and the calculus are the paper's objects
for covariant `t`-kernels (11:104-110: exponentially decaying coefficients, so every `tsum` converges
absolutely) whose part at `t = 0` has an invertible symbol (for the inverse) or a symbol with spectrum in the
right half plane (for the calculus). Outside, the formulas return a value of Mathlib's conventions (`0` for
a divergent `tsum` or a singular matrix); a statement reading them asserts these conditions.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace YMFlow

/-! ## Complex kernels and `t`-kernels -/

/-- A kernel with complex matrices (11:104 with complex coefficients). -/
abbrev KernelC (ι ι' : Type) : Type := Pt ℤ → Pt ℤ → Matrix ι ι' ℂ

/-- The composition of complex kernels, `(𝒪𝒪')(y,y'') = Σ_{y'} 𝒪(y,y')𝒪'(y',y'')`. -/
def KernelC.comp {ι ι' ι'' : Type} [Fintype ι'] (O : KernelC ι ι') (O' : KernelC ι' ι'') : KernelC ι ι'' :=
  fun y y'' => ∑' y', O y y' * O' y' y''

/-- A complex `t`-kernel: the coefficients of `t^0, t^1, t^2`. -/
abbrev TKernelC (ι ι' : Type) : Type := Fin 3 → KernelC ι ι'

/-- A real kernel as a complex one. -/
def KernelM.toC {ι ι' : Type} (O : KernelM ι ι') : KernelC ι ι' := fun y y' => (O y y').map (↑)

/-- A real `t`-kernel as a complex one. -/
def TKernel.toC {ι ι' : Type} (O : TKernel ι ι') : TKernelC ι ι' := fun n => (O n).toC

/-- The real part of a complex `t`-kernel, entrywise. -/
def TKernelC.re {ι ι' : Type} (O : TKernelC ι ι') : TKernel ι ι' := fun n y y' => (O n y y').map Complex.re

/-- The identity `t`-kernel `1` (coefficient `1` of `t^0` on the diagonal, zero otherwise). The constant
`1` of the function type `TKernel ι ι` is not this kernel. -/
def TKernel.one {ι : Type} [DecidableEq ι] : TKernel ι ι := fun n y y' => if n = 0 ∧ y = y' then 1 else 0

/-- The complex identity `t`-kernel. -/
def TKernelC.one {ι : Type} [DecidableEq ι] : TKernelC ι ι := fun n y y' => if n = 0 ∧ y = y' then 1 else 0

/-- The `t`-kernel with the blocks `A`, `B` side by side, from `E' ⊕ E''` to `E` (Mathlib
`Matrix.fromCols`). -/
def TKernel.fromCols {ι κ κ' : Type} (A : TKernel ι κ) (B : TKernel ι κ') : TKernel ι (κ ⊕ κ') :=
  fun n y y' => Matrix.fromCols (A n y y') (B n y y')

/-- The `t`-kernel with the blocks `A` above `B`, from `E'` to `E ⊕ E''` (Mathlib `Matrix.fromRows`). -/
def TKernel.fromRows {ι ι' κ : Type} (A : TKernel ι κ) (B : TKernel ι' κ) : TKernel (ι ⊕ ι') κ :=
  fun n y y' => Matrix.fromRows (A n y y') (B n y y')

/-- The `t`-kernel of a family of operators given by their matrix elements: `F t y a y' a'` is the
coefficient `(a, a')` of the operator at `t` between the coordinates at `y` and at `y'`; the `t`-kernel is
its Taylor polynomial of degree two in `t` at `t = 0` (11:111-113, `taylorCoeff`). It is the paper's
`t`-kernel when the entries are twice differentiable in `t` with the bounds of 11:113. `tKernelOf`
is the case of fine fields on both sides. -/
def tKernelGen {ι ι' : Type} (F : ℝ → Pt ℤ → ι → Pt ℤ → ι' → ℝ) : TKernel ι ι' :=
  fun n y y' a a' => taylorCoeff n fun t => F t y a y' a'

/-! ## Inverses and resolvents -/

/-- The symbol `Σ_z 𝒪(0,z)e^{ik·z}` of a kernel, read on the row `y = 0` (11:111; for a translation
invariant kernel `𝒪(0,z) = 𝒪_z`). -/
def KernelC.symbol0 {ι ι' : Type} (O : KernelC ι ι') (k : Dir → ℝ) : Matrix ι ι' ℂ :=
  fun i j => ∑' z : Pt ℤ, O 0 z i j * ewave k z

/-- The inverse of a translation invariant kernel by the inverse of its symbol (proof of l.covariant (iii),
11:155): `𝒪⁻¹(y,y') = (2π)^{-4}∫_{[-π,π]⁴} 𝒪̂(k)⁻¹ e^{-ik·(y'-y)} dk`. The paper's inverse when the kernel
is translation invariant with exponentially decaying coefficients and its symbol is invertible for
every `k` (then the inverse symbol is analytic in a strip and the kernel decays exponentially). -/
def KernelC.invTI {ι : Type} [Fintype ι] [DecidableEq ι] (O : KernelC ι ι) : KernelC ι ι :=
  fun y y' i j => ((((2 * Real.pi) ^ 4)⁻¹ : ℝ) : ℂ) *
    ∫ k in kbox, (O.symbol0 k)⁻¹ i j * star (ewave k (y' - y))

/-- **The inverse of a `t`-kernel** (l.covariant (iii), 11:133, proof 11:155): with `M_0` the inverse of
`𝒪^{[0]}` (`KernelC.invTI`), the Neumann series truncated at `t²`:
`M_0 - t M_0𝒪^{[1]}M_0 + t²(M_0𝒪^{[1]}M_0𝒪^{[1]}M_0 - M_0𝒪^{[2]}M_0)`. The paper's covariant inverse when `𝒪`
is a covariant `t`-kernel (so that `𝒪^{[0]}` is translation invariant) with `𝒪̂_0(k)` invertible for
every `k`; that it is a two-sided inverse is the lemma. -/
def TKernelC.inv {ι : Type} [Fintype ι] [DecidableEq ι] (O : TKernelC ι ι) : TKernelC ι ι :=
  let M0 := KernelC.invTI (O 0)
  ![M0, -(M0.comp ((O 1).comp M0)),
    M0.comp ((O 1).comp (M0.comp ((O 1).comp M0))) - M0.comp ((O 2).comp M0)]

/-- The inverse of a real `t`-kernel (l.covariant (iii)): the real part of `TKernelC.inv`. The inverse of a
real `t`-kernel is real, so the real part is the identity on the domain of `TKernelC.inv`. -/
def TKernel.inv {ι : Type} [Fintype ι] [DecidableEq ι] (O : TKernel ι ι) : TKernel ι ι :=
  (TKernelC.inv O.toC).re

/-- The resolvent `(z - 𝒪)⁻¹` (11:155), a complex `t`-kernel; the paper's for `z` off the eigenvalues of all
`𝒪̂_0(k)`, `𝒪` covariant. -/
def TKernel.resolvent {ι : Type} [Fintype ι] [DecidableEq ι] (O : TKernel ι ι) (z : ℂ) : TKernelC ι ι :=
  TKernelC.inv (z • TKernelC.one - O.toC)

/-! ## The holomorphic functional calculus -/

/-- The Frobenius norm `(Σ |M_{ij}|²)^{1/2}` of a complex matrix; it bounds the eigenvalues of a
Hermitian matrix in absolute value. -/
def frobC {ι ι' : Type} [Fintype ι] [Fintype ι'] (M : Matrix ι ι' ℂ) : ℝ :=
  Real.sqrt (∑ i, ∑ j, ‖M i j‖ ^ 2)

/-- An upper bound `sup_k |𝒪̂_0(k)|` (Frobenius norm) for the eigenvalues of all `𝒪̂_0(k)`; finite for a
kernel with exponentially decaying coefficients. -/
def TKernel.specHi {ι : Type} [Fintype ι] (O : TKernel ι ι) : ℝ :=
  ⨆ k : Dir → ℝ, frobC ((O.toC 0).symbol0 k)

/-- A lower bound `(sup_k |𝒪̂_0(k)⁻¹|)⁻¹` for the eigenvalues of all `𝒪̂_0(k)` when these are positive
definite (Frobenius norm of the inverse). -/
def TKernel.specLo {ι : Type} [Fintype ι] [DecidableEq ι] (O : TKernel ι ι) : ℝ :=
  (⨆ k : Dir → ℝ, frobC (((O.toC 0).symbol0 k)⁻¹))⁻¹

/-- The centre `(lo/2 + 2hi)/2` of the circle through `lo/2` and `2hi`, the contour of the holomorphic
calculus for an operator whose eigenvalues lie in `[lo, hi]`, `0 < lo` (11:137, 11:236: a contour in the
right half plane around the eigenvalues). -/
def holoCentre (lo hi : ℝ) : ℂ := ((lo / 2 + 2 * hi) / 2 : ℝ)

/-- The radius `(2hi - lo/2)/2` of the circle through `lo/2` and `2hi`. -/
def holoRadius (lo hi : ℝ) : ℝ := (2 * hi - lo / 2) / 2

/-- The centre of the contour of `f(𝒪)`: `holoCentre specLo specHi`. -/
def TKernel.contourC {ι : Type} [Fintype ι] [DecidableEq ι] (O : TKernel ι ι) : ℂ :=
  holoCentre O.specLo O.specHi

/-- The radius of the contour of `f(𝒪)`: `holoRadius specLo specHi`. -/
def TKernel.contourR {ι : Type} [Fintype ι] [DecidableEq ι] (O : TKernel ι ι) : ℝ :=
  holoRadius O.specLo O.specHi

/-- **`f(𝒪) = (2πi)⁻¹∮ f(λ)(λ - 𝒪)⁻¹ dλ`** (l.covariant (iii), 11:133-137), coefficient by coefficient and
entry by entry, over the circle through `specLo/2` and `2 specHi` (Mathlib `circleIntegral`). For a
covariant self-adjoint `𝒪` with `𝒪̂_0(k)` positive definite for every `k`, `0 < specLo` and all eigenvalues
of the `𝒪̂_0(k)` lie in `[specLo, specHi]`, so this circle lies in the right half plane around them, and
for `f` holomorphic in the right half plane this is the paper's `f(𝒪)`; any other such contour gives the
same `t`-kernel by Cauchy's theorem (a statement). -/
def TKernel.holoC {ι : Type} [Fintype ι] [DecidableEq ι] (f : ℂ → ℂ) (O : TKernel ι ι) : TKernelC ι ι :=
  fun n y y' i j => (2 * Real.pi * Complex.I)⁻¹ *
    ∮ z in C(O.contourC, O.contourR), f z * O.resolvent z n y y' i j

/-- **`log 𝒪`** (l.covariant (iii)-(iv), 11:137-141): `f(𝒪)` for the principal logarithm (holomorphic in the
right half plane), a real `t`-kernel (the real part of `holoC`; `log` is real on the positive axis, so
`log 𝒪` is real on the domain of `holoC`). -/
def TKernel.logT {ι : Type} [Fintype ι] [DecidableEq ι] (O : TKernel ι ι) : TKernel ι ι :=
  (O.holoC Complex.log).re

/-- `[tⁿ] Tr log 𝒪` (11:137-141; `TKernel.Tr`). -/
def TKernel.trLog {ι : Type} [Fintype ι] [DecidableEq ι] (O : TKernel ι ι) (n : Fin 3) : ℝ :=
  O.logT.Tr n

/-- **`[tⁿ] 𝔧(𝒜)`, `𝔧(𝒜) = ½ Tr log(𝒜𝒜*)`** (l.covariant (iv), 11:138-141), for a covariant `t`-kernel `𝒜` from
`E'` to `E` with a covariant inverse (then `𝒜𝒜*` is self-adjoint with positive definite symbol at `t = 0`). -/
def jfrak {ι ι' : Type} [Fintype ι] [Fintype ι'] [DecidableEq ι] (A : TKernel ι ι') (n : Fin 3) : ℝ :=
  (1 / 2) * (A.mul A.adj).trLog n

end YMFlow
