module

public import YMFlow.M1.Defs.Forms
public import YMFlow.Defs.Deriv
public import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Derivatives along one-parameter groups and in the coordinates; the norm (e.norm)

the working note for M1, Definition 2.7 (derivatives, unit fields, the gradient) and Definition 2.18(a),(b)
(coordinate derivatives, the bound (e.everyfield), the norm (e.norm)).

* `mixedDeriv G As U` is `∂_{A_1}⋯∂_{A_j}G(U)`: the mixed derivative at `s = 0` of
  `s ↦ G(exp(s_jA_j)⋯exp(s_1A_1)U)`, the derivative `D^j` of Mathlib applied to the unit vectors of
  `ℝ^j` (`mixedDeriv_one`: for `j = 1` it is the derivative of `s ↦ G(exp(sA)U)` at `0`).
* `lieGrad G U e ∈ su(N)` is the gradient: `⟪∇G(U)_e, X⟫ = ∂_{X at e}G(U)` (`inner_lieGrad`).
* `dirDeriv F A es Xs` is the derivative of a function of Lie algebra valued fields in the
  directions `X_i` at the links `e_i`; `dirDerivSup` its largest value over unit directions, in `ℝ≥0∞`.
* `normD` is `‖𝓡‖_D` of (e.norm); `everyFieldSum` the left side of (e.everyfield) for a function given
  with a decomposition into terms of finitely many links (`Decomp`).

Mathlib's derivative is `0` where the function is not differentiable; every statement which uses these
derivatives assumes or proves smoothness, as the note does.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace YMFlow

variable {N : ℕ} {R : Type} [CommRing R] [DecidableEq R]

/-! ## Derivatives along one-parameter groups (Definition 2.7) -/

/-- `exp(s_jA_j)⋯exp(s_1A_1)U`: the factors on one link multiplied in this order (note:285). -/
def expSeq {j : ℕ} (As : Fin j → Field R (Lie N)) (s : Fin j → ℝ) (U : Field R (SU N)) :
    Field R (SU N) :=
  (List.finRange j).foldl (fun V i => expMul (s i • As i) V) U

/-- `∂_{A_1}⋯∂_{A_j}G(U)` (note, Definition 2.7): the mixed derivative at `s = 0` of
`s ↦ G(exp(s_jA_j)⋯exp(s_1A_1)U)`, that is `D^j` of this function of `s ∈ ℝ^j` at `0` applied to the
unit vectors. -/
def mixedDeriv {j : ℕ} (G : Field R (SU N) → ℝ) (As : Fin j → Field R (Lie N)) (U : Field R (SU N)) :
    ℝ :=
  iteratedFDeriv ℝ j (fun s => G (expSeq As s U)) 0 fun i => Pi.single i 1

/-- A unit field at the link `e` (note, Definition 2.7): it vanishes outside `e` and its component
has norm at most one. -/
def IsUnitFieldAt (e : Link R) (A : Field R (Lie N)) : Prop := (∀ f, f ≠ e → A f = 0) ∧ ‖A e‖ ≤ 1

/-- The first derivative of `s ↦ g(s_0)` on `ℝ¹`, applied to the unit vector, is `g'(0)`. -/
theorem iteratedFDeriv_one_comp_single {g : ℝ → ℝ} {d : ℝ} (hg : HasDerivAt g d 0) :
    iteratedFDeriv ℝ 1 (fun s : Fin 1 → ℝ => g (s 0)) 0 (fun i => Pi.single i 1) = d := by
  rw [iteratedFDeriv_one_apply]
  have hp : HasFDerivAt (fun s : Fin 1 → ℝ => s 0)
      (ContinuousLinearMap.proj 0 : (Fin 1 → ℝ) →L[ℝ] ℝ) (0 : Fin 1 → ℝ) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).hasFDerivAt
  have hc : HasFDerivAt (fun s : Fin 1 → ℝ => g (s 0))
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) d).comp
        (ContinuousLinearMap.proj 0 : (Fin 1 → ℝ) →L[ℝ] ℝ)) (0 : Fin 1 → ℝ) :=
    HasFDerivAt.comp (g := g) (0 : Fin 1 → ℝ) hg.hasFDerivAt hp
  rw [hc.fderiv]
  simp

omit [CommRing R] [DecidableEq R] in
theorem expSeq_one (A : Field R (Lie N)) (s : Fin 1 → ℝ) (U : Field R (SU N)) :
    expSeq (fun _ => A) s U = expMul (s 0 • A) U := by
  simp [expSeq, List.finRange_succ]

omit [CommRing R] [DecidableEq R] in
/-- For one direction, `∂_A G(U)` is the derivative of `s ↦ G(exp(sA)U)` at `0` (note, Definition 2.7,
quoting sections/07-large.tex:20), whenever that derivative exists. -/
theorem mixedDeriv_one (G : Field R (SU N) → ℝ) (A : Field R (Lie N)) (U : Field R (SU N)) {d : ℝ}
    (hd : HasDerivAt (fun s : ℝ => G (expMul (s • A) U)) d 0) :
    mixedDeriv G (fun _ : Fin 1 => A) U = d := by
  unfold mixedDeriv
  simp_rw [expSeq_one]
  exact iteratedFDeriv_one_comp_single hd

/-- The field `X` at the link `e` and `0` elsewhere. -/
def atLink {M : Type} [Zero M] (e : Link R) (X : M) : Field R M := Pi.single e X

/-- The gradient `∇G(U)_e ∈ su(N)` (note, Definition 2.7, quoting sections/07-large.tex:24): the vector
of the derivative at `0` of `X ↦ G(exp(X at e)U)` for the inner product of the Lie algebra. -/
def lieGrad (G : Field R (SU N) → ℝ) (U : Field R (SU N)) (e : Link R) : Lie N :=
  (InnerProductSpace.toDual ℝ (Lie N)).symm (fderiv ℝ (fun X : Lie N => G (expMul (atLink e X) U)) 0)

omit [CommRing R] in
/-- The characterisation of the gradient: `⟪∇G(U)_e, X⟫` is the derivative of `X ↦ G(exp(X at e)U)`
at `0` in the direction `X`. -/
theorem inner_lieGrad (G : Field R (SU N) → ℝ) (U : Field R (SU N)) (e : Link R) (X : Lie N) :
    inner ℝ (lieGrad G U e) X = fderiv ℝ (fun X : Lie N => G (expMul (atLink e X) U)) 0 X := by
  unfold lieGrad
  exact InnerProductSpace.toDual_symm_apply

/-! ## Coordinate derivatives (Definition 2.18) -/

/-- The gradient `∂_eF(A) ∈ su(N)` of a function of Lie algebra valued fields in the coordinate `A_e`
(note, Statement 6.10: "the Lie gradient `∂_{e'}`"): the vector of the derivative at `0` of
`X ↦ F(A + (X at e))` for the inner product of the Lie algebra (`inner_coordGrad`). -/
def coordGrad (F : Field R (Lie N) → ℝ) (A : Field R (Lie N)) (e : Link R) : Lie N :=
  (InnerProductSpace.toDual ℝ (Lie N)).symm (fderiv ℝ (fun X : Lie N => F (A + atLink e X)) 0)

omit [CommRing R] in
/-- The characterisation of the coordinate gradient: `⟪∂_eF(A), X⟫` is the derivative of
`X ↦ F(A + (X at e))` at `0` in the direction `X`. -/
theorem inner_coordGrad (F : Field R (Lie N) → ℝ) (A : Field R (Lie N)) (e : Link R) (X : Lie N) :
    inner ℝ (coordGrad F A e) X = fderiv ℝ (fun X : Lie N => F (A + atLink e X)) 0 X := by
  unfold coordGrad
  exact InnerProductSpace.toDual_symm_apply

/-- The derivative of a function `F` of Lie algebra valued fields at `A` in the directions `X_i` at the
links `e_i` (note, Definition 2.18: "in unit directions `X ∈ su(N)` at the named links"): the mixed
derivative at `t = 0` of `t ↦ F(A + Σ_i t_i (X_i at e_i))`. -/
def dirDeriv {j : ℕ} (F : Field R (Lie N) → ℝ) (A : Field R (Lie N)) (es : Fin j → Link R)
    (Xs : Fin j → Lie N) : ℝ :=
  iteratedFDeriv ℝ j (fun t : Fin j → ℝ => F (A + ∑ i, t i • atLink (es i) (Xs i))) 0
    fun i => Pi.single i 1

omit [CommRing R] in
/-- For one direction, `dirDeriv` is the derivative of `t ↦ F(A + t (X at e))` at `0`. -/
theorem dirDeriv_one (F : Field R (Lie N) → ℝ) (A : Field R (Lie N)) (e : Link R) (X : Lie N)
    {d : ℝ} (hd : HasDerivAt (fun t : ℝ => F (A + t • atLink e X)) d 0) :
    dirDeriv F A (fun _ : Fin 1 => e) (fun _ => X) = d := by
  unfold dirDeriv
  simp only [Fin.sum_univ_one]
  exact iteratedFDeriv_one_comp_single hd

/-- `|∂^j F/∂A_{e_1}⋯∂A_{e_j}(A)|`: the largest absolute value of `dirDeriv` over unit directions
`|X_i| ≤ 1` (note, Definition 2.18(b)), in `ℝ≥0∞`. -/
def dirDerivSup {j : ℕ} (F : Field R (Lie N) → ℝ) (A : Field R (Lie N)) (es : Fin j → Link R) : ℝ≥0∞ :=
  ⨆ (Xs : Fin j → Lie N) (_ : ∀ i, ‖Xs i‖ ≤ 1), (‖dirDeriv F A es Xs‖₊ : ℝ≥0∞)

/-- `f` has `j` continuous derivatives along every finite-coordinate slice
`t ↦ f(A + Σ_i t_i (X_i at e_i))`, repeated links allowed. Mathlib's derivative is
`0` where `f` is not differentiable; this predicate excludes that default for the derivatives of
`dirDeriv` up to the order `j`. -/
def SmoothSlices (j : ℕ) (f : Field R (Lie N) → ℝ) : Prop :=
  ∀ (k : ℕ) (A : Field R (Lie N)) (es : Fin k → Link R) (Xs : Fin k → Lie N),
    ContDiff ℝ j (fun t : Fin k → ℝ => f (A + ∑ i, t i • atLink (es i) (Xs i)))

/-- `f` has `j` continuous derivatives **at the field `A`** along every finite-coordinate slice
`t ↦ f(A + Σ_i t_i (X_i at e_i))`, repeated links allowed: the local form of `SmoothSlices` (
Definition 2.18(c) asks for the derivatives only at the fields of the ball `|A| ≤ (log β_m)^D`). Then
`dirDeriv f A es Xs` is a genuine derivative, not Mathlib's default `0`, for `es` of length at most `j`. -/
def SmoothSlicesAt (j : ℕ) (f : Field R (Lie N) → ℝ) (A : Field R (Lie N)) : Prop :=
  ∀ (k : ℕ) (es : Fin k → Link R) (Xs : Fin k → Lie N),
    ContDiffAt ℝ j (fun t : Fin k → ℝ => f (A + ∑ i, t i • atLink (es i) (Xs i))) 0

omit [CommRing R] in
/-- Smoothness along all slices gives smoothness at every field. -/
theorem SmoothSlices.smoothSlicesAt {j : ℕ} {f : Field R (Lie N) → ℝ} (h : SmoothSlices j f)
    (A : Field R (Lie N)) : SmoothSlicesAt j f A :=
  fun k es Xs => (h k A es Xs).contDiffAt

variable [CoordAbs R]

/-- The shape of the norm (e.norm) (note, Definition 2.18(b)) for a given function `dsup j A es`, the
largest absolute value of a derivative of order `j` at the field `A` in unit directions at the links
`es`: the largest, over the orders `j + 1 = 1, 2, 3`, of
`sup_{|A| ≤ (log β)^D} sup_{e_1} Σ_{e_2..e_{j+1}} (1 + diam{e_1..e_{j+1}})^D dsup(A; e_1, …, e_{j+1})`.
`normD` takes the derivatives of a function, `Decomp.formalNormD` the termwise derivatives of a formal
sum. In `ℝ≥0∞`. -/
def normDOf (dsup : (j : ℕ) → Field R (Lie N) → (Fin j → Link R) → ℝ≥0∞) (β D : ℝ) : ℝ≥0∞ :=
  ⨆ j ∈ Finset.range 3, ⨆ (A : Field R (Lie N)) (_ : ∀ e, ‖A e‖ ≤ Real.log β ^ D), ⨆ e₁ : Link R,
    ∑' es : Fin j → Link R,
      ENNReal.ofReal ((1 + (tupleDiam (Fin.cons e₁ es : Fin (j + 1) → Link R) : ℝ)) ^ D) *
        dsup (j + 1) A (Fin.cons e₁ es : Fin (j + 1) → Link R)

/-- `‖𝓡‖_D` of (e.norm) (note, Definition 2.18(b)), for a function `F` of the Lie algebra valued fields
on a lattice `R⁴` (`ℤ⁴` or a torus), the coefficient `β` and a **real** `D ≥ 1` (the note's `D` is
real; real powers `(log β)^D`, `(1 + diam)^D`): the largest, over `j = 1, 2, 3`, of
`sup_{|A| ≤ (log β)^D} sup_{e_1} Σ_{e_2..e_j} (1 + diam{e_1..e_j})^D |∂^jF/∂A_{e_1}⋯∂A_{e_j}(A)|`,
the derivatives in unit directions (`dirDerivSup`; the note also allows the coordinates of an
orthonormal basis, which changes the norm by a factor depending only on `N`). In `ℝ≥0∞`. -/
def normD (F : Field R (Lie N) → ℝ) (β D : ℝ) : ℝ≥0∞ :=
  normDOf (fun _ A es => dirDerivSup F A es) β D

/-- A fixed decomposition into terms, each a function of the links of a finite set (note, Definition
2.18: "together with a fixed decomposition of `𝓡_m` into terms `𝔯`, each a function of finitely many
links"). Nothing here says that the terms sum to a given function: that is `Decomp.RealizesOn`; on
`ℤ⁴` the sum need not converge, and only the formal derivatives (`Decomp.FormalDeriv`) are used. -/
structure Decomp (R : Type) [CommRing R] [DecidableEq R] (N : ℕ) where
  /-- The index set of the terms. -/
  ι : Type
  /-- The terms. -/
  term : ι → Field R (Lie N) → ℝ
  /-- The finite set of links on which each term depends. -/
  supp : ι → Finset (Link R)
  dep : ∀ i, DependsOn (term i) (supp i : Set (Link R))

/-- The sum of the terms, a `tsum`: it is `0` where the terms are not summable (a
decomposition with divergent sums has the value `0` here). Use it only together with
`Decomp.RealizesOn`, which gives absolute convergence and the value. -/
def Decomp.sum (d : Decomp R N) (A : Field R (Lie N)) : ℝ := ∑' i, d.term i A

/-- The decomposition `d` realizes the function `f` on the set `dom` of fields: at every field of `dom`
the terms are absolutely summable with sum `f A`. -/
def Decomp.RealizesOn (d : Decomp R N) (dom : Set (Field R (Lie N))) (f : Field R (Lie N) → ℝ) :
    Prop :=
  ∀ A ∈ dom, Summable (fun i => |d.term i A|) ∧ HasSum (fun i => d.term i A) (f A)

omit [CoordAbs R] in
theorem Decomp.RealizesOn.sum_eq {d : Decomp R N} {dom : Set (Field R (Lie N))}
    {f : Field R (Lie N) → ℝ} (h : d.RealizesOn dom f) {A : Field R (Lie N)} (hA : A ∈ dom) :
    d.sum A = f A := (h A hA).2.tsum_eq

/-- The formal derivative of the sum of the terms (on `ℤ⁴`, where the sum of the values need not
converge): the termwise derivatives in the directions `X_i` at the links `e_i` have the sum `z`. -/
def Decomp.FormalDeriv {j : ℕ} (d : Decomp R N) (A : Field R (Lie N)) (es : Fin j → Link R)
    (Xs : Fin j → Lie N) (z : ℝ) : Prop :=
  HasSum (fun i => dirDeriv (d.term i) A es Xs) z

/-- The termwise derivatives of `d` at the field `A` (an arbitrary background, not only the flat field)
in the directions `X_i` at the links `e_i` are absolutely summable. Only under this
condition is `Decomp.formalDirDeriv` the derivative of the formal sum. -/
def Decomp.FormalSummable {j : ℕ} (d : Decomp R N) (A : Field R (Lie N)) (es : Fin j → Link R)
    (Xs : Fin j → Lie N) : Prop :=
  Summable fun i => |dirDeriv (d.term i) A es Xs|

/-- The derivative of the formal sum of the terms of `d` at `A` in the directions `X_i` at the links
`e_i`: the sum of the termwise derivatives (a `tsum`, `0` where they are not summable; use it with
`Decomp.FormalSummable`). On a torus, where the sum of the values converges, it is the derivative of
the sum when the terms are smooth and the derivatives summable (expected). -/
def Decomp.formalDirDeriv {j : ℕ} (d : Decomp R N) (A : Field R (Lie N)) (es : Fin j → Link R)
    (Xs : Fin j → Lie N) : ℝ :=
  ∑' i, dirDeriv (d.term i) A es Xs

omit [CoordAbs R] in
/-- The termwise sum with value `z` is `formalDirDeriv`. -/
theorem Decomp.FormalDeriv.formalDirDeriv_eq {j : ℕ} {d : Decomp R N} {A : Field R (Lie N)}
    {es : Fin j → Link R} {Xs : Fin j → Lie N} {z : ℝ} (h : d.FormalDeriv A es Xs z) :
    d.formalDirDeriv A es Xs = z :=
  h.tsum_eq

/-- The largest absolute value of `formalDirDeriv` over unit directions `|X_i| ≤ 1`, in `ℝ≥0∞`. -/
def Decomp.formalDirDerivSup {j : ℕ} (d : Decomp R N) (A : Field R (Lie N)) (es : Fin j → Link R) :
    ℝ≥0∞ :=
  ⨆ (Xs : Fin j → Lie N) (_ : ∀ i, ‖Xs i‖ ≤ 1), (‖d.formalDirDeriv A es Xs‖₊ : ℝ≥0∞)

/-- The left side of (e.everyfield) (note, Definition 2.18(a)): the sum over the terms which depend on
`e` and on a link at distance at least `R'` from `e`, and over the links `e_2..e_j`, of the largest
derivative in unit directions. "Depend on" is read on the declared sets of links. -/
def everyFieldSum (d : Decomp R N) (A : Field R (Lie N)) (e : Link R) (R' : ℝ) (j : ℕ) : ℝ≥0∞ :=
  ∑' i : {i : d.ι // e ∈ d.supp i ∧ ∃ f ∈ d.supp i, R' ≤ (ldist e f : ℝ)},
    ∑' es : Fin j → Link R, dirDerivSup (d.term i.1) A (Fin.cons e es : Fin (j + 1) → Link R)

/-- The bound (e.everyfield) for one decomposition, with constants `c`, `C` and coefficient `β`: every
term has six continuous derivatives along the finite-coordinate slices (so that the derivatives are
not Mathlib's default `0`), and the bound holds for every field `A`, link `e`, `R' ≥ 0` and
`1 ≤ j ≤ 6`. -/
def EveryFieldAt (c C β : ℝ) (d : Decomp R N) : Prop :=
  (∀ i, SmoothSlices 6 (d.term i)) ∧ ∀ (A : Field R (Lie N)) (e : Link R) (R' : ℝ), 0 ≤ R' → ∀ j ∈ Finset.range 6,
    everyFieldSum d A e R' j ≤
      ENNReal.ofReal (C * β ^ C * Real.exp (-(c * R') / (1 + Real.log β ^ 2)))

/-- The norm (e.norm) of a formal sum on `ℤ⁴` (note, Definition 2.18(b) for functions on `ℤ⁴`, whose
values need not converge): the norm with the termwise derivatives `Decomp.formalDirDeriv` (
formal cover actions need their own order predicate, `IsOrderUZ`). -/
def Decomp.formalNormD (d : Decomp R N) (β D : ℝ) : ℝ≥0∞ :=
  normDOf (fun _ A es => d.formalDirDerivSup A es) β D

end YMFlow
