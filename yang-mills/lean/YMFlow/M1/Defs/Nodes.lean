module

public import YMFlow.M1.Defs.Event
public import YMFlow.M1.Defs.Fourier
public import YMFlow.M1.Defs.Derivs
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.GiryMonad

/-!
# Definitions for the remaining items

The notions which the statements use and which the eight sample statements did not need.
Each definition is total; where it is meaningful only on a class of inputs, the statement which uses
it carries the class (as for the other files of this folder).

* `curlStar`, `divergence` (Statements 4.8, 4.18, 8.9): the adjoint of `curl` on plaquette fields
  with finite support, and the divergence of a link field.
* `derivForm`, `coverForm` (2.16(b), 2.19, 2.20, 6.1, 8.8): the derivative form `D^lG(1)` of a
  function of finitely many links, and of a formal cover sum `Σ_x Σ_X a_X ∘ θ_x` (positive order
  only), as forms of Definition 2.7. `Form.pull`, `Form.SymInv`, `Form.TransInv`: invariance of forms.
* `torusSum`, `coverMixedTerm`, `coverMixedDeriv`, `CoverMixedSummable`, `FibreLifts`,
  `coverFibreDeriv`, `CoverFibreSummable` (6.3, 6.4(d)): derivatives of a formal cover sum at an
  arbitrary field, and the sums over the lifts of torus links.
* `Kern.HasMaxwell`, `Kern.SymInv` (4.6, 4.10, 4.13, 6.1, 7.1): the Maxwell coefficient
  (sections/03-perturbative.tex:14: the unique `π` with `|K̂(k) - π K̂₀(k)| ≤ C|k|³`) and the
  invariance under the 384 point symmetries.
* `Flow.stepKernel`, `Flow.kernelFrom0` (2.15(a), 5.1(ii), 9.1): the law of `U_{m+1}` given `U_m = U`,
  and the law of `U_m` given `U_0 = U` (`m` block averages).
* `Flow.chainSpace`, `Flow.chainLaw`, `Flow.chainU`, `Flow.chainDrop` (2.14, 5.1(i)): the joint
  realization of all levels on one product space.
* `covMatT`, `fieldOfCoord`, `gaussExpT`, `Flow.ZExp`, `Flow.interpGrad` (6.11, 6.13, 6.14, 8.7):
  the Gaussian field `Z^Λ` on the free fine links of a torus with covariance `Γ^Λ`, its
  expectations, and the interpolated gradient `f_{[e]}`.
* `covMatGen`, `gaussPolyExpGen`, `GaussPolyAbsConv` (4.19): the expectation of a polynomial for a
  Gaussian field with a general covariance `Γ(e,a; e',a')`, and its guard (absolute convergence);
  `gaussPolyExp_eq_gen` (proved): the scalar case.
* `scalarCov`, `coordVec`, `IsCentredGaussianField`, `IsIndepGaussianFamily`, `IsMeanSquareSpan`
  (Definition 4.1, Realization; 4.15): Gaussian fields as random variables on one probability space,
  and the `L²` coupling of 4.15.
* `plaqCount`, `Flow.Upsilon` (5.7, 5.9): `𝒩_t(U)` and `Υ = S - S(1) - H + H(1)`.
* `Kern.VanishesOnGrad` (4.4, 4.6); `formGaussExp` (8.8: `E[P_k(A_M)]`).
* `fineVar`, `Poly.toLocal` (8.2): a polynomial on `ℤ⁴` read in the coordinates of the fine torus.
* `Flow.attachPt`, `Flow.chainAgree` (5.1(i)): the variables attached to a set of points of `Λ_0`.
* `cubeCount`, `CubeIdx`, `InCubeK`, `InY0`, `InternalY0`, `InternalK`, `cubeSym`, `restrictY0`,
  `Flow.SY0`, `Flow.G0`, `Flow.Z0`, `Flow.Zfull` (5.8): the cubes, `Θ_Y`, `S_{Y_0}`, `𝒢_0`, `𝒵_0`, `𝒵`.
* `EventSetting.Vof`, `EventSetting.hOf` (6.15): the coarse field `V(B')` and `h(B')`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace YMFlow

variable {N : ℕ}

/-! ## The adjoint of `curl` and the divergence -/

/-- `curl* F` for a plaquette field `F` (Statements 4.8, 4.18, 8.9): at the link `e` the sum over the
plaquettes `p` with `e` on their boundary of `±F(p)`, with the sign of `e` in `(curl A)(p)`. So
`⟨curl* F, A⟩ = Σ_p F(p) (curl A)(p)` for finitely supported `F` (expected); `curl* 1_p` is the test
field of `(curl A)(p) = ⟨curl* 1_p, A⟩` (note:980, 1953). -/
def curlStar {M : Type} [AddCommGroup M] [Module ℝ M] (F : Plaq ℤ → M) (e : Link ℤ) : M :=
  ∑ p ∈ plaqAround {e}, curl (unitField e) p • F p

/-- The divergence `Σ_i (A_{(x-e_i,i)} - A_{(x,i)})` of a link field at the point `x` (Statement 4.8). -/
def divergence {M : Type} [AddCommGroup M] (A : Field ℤ M) (x : Pt ℤ) : M :=
  ∑ i : Dir, (A (x - unit i, i) - A (x, i))

/-! ## Derivative forms at the flat field -/

/-- `D^lG(1)` as a form of Definition 2.7, for a function `G` of the links of the finite set `X`: at
links `e_1, …, e_l` of `X` the multilinear map `(X_1, …, X_l) ↦ D^lG(1)[X_1 at e_1, …, X_l at e_l]`
(the Core's `derivX` in the exponential chart at the flat field, composed with the insertions at the
links); `0` if some `e_i ∉ X`, where the derivative of a function of the links of `X` vanishes. -/
def derivForm (G : Field ℤ (SU N) → ℝ) (X : Finset (Link ℤ)) (l : ℕ) : Form N l := fun es =>
  if h : ∀ i, es i ∈ X then
    (derivX G X 1 l).compContinuousLinearMap
      (fun i => ContinuousLinearMap.single ℝ (fun _ : X => Lie N) ⟨es i, h i⟩)
  else 0

/-- The links `X + x`. -/
def shiftLinks (x : Pt ℤ) (X : Finset (Link ℤ)) : Finset (Link ℤ) := X.image fun e => (e.1 + x, e.2)

/-- `D^lW(1)` for the formal cover sum `W = Σ_{x ∈ ℤ⁴} Σ_X a_X ∘ θ_x` on `ℤ⁴`, differentiated term by
term (Statements 2.16(b), 2.19; sections/03-perturbative.tex:10-12), for a **positive** order `l`
(the argument `1 ≤ l`: at `l = 0` the sum would be the divergent sum of the values, which
the note never uses): the sum over `(x, X)` of the derivative forms of `a_X ∘ θ_x`, a function of the
links `X + x`. The sum is a `tsum` of forms, coefficient by coefficient; `CoverFormSummable` says
that it converges absolutely, which for a family with part (i) of Definition d.admissible is
Statement 2.19 (expected). -/
def coverForm (a : Finset (Link ℤ) → Field ℤ (SU N) → ℝ) (l : ℕ) (_hl : 1 ≤ l) : Form N l :=
  fun es => ∑' t : Pt ℤ × Finset (Link ℤ),
    derivForm (fun U => a t.2 (translate t.1 U)) (shiftLinks t.1 t.2) l es

/-- The coefficient sum of `coverForm` at the links `e_1, …, e_l` converges absolutely (in the
operator norm of the coefficients). -/
def CoverFormSummable (a : Finset (Link ℤ) → Field ℤ (SU N) → ℝ) (l : ℕ) (es : Fin l → Link ℤ) :
    Prop :=
  Summable fun t : Pt ℤ × Finset (Link ℤ) =>
    ‖derivForm (fun U => a t.2 (translate t.1 U)) (shiftLinks t.1 t.2) l es‖

/-! ## Derivatives of a formal cover sum at an arbitrary field (Statements 6.3, 6.4(d)) -/

/-- The sum `W^Λ(U) = Σ_{x ∈ Λ} Σ_X a_X(θ_x per U)` of a family on the torus of side `L`
(sections/02-construction.tex:48); for the family of local terms `W`, `W.onTorus` (proved equal,
`LocalTerms.onTorus_eq_torusSum`). -/
def torusSum (a : Finset (Link ℤ) → Field ℤ (SU N) → ℝ) {L : ℕ+} (U : Field (Torus L) (SU N)) : ℝ :=
  ∑ x : Pt (Torus L), ∑' X : Finset (Link ℤ), a X (translate (liftPt x) (periodic L U))

theorem LocalTerms.onTorus_eq_torusSum {c : ℝ} {Cj : ℕ → ℝ} (W : LocalTerms N c Cj) {L : ℕ+}
    (U : Field (Torus L) (SU N)) : W.onTorus U = torusSum W.a U := rfl

/-- The term `(x, X)` of the derivative of the formal cover sum `Σ_x Σ_X a_X ∘ θ_x` at a field `U` of
`ℤ⁴` (any field, not only the flat one) in the directions `A_1, …, A_j` (Definition 2.7,
the mixed derivative `mixedDeriv` of the group action, repeated links allowed). -/
def coverMixedTerm (a : Finset (Link ℤ) → Field ℤ (SU N) → ℝ) {j : ℕ} (As : Fin j → Field ℤ (Lie N))
    (U : Field ℤ (SU N)) (t : Pt ℤ × Finset (Link ℤ)) : ℝ :=
  mixedDeriv (fun V => a t.2 (translate t.1 V)) As U

/-- The terms `coverMixedTerm` are absolutely summable over `(x, X)`. -/
def CoverMixedSummable (a : Finset (Link ℤ) → Field ℤ (SU N) → ℝ) {j : ℕ}
    (As : Fin j → Field ℤ (Lie N)) (U : Field ℤ (SU N)) : Prop :=
  Summable fun t => |coverMixedTerm a As U t|

/-- The derivative of order `j ≥ 1` of the formal cover sum at `U` in the directions `A_i`, term by
term: the `tsum` of `coverMixedTerm` (`0` where it does not converge; use with
`CoverMixedSummable`). The order is positive (the argument `1 ≤ j`), as for `coverForm`. -/
def coverMixedDeriv (a : Finset (Link ℤ) → Field ℤ (SU N) → ℝ) {j : ℕ} (_hj : 1 ≤ j)
    (As : Fin j → Field ℤ (Lie N)) (U : Field ℤ (SU N)) : ℝ :=
  ∑' t, coverMixedTerm a As U t

/-- The lifts to `ℤ⁴` of the links `e_2, …, e_{j+1}` of a torus: one link of `ℤ⁴` above each (note,
Statement 6.3: "the links `e'_2, …, e'_l` of `ℤ⁴` above `e_2, …, e_l`"). -/
abbrev FibreLifts {L : ℕ+} {j : ℕ} (es : Fin (j + 1) → Link (Torus L)) : Type :=
  ∀ i : Fin j, {e : Link ℤ // projLink L e = es i.succ}

/-- The links `e'_1, e'_2, …, e'_{j+1}` of `ℤ⁴`: a fixed lift `e'_1` and the lifts `fs`. -/
def FibreLifts.links {L : ℕ+} {j : ℕ} {es : Fin (j + 1) → Link (Torus L)} (e₁ : Link ℤ)
    (fs : FibreLifts es) : Fin (j + 1) → Link ℤ :=
  Fin.cons e₁ fun i => (fs i).1

/-- The right side of Statement 6.3 for a torus field `U`, torus links `e_1, …, e_{j+1}`, a lift `e'_1`
of `e_1` and directions `X_i`: the sum over the lifts of `e_2, …, e_{j+1}` of the derivative of the
formal cover sum at `per U` (a `tsum` of `tsum`s; use with `CoverFibreSummable`). -/
def coverFibreDeriv (a : Finset (Link ℤ) → Field ℤ (SU N) → ℝ) {L : ℕ+} {j : ℕ}
    (U : Field (Torus L) (SU N)) (es : Fin (j + 1) → Link (Torus L)) (e₁ : Link ℤ)
    (Xs : Fin (j + 1) → Lie N) : ℝ :=
  ∑' fs : FibreLifts es,
    coverMixedDeriv a (Nat.le_add_left 1 j) (fun i => atLink (fs.links e₁ i) (Xs i)) (periodic L U)

/-- The summability of Statement 6.3 ("the sums converging absolutely"), with summability on each
fibre: for every choice of lifts the termwise derivatives are absolutely summable over `(x, X)`, and
their sums are absolutely summable over the lifts. -/
def CoverFibreSummable (a : Finset (Link ℤ) → Field ℤ (SU N) → ℝ) {L : ℕ+} {j : ℕ}
    (U : Field (Torus L) (SU N)) (es : Fin (j + 1) → Link (Torus L)) (e₁ : Link ℤ)
    (Xs : Fin (j + 1) → Lie N) : Prop :=
  (∀ fs : FibreLifts es,
    CoverMixedSummable a (fun i => atLink (fs.links e₁ i) (Xs i)) (periodic L U)) ∧
  Summable fun fs : FibreLifts es =>
    |coverMixedDeriv a (Nat.le_add_left 1 j) (fun i => atLink (fs.links e₁ i) (Xs i)) (periodic L U)|

/-- The pulled form `F^σ(e_1..e_l) = (Π_i s_{e_i}) F(σe_1, …, σe_l)`, with the signs of
`Sym.applyLink` (as `Kern.pull`, the pull by the inverse symmetry; the invariance below does not see
the difference, since inversion is a bijection of the point symmetries). -/
def Form.pull (σ : PointSym) {l : ℕ} (F : Form N l) : Form N l := fun es =>
  (∏ i, (σ.toSym : Sym ℤ).linkSign (es i)) • F (fun i => ((σ.toSym : Sym ℤ).applyLink (es i)).1)

/-- A form invariant under the 384 symmetries of `ℤ⁴` which fix the origin (2.16(b), 4.6). -/
def Form.SymInv {l : ℕ} (F : Form N l) : Prop := ∀ σ : PointSym, F.pull σ = F

/-- A form invariant under translations (2.16(b), 4.6). -/
def Form.TransInv {l : ℕ} (F : Form N l) : Prop :=
  ∀ (x : Pt ℤ) (es : Fin l → Link ℤ), F (fun i => ((es i).1 + x, (es i).2)) = F es

/-! ## Kernels: the Maxwell coefficient and the point symmetries -/

/-- `π` is the Maxwell coefficient of the kernel `K` (sections/03-perturbative.tex:14: the unique `π`
with `|K̂(k) - π K̂₀(k)| ≤ C|k|³`): the rows `z ↦ K((0,i),(z,i'))` are absolutely summable, so that the
symbol `K.symbolK` is a convergent series and not a `tsum` default, and
`|K̂(k) - π K̂₀(k)| ≤ C|k|³` for every real `k`, with the Euclidean `|k|` (`kEuc`; note, Definition 4.1,
"Norms") and `|·|` the largest entry (`mnorm`). The number is unique when it exists
(`K̂₀(t e_1)_{22} = |e^{it} - 1|²`). "Maxwell coefficient one" (4.10, 6.1, 7.1) is `K.HasMaxwell 1`. -/
def Kern.HasMaxwell (K : Kern) (π : ℝ) : Prop :=
  (∀ i i' : Dir, Summable fun z : Pt ℤ => |K (0, i) (z, i')|) ∧
  ∃ C : ℝ, ∀ k : Dir → ℝ, mnorm (K.symbolK k - (π : ℂ) • symbolK0 k) ≤ C * kEuc k ^ 3

/-- A kernel invariant under the 384 symmetries of `ℤ⁴` which fix the origin (4.6, 4.10, 6.1, 7.1). -/
def Kern.SymInv (K : Kern) : Prop := ∀ σ : PointSym, Kern.pull σ K = K

/-! ## Transition kernels of the flow -/

namespace Flow

variable {ε : ℝ} {K : Construction N ε} (F : Flow K)

/-- `κ_m(U, ·)`, the law of `U_{m+1}` given `U_m = U` (Statement 2.15(a)): the image of
`noiseField ⊗ omegaLaw` (parameter `β_m`) under `(ζ, ω) ↦ (ζ_e Q_e(U, ω))_e`. -/
def stepKernel (m : ℕ) (hm1 : F.Def (m + 1)) (U : Field (Torus (F.side m)) (SU N)) :
    Measure (Field (Torus (F.side (m + 1))) (SU N)) :=
  ((noiseField N (F.side (m + 1)) (F.βs m)).prod (omegaLaw (F.side (m + 1)))).map
    fun p => fun e => p.1 e * K.Q (F.side_succ hm1) U p.2 e

/-- The law of `U_m` given `U_0 = U`, the field obtained from `U` by `m` block averages with the
parameters `β_0, …, β_{m-1}` (Statements 5.1(ii), 9.1; sections/07-large.tex:47). -/
def kernelFrom0 : (m : ℕ) → F.Def m → Field (Torus (F.side 0)) (SU N) →
    Measure (Field (Torus (F.side m)) (SU N))
  | 0, _, U => Measure.dirac U
  | m + 1, h, U => (kernelFrom0 m h.prev U).bind (F.stepKernel m h)

/-! ## The joint realization of all levels (Statement 2.14) -/

/-- The variables of the first `j` block averages: `U_0`, then `(ζ^{(i)}, ω^{(i)})` for `1 ≤ i ≤ j`
(Statement 2.14). -/
def chainSpace : ℕ → Type
  | 0 => Field (Torus (F.side 0)) (SU N)
  | j + 1 => chainSpace j × (Field (Torus (F.side (j + 1))) (SU N) × Ω (F.side (j + 1)))

/-- The product σ-algebra. -/
instance chainSpace.measurableSpace : (j : ℕ) → MeasurableSpace (F.chainSpace j)
  | 0 => (inferInstance : MeasurableSpace (Field (Torus (F.side 0)) (SU N)))
  | j + 1 => @Prod.instMeasurableSpace _ _ (chainSpace.measurableSpace j) inferInstance

/-- The product law of Statement 2.14 for the levels `0, …, j` of the flow, `U_j` defined (the
argument `F.Def j`; the note's product runs to the last defined level):
Wilson's law with `β_0` for `U_0`, and for each level `i ≤ j` the law `noiseField` with parameter
`β_{i-1}` and the uniform law `omegaLaw`. -/
def chainLaw : (j : ℕ) → F.Def j → Measure (F.chainSpace j)
  | 0, _ => wilsonLaw _ (F.βs 0)
  | j + 1, h => (chainLaw j h.prev).prod
      ((noiseField N (F.side (j + 1)) (F.βs j)).prod (omegaLaw (F.side (j + 1))))

/-- `U_j = (ζ^{(j)}_e Q_e(U_{j-1}, ω^{(j)}))_e` on the product space (Statement 2.14). -/
def chainU : (j : ℕ) → F.Def j → F.chainSpace j → Field (Torus (F.side j)) (SU N)
  | 0, _, x => x
  | j + 1, h, x => fun e => x.2.1 e * K.Q (F.side_succ h) (chainU j h.prev x.1) x.2.2 e

/-- The variables of the first `j` levels among those of the first `j + k`. `U_j` on the space of
`j + k` levels is `chainU j h ∘ chainDrop j k`. -/
def chainDrop (j : ℕ) : (k : ℕ) → F.chainSpace (j + k) → F.chainSpace j
  | 0, x => x
  | k + 1, x => chainDrop j k x.1

end Flow

/-! ## The Gaussian field `Z^Λ` on a torus and the interpolated gradient -/

/-- The covariance matrix `Γ(e,e')δ_{ab}` of the coordinates of a Lie field on the links of a torus. -/
def covMatT {L : ℕ+} (Γ : Link (Torus L) → Link (Torus L) → ℝ) :
    Matrix (Link (Torus L) × LieIdx N) (Link (Torus L) × LieIdx N) ℝ :=
  fun p q => if p.2 = q.2 then Γ p.1 q.1 else 0

/-- The Lie field on the torus with the coordinates `x` in the basis `lieBasis`. -/
def fieldOfCoord {L : ℕ+} (x : EuclideanSpace ℝ (Link (Torus L) × LieIdx N)) :
    Field (Torus L) (Lie N) :=
  fun e => ∑ a, x (e, a) • lieBasis N a

/-- `E[f(Z)]` for the centred Gaussian Lie field `Z` on the links of a torus with covariance
`Γ(e,e')δ_{ab}` (Mathlib's `multivariateGaussian` on the coordinates; the Dirac mass at `0` if the
matrix is not positive semidefinite, which 4.9(vi) excludes for `Γ^Λ`). -/
def gaussExpT {L : ℕ+} (Γ : Link (Torus L) → Link (Torus L) → ℝ)
    (f : Field (Torus L) (Lie N) → ℝ) : ℝ :=
  ∫ x, f (fieldOfCoord x) ∂(multivariateGaussian 0 (covMatT (N := N) Γ))

namespace Flow

variable {ε : ℝ} {K : Construction N ε} (F : Flow K)

/-- `E[f(J^Λ B + Z^Λ, B)]`, the expectation over the Gaussian field `Z^Λ` with covariance `Γ^Λ` of
Definition 6.2, for a given coarse field `B` (Statements 6.11, 6.13, 6.14). `Z^Λ` vanishes on the tree
since `Γ^Λ` does. -/
def ZExp (m : ℕ) (hm1 : F.Def (m + 1))
    (f : Field (Torus (F.side m)) (Lie N) → Field (Torus (F.side (m + 1))) (Lie N) → ℝ)
    (B : Field (Torus (F.side (m + 1))) (Lie N)) : ℝ :=
  gaussExpT (F.GammaL m hm1) fun Z => f (F.JL m hm1 B + Z) B

/-- The interpolated gradient of Statement 6.11:
`f_{[e]}(A,B) = ∫_0^1 E[(∂_e f)(ϑA + (1-ϑ)J^Λ B + (1-ϑ²)^{1/2} Z^Λ, B)] dϑ`, with `∂_e` the Lie
gradient `coordGrad` (Definition 6.2). A Bochner integral in the Lie algebra. -/
def interpGrad (m : ℕ) (hm1 : F.Def (m + 1))
    (f : Field (Torus (F.side m)) (Lie N) → Field (Torus (F.side (m + 1))) (Lie N) → ℝ)
    (e : Link (Torus (F.side m))) (A : Field (Torus (F.side m)) (Lie N))
    (B : Field (Torus (F.side (m + 1))) (Lie N)) : Lie N :=
  ∫ θ in (0 : ℝ)..1, ∫ x, coordGrad (fun A' => f A' B)
      (θ • A + (1 - θ) • F.JL m hm1 B + Real.sqrt (1 - θ ^ 2) • fieldOfCoord x) e
    ∂(multivariateGaussian 0 (covMatT (N := N) (F.GammaL m hm1)))

end Flow

/-! ## Gaussian polynomial expectations with a general covariance (Statement 4.19) -/

/-- The covariance matrix `Γ(e_i,a; e_j,a')` of the coordinates at the links `e_1, …, e_l`. -/
def covMatGen (Γ : Link ℤ × LieIdx N → Link ℤ × LieIdx N → ℝ) {l : ℕ} (es : Fin l → Link ℤ) :
    Matrix (Fin l × LieIdx N) (Fin l × LieIdx N) ℝ :=
  fun p q => Γ (es p.1, p.2) (es q.1, q.2)

/-- The term of `E[P(X)]` at the links `e_1, …, e_l` for the Gaussian field with mean `μ` and the
covariance `Γ(e,a; e',a')` (as `gaussTerm`, with a general covariance). -/
def gaussTermGen (Γ : Link ℤ × LieIdx N → Link ℤ × LieIdx N → ℝ) (μ : Field ℤ (Lie N)) {l : ℕ}
    (es : Fin l → Link ℤ) (F : ContinuousMultilinearMap ℝ (fun _ : Fin l => Lie N) ℝ) : ℝ :=
  ∫ x, F (fun i => μ (es i) + ∑ a, x (i, a) • lieBasis N a) ∂(multivariateGaussian 0 (covMatGen Γ es))

/-- `E[P(X)]` for the Gaussian field `X` with mean `μ` and covariance `Γ(e,a; e',a')` (Statement 4.19;
Definition 4.1(c)). -/
def gaussPolyExpGen {d : ℕ} (P : Poly N d) (μ : Field ℤ (Lie N))
    (Γ : Link ℤ × LieIdx N → Link ℤ × LieIdx N → ℝ) : ℝ :=
  ∑ l ∈ Finset.range (d + 1), ∑' es : Fin l → Link ℤ, gaussTermGen Γ μ es (P.coef l es)

/-- The scalar covariance `Γ(e,e')δ_{ab}` is the special case. -/
theorem gaussPolyExp_eq_gen {d : ℕ} (P : Poly N d) (μ : Field ℤ (Lie N)) (Γ : Kern) :
    gaussPolyExp P μ Γ = gaussPolyExpGen P μ (fun p q => if p.2 = q.2 then Γ p.1 q.1 else 0) :=
  rfl

/-- The guard of `gaussPolyExpGen` (Statement 4.19, note:1046: "the sums of the coefficients of `P`
times the absolute moments of the named values converge"): for every
order `l ≤ d` and links `e_1, …, e_l` the covariance matrix is positive semidefinite (so Mathlib's law
is not the Dirac fallback) and the term is integrable, and the integrals of the absolute values of the
terms are summable over the links. Then `gaussPolyExpGen P μ Γ` is the expectation of the absolutely
convergent series `P(X)` (expected; without the guard the `tsum` may be the default `0`). -/
def GaussPolyAbsConv {d : ℕ} (P : Poly N d) (μ : Field ℤ (Lie N))
    (Γ : Link ℤ × LieIdx N → Link ℤ × LieIdx N → ℝ) : Prop :=
  ∀ l ∈ Finset.range (d + 1),
    (∀ es : Fin l → Link ℤ, (covMatGen Γ es).PosSemidef ∧
      Integrable (fun x => P.coef l es (fun i => μ (es i) + ∑ a, x (i, a) • lieBasis N a))
        (multivariateGaussian 0 (covMatGen Γ es))) ∧
    Summable fun es : Fin l → Link ℤ =>
      ∫ x, |P.coef l es (fun i => μ (es i) + ∑ a, x (i, a) • lieBasis N a)|
        ∂(multivariateGaussian 0 (covMatGen Γ es))

/-! ## Gaussian fields on one probability space (Definition 4.1, Realization; Statement 4.15) -/

/-- The covariance `Γ(e,e')δ_{ab}` of a field which acts in the same way on each component, as a
covariance of the coordinates `(e, a)` (`gaussPolyExp_eq_gen`). -/
def scalarCov (Γ : Kern) : Link ℤ × LieIdx N → Link ℤ × LieIdx N → ℝ :=
  fun p q => if p.2 = q.2 then Γ p.1 q.1 else 0

/-- The coordinates `(⟨t_a, X(e_i)⟩)_{(i,a)}` of the values of a Lie field `X` at the links
`e_1, …, e_l`, in the basis `lieBasis` (`t_a`). -/
def coordVec (X : Field ℤ (Lie N)) {l : ℕ} (es : Fin l → Link ℤ) :
    EuclideanSpace ℝ (Fin l × LieIdx N) :=
  WithLp.toLp 2 fun p => inner ℝ (lieBasis N p.2) (X (es p.1))

/-- `X` is a centred Gaussian field with covariance `Γ(e,a; e',a')` on the probability space `(Ω₀, P)`
(note, Definition 4.1, Realization (a), (b): "every finite family of the `X_i` is centred jointly
Gaussian with this covariance": the field is a random variable on a given space, so that
several fields can be compared there): `X` is measurable, and for all links `e_1, …, e_l` the
covariance matrix is positive semidefinite (so Mathlib's law is not the Dirac fallback) and the
coordinate vector has the law `N(0, (Γ(e_i,a; e_j,b)))`. -/
def IsCentredGaussianField {Ω₀ : Type} [MeasurableSpace Ω₀] (P : Measure Ω₀)
    (X : Ω₀ → Field ℤ (Lie N)) (Γ : Link ℤ × LieIdx N → Link ℤ × LieIdx N → ℝ) : Prop :=
  Measurable X ∧ ∀ (l : ℕ) (es : Fin l → Link ℤ),
    (covMatGen Γ es).PosSemidef ∧
      P.map (fun ω => coordVec (X ω) es) = multivariateGaussian 0 (covMatGen Γ es)

/-- The joint Gaussian carrier of Statement 4.15: the fields `Z_i` (`Z_m, …, Z_{m+j-1}`) on one
probability space are independent and each is a centred Gaussian field with the covariance
`Γ_i(e,e')δ_{ab}` (note, Definition 4.1, Realization (a): "realized … with independent families `g`"). -/
def IsIndepGaussianFamily {Ω₀ : Type} [MeasurableSpace Ω₀] (P : Measure Ω₀) {ι : Type}
    (Z : ι → Ω₀ → Field ℤ (Lie N)) (Γ : ι → Kern) : Prop :=
  iIndepFun Z P ∧ ∀ i, IsCentredGaussianField P (Z i) (scalarCov (Γ i))

/-- The `L²` coupling of Statement 4.15 ("whose values are limits in mean square of finite linear
combinations of the values of `Z_m, …, Z_{m+j-1}`": covariance identities alone cannot
say this): every coordinate `⟨t_a, X(e)⟩` is the limit in `L²(P)` of finite linear combinations of the
coordinates `⟨t_{a'}, Z_i(e')⟩` of the given fields, on the same probability space. -/
def IsMeanSquareSpan {Ω₀ : Type} [MeasurableSpace Ω₀] (P : Measure Ω₀) {ι : Type}
    (Z : ι → Ω₀ → Field ℤ (Lie N)) (X : Ω₀ → Field ℤ (Lie N)) : Prop :=
  ∀ (e : Link ℤ) (a : LieIdx N), ∃ c : ℕ → (ι × (Link ℤ × LieIdx N)) →₀ ℝ,
    Filter.Tendsto (fun n => eLpNorm (fun ω =>
      (c n).sum (fun q r => r * inner ℝ (lieBasis N q.2.2) (Z q.1 ω q.2.1)) -
        inner ℝ (lieBasis N a) (X ω e)) 2 P) Filter.atTop (nhds 0)

/-! ## Plaquette counts and `Υ` (Statements 5.7, 5.9) -/

/-- `𝒩_t(U)`, the number of plaquettes `p` of the torus with `|U(p)| > t` (Statement 5.7). -/
def plaqCount {L : ℕ+} (t : ℝ) (U : Field (Torus L) (SU N)) : ℕ := by
  classical
  exact (Finset.univ.filter fun p : Plaq (Torus L) => t < absSU (hol U p)).card

namespace Flow

variable {ε : ℝ} {K : Construction N ε} (F : Flow K)

/-- `Υ(U) = S(U) - S(1) - H(U) + H(1)` at the level `m` (Statement 5.7). -/
def Upsilon (m : ℕ) (hm : F.Def m) (U : Field (Torus (F.side m)) (SU N)) : ℝ :=
  F.S m hm U - F.S m hm 1 - F.energyAt m hm U + F.energyAt m hm 1

end Flow

/-! ## Kernels which vanish on gradients (Statements 4.4, 4.6) -/

/-- The form of `K` vanishes on gradients: `K ∇φ = 0` for every finitely supported real function `φ`
of the points (Statements 4.4, 4.6). -/
def Kern.VanishesOnGrad (K : Kern) : Prop :=
  ∀ (φ : Pt ℤ →₀ ℝ) (e : Link ℤ), ∑' e', K e e' * gradFin φ e' = 0

/-- `E[F(X, …, X)]` for a form `F` of degree `l` and the Gaussian field with mean `μ` and covariance
`Γ(e,e')δ_{ab}`: the sum over the links of the moments (Statement 8.8: `E[P_k(A_M)]` with
`P_k = D^kF(1)/k!` is `formGaussExp (derivForm F X k) 0 (covKernel (Kseq p M).transInv) / k!`). -/
def formGaussExp {l : ℕ} (F : Form N l) (μ : Field ℤ (Lie N)) (Γ : Kern) : ℝ :=
  ∑' es : Fin l → Link ℤ, gaussTerm Γ μ es (F es)

/-! ## Polynomials on `ℤ⁴` read on the fine torus (Statement 8.2) -/

/-- The coordinate `a` of the fine field at the reduction of the link `e` of `ℤ⁴` modulo `Lf`, or `0`
if the reduction lies on the tree (where the fine fields of Definition 6.6 vanish). -/
def fineVar (b : ℕ) (Lc Lf : ℕ+) (e : Link ℤ) (a : LieIdx N) :
    MvPolynomial (LocalVar b Lc Lf N) ℝ :=
  if h : inTreeT b (projLink Lf e) then 0 else MvPolynomial.X (Sum.inl (⟨projLink Lf e, h⟩, a))

/-- A polynomial `P` whose forms vanish when one of their links is not in the finite set `S`, read as
a polynomial in the basis coordinates of the fine field of the torus of side `Lf` (Statement 8.2):
`Σ_l Σ_{e_i ∈ S} Σ_{a_i} P^{(l)}(e_1, …, e_l)[t_{a_1}, …, t_{a_l}] Π_i x_{(e_i mod Lf, a_i)}`. -/
def Poly.toLocal (b : ℕ) (Lc Lf : ℕ+) {d : ℕ} (P : Poly N d) (S : Finset (Link ℤ)) :
    MvPolynomial (LocalVar b Lc Lf N) ℝ :=
  ∑ l ∈ Finset.range (d + 1), ∑ es : Fin l → S, ∑ as : Fin l → LieIdx N,
    MvPolynomial.C (P.coef l (fun i => (es i).1) (fun i => lieBasis N (as i))) *
      ∏ i, fineVar b Lc Lf (es i).1 (as i)

/-! ## The variables attached to points (Statement 5.1(i)) and the cubes of Statement 5.8 -/

namespace Flow

variable {ε : ℝ} {K : Construction N ε} (F : Flow K)

/-- The point `ℓ_j y` of `Λ_0` of a point `y` of `Λ_j` (`ℓ_j = b^j`). -/
def attachPt (j : ℕ) (y : Pt (Torus (F.side j))) : Pt (Torus (F.side 0)) :=
  fun α => ((K.b ^ j * (y α).val : ℕ) : Torus (F.side 0))

/-- Two points of the space of Statement 2.14 agree on the variables attached to the points of `S`
(Statement 5.1(i), sections/07-large.tex:41): the links of `U_0` with initial point in `S`, and for each
level `i ≤ j` the noise links `ζ^{(i)}_e` and the choices `ω^{(i)}_z` whose point `ℓ_i y` (`y` the initial
point of `e`, the point `z`, or the initial point of the link `z`) lies in `S`. "`(U_j)_e` is a function
of the variables attached to `S`" is `∀ x x', chainAgree S j x x' → chainU j h x e = chainU j h x' e`. -/
def chainAgree (S : Set (Pt (Torus (F.side 0)))) :
    (j : ℕ) → F.chainSpace j → F.chainSpace j → Prop
  | 0, x, x' => ∀ e : Link (Torus (F.side 0)), e.1 ∈ S → x e = x' e
  | j + 1, x, x' => chainAgree S j x.1 x'.1 ∧
      (∀ e : Link (Torus (F.side (j + 1))), F.attachPt (j + 1) e.1 ∈ S → x.2.1 e = x'.2.1 e) ∧
      ∀ z : Site (F.side (j + 1)), F.attachPt (j + 1) z.base ∈ S → x.2.2 z = x'.2.2 z

end Flow

/-- The number `2⌊L/(2R)⌋` of the intervals of `R` points on an axis (Statement 5.8). -/
def cubeCount (L R : ℕ) : ℕ := 2 * (L / (2 * R))

/-- The cubes of Statement 5.8, indexed by their interval on each axis. -/
abbrev CubeIdx (L R : ℕ) : Type := Dir → Fin (cubeCount L R)

/-- The point `x` lies in the cube `Π_α {k_α R, …, k_α R + R - 1}`. -/
def InCubeK {L : ℕ+} (R : ℕ) (k : CubeIdx L R) (x : Pt (Torus L)) : Prop :=
  ∀ α, (k α : ℕ) * R ≤ (x α).val ∧ (x α).val < (k α : ℕ) * R + R

/-- The point `x` lies in `Y_0 = {0, …, R-1}⁴`. -/
def InY0 {L : ℕ+} (R : ℕ) (x : Pt (Torus L)) : Prop := ∀ α, (x α).val < R

/-- A link internal to `Y_0`: both endpoints in `Y_0`. -/
def InternalY0 {L : ℕ+} (R : ℕ) (e : Link (Torus L)) : Prop := InY0 R e.1 ∧ InY0 R e.tgt

/-- A link internal to the cube `k`; a link is external if it is internal to no cube. -/
def InternalK {L : ℕ+} (R : ℕ) (k : CubeIdx L R) (e : Link (Torus L)) : Prop :=
  InCubeK R k e.1 ∧ InCubeK R k e.tgt

/-- `Θ_Y` for the cube `k`: on the axis `α` the translation `z ↦ z + k_α R` (a multiple of `2R`) if
`k_α` is even, the reflection `z ↦ (k_α + 1)R - 1 - z` if `k_α` is odd; it maps `Y_0` onto the cube
(Statement 5.8). -/
def cubeSym {L : ℕ+} (R : ℕ) (k : CubeIdx L R) : Sym (Torus L) :=
  ⟨1, fun α => decide ((k α : ℕ) % 2 = 1), fun α =>
    if (k α : ℕ) % 2 = 1 then (((k α : ℕ) + 1) * R - 1 : ℕ) else ((k α : ℕ) * R : ℕ)⟩

/-- `V̄`: equal to `V` on the links internal to `Y_0` and to `1` on the other links. -/
def restrictY0 {L : ℕ+} (R : ℕ) (V : Field (Torus L) (SU N)) : Field (Torus L) (SU N) := by
  classical
  exact fun e => if InternalY0 R e then V e else 1

namespace Flow

variable {ε : ℝ} {K : Construction N ε} (F : Flow K)

/-- `S_{Y_0}(V) = S(V̄) - S(1)` at the level `m` (Statement 5.8). -/
def SY0 (m : ℕ) (hm : F.Def m) (R : ℕ) (V : Field (Torus (F.side m)) (SU N)) : ℝ :=
  F.S m hm (restrictY0 R V) - F.S m hm 1

/-- `𝒢_0`: the fields with `|V(p)| ≤ τ/8` for every plaquette with its vertices in `Y_0` (a condition on
the links internal to `Y_0`) (Statement 5.8). -/
def G0 (m : ℕ) (hm : F.Def m) (R : ℕ) : Set (Field (Torus (F.side m)) (SU N)) :=
  {V | ∀ p : Plaq (Torus (F.side m)), (∀ k, InternalY0 R (p.links k)) →
    absSU (hol V p) ≤ F.tau m hm / 8}

/-- `𝒵_0 = ∫_{𝒢_0} e^{-S_{Y_0}(V)} dV`. The set and the integrand depend only on the links internal to
`Y_0`, so the integral against the product Haar probability of all links is the integral over these
links (expected). -/
def Z0 (m : ℕ) (hm : F.Def m) (R : ℕ) : ℝ :=
  ∫ V in F.G0 m hm R, Real.exp (-F.SY0 m hm R V) ∂haarField (F.side m)

/-- `𝒵 = ∫ e^{-H(U) + H(1)} dU` (Statement 5.8). -/
def Zfull (m : ℕ) (hm : F.Def m) : ℝ :=
  ∫ U, Real.exp (-F.energyAt m hm U + F.energyAt m hm 1) ∂haarField (F.side m)

end Flow

/-! ## The coarse field `V(B')` of Statement 6.15 -/

namespace EventSetting

variable {ε : ℝ} {K : Construction N ε} {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)} {c₁ : ℝ}
  {χ₀ : ℝ → ℝ} {D : ℝ} (S : EventSetting F m hm1 c₁ χ₀ D)

open Classical in
/-- `V(B')`: `exp(sB'_e)` on the links of the cube `Y`, and `(g(V)V)_e` on the other links, for the
coarse field `V = U_{m+1}` (Statement 6.15). -/
def Vof (B' : Field (Torus (F.side (m + 1))) (Lie N)) (V : Field (Torus (F.side (m + 1))) (SU N)) :
    Field (Torus (F.side (m + 1))) (SU N) :=
  fun e => if LinkOfCubeT S.o S.RY e then expSU (S.s • B' e) else gaugeAct (S.g V) V e

/-- `h(B') = H_{m+1}(V(B'))` (Statement 6.15). -/
def hOf (B' : Field (Torus (F.side (m + 1))) (Lie N)) (V : Field (Torus (F.side (m + 1))) (SU N)) :
    ℝ :=
  F.energyAt (m + 1) hm1 (S.Vof B' V)

end EventSetting

end YMFlow
