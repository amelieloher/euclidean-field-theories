module

public import YMFlow.M1.Statements.Gauss
public import YMFlow.M1.Defs.Nodes
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.LinearAlgebra.Matrix.IsDiag

/-!
# Statements 4.3-4.8, 4.10, 4.12-4.14 of the working note for M1

The deterministic kernel statements of Section 4 of the note. One namespace per statement, each with a
`def Stmt : Prop`; the proofs are elsewhere. Constants in the order: `N`, `ε`, the
construction `K`, the parameters of the statement, the existential constants, then the objects.
Statements which do not involve the construction or the Lie algebra (4.4, 4.6, 4.7) are plain `Prop`s.
`Cycles.Stmt` (4.8) and `Km.Stmt` (4.10) were first written as samples, in
tests/SixStatements.lean without change.

All kernels are real kernels `Kern` acting in the same way on each component (note, Definition 4.1,
quoting sections/06-linear.tex:10). `|e - e'|` is `ldist e e'` (maximum norm of the base points),
`|e - b f|` is `pdist e.1 (coarseZ b f.1)`, `|k|` is `kEuc k`, `|Ŷ(k)|` is `mnorm`.

The lists "Uses" in the doc strings are the hypotheses the proof may take: items of the note (by their
Lean names), facts of Statements/Facts.lean, and Mathlib.
-/

@[expose] public section

noncomputable section

open MeasureTheory Matrix
open scoped ENNReal NNReal ComplexOrder MatrixOrder ComplexConjugate

namespace YMFlow

/-! ## Statement 4.3 (s:gradinv, note:669-681) -/

namespace GradInv

/-- **Statement 4.3** (s:gradinv, (e.gradinv), note:669-681). Let `ν > 0` and `‖P‖°_ν < ∞` for a
polynomial `P` of degree at most `d`. If the field `A` grows at most polynomially, the series `P(A)`
converges absolutely (`Poly.AbsConv`). If moreover `P` vanishes on gradients and the function `ψ` of
the points grows at most polynomially, then `P(A + ∇ψ)` converges absolutely and `P(A + ∇ψ) = P(A)`.

Differences from the note: none. The note's "precisely" sentence (note:678) is the statement; both
absolute convergences are stated, so that `Poly.eval` is not a `tsum` default. "Vanishes on gradients"
is `Poly.VanishesOnGrad` (every form vanishes when one argument is the gradient of a finitely
supported function); the statement extends it to `ψ` of polynomial growth.

Uses: Definition 4.2 only; `Poly.absConv_of_bounded` (Defs/Forms) may help. Consumers: 8.3 (with `ψ`
bounded and `A` finitely supported), 8.5 (with `ψ` of polynomial growth almost surely). -/
def Stmt (N : ℕ) : Prop :=
  ∀ (d : ℕ) (ν : ℝ), 0 < ν → ∀ P : Poly N d, P.wnorm ν ≠ ⊤ →
    ∀ A : Field ℤ (Lie N), GrowsPoly A →
      P.AbsConv A ∧
        (P.VanishesOnGrad → ∀ ψ : Pt ℤ → Lie N, GrowsPolyPt ψ →
          P.AbsConv (A + grad ψ) ∧ P.eval (A + grad ψ) = P.eval A)

end GradInv

/-! ## Statement 4.4 (s:legendre, note:683-692) -/

namespace Legendre

/-- The hypotheses of Statement 4.4 on the form `K`: symmetric, translation invariant, absolutely
summable rows and columns (`‖K‖_0 < ∞`, which makes `K` bounded on `ℓ²` and its symbol a continuous
absolutely convergent Fourier series), vanishing on gradients, and `⟨A,KA⟩ ≥ η‖curl A‖²` for the
finitely supported fields `A`. -/
def Hyp (η : ℝ) (K : Kern) : Prop :=
  K.IsSymm ∧ K.TransInv ∧ K.wnorm 0 ≠ ⊤ ∧ K.VanishesOnGrad ∧
    ∀ A : Link ℤ →₀ ℝ, η * curlSq A ≤ K.quad A

/-- The conclusions of Statement 4.4 for `K` and `η`. -/
def Concl (η : ℝ) (K : Kern) : Prop :=
  (∀ k ∈ kbox, k ≠ 0 →
    K.symbolK k *ᵥ hvec k = 0 ∧ K.transInv k *ᵥ hvec k = 0 ∧
      K.transInv k * K.symbolK k = piK k ∧ K.symbolK k * K.transInv k = piK k ∧
      0 ≤ K.transInv k ∧ K.transInv k ≤ ((η⁻¹ * (hsq k)⁻¹ : ℝ) : ℂ) • piK k) ∧
  (∀ k : Dir → ℝ, K.transInv (-k) = (K.transInv k).map (starRingEnd ℂ)) ∧
  (∀ i i' : Dir, IntegrableOn (fun k => K.transInv k i i') kbox) ∧
  ∀ f : Field ℤ ℝ, IsTestField f →
    IntegrableOn (fun k => star (fourierField f k) ⬝ᵥ (K.transInv k *ᵥ fourierField f k)) kbox ∧
    IsLUB (Set.range fun A : {A : Field ℤ ℝ // Memℓ2 A} => 2 * l2inner f A.1 - K.pair A.1 A.1)
      (fourierPair K.transInv f f)

/-- **Statement 4.4** (s:legendre, (e.legendre), note:683-692). Let `K` be a symmetric translation
invariant form with summable kernel which vanishes on gradients and satisfies `⟨A,KA⟩ ≥ η‖curl A‖²`,
`η > 0`. Then at every real `k ≠ 0` of `[-π,π]⁴` the transverse inverse `C_K(k)` vanishes on `h(k)`,
is the inverse of `K̂(k)` on the complement (`C_K K̂ = K̂ C_K = Π`), and `0 ≤ C_K ≤ η⁻¹|h|⁻²Π`;
`C_K(-k) = \overline{C_K(k)}`; the entries of `C_K` are integrable on `[-π,π]⁴`; and for every test
field `f` the integrand `f̂* C_K f̂` is integrable and the supremum of `2⟨f,A⟩ - ⟨A,KA⟩` over the
square summable `A` is attained as a least upper bound and equals `⟨f, C_K f⟩ = (2π)⁻⁴ ∫ f̂* C_K f̂`.

Differences from the note, with reasons:
* Hypothesis "bounded with continuous symbol" is replaced by `‖K‖_0 < ∞` (summable rows and columns),
  which implies both and gives an absolutely convergent symbol (`Kern.symbolK` is a `tsum`). Every
  consumer applies 4.4 to a form of the class (e.class) with `ν > 0` (4.9, 4.10, 4.15, 8.8, 8.9:
  `K_m`, `K`, `K'`), where `‖K‖_0 ≤ ‖K‖_ν ≤ η⁻¹`. "Quadratic form" is read as symmetric kernel.
* Added conclusions, all used by consumers and all stated in the note outside the statement:
  `K̂h = 0`, `C_K h = 0` and `C_K K̂ = Π` (proof of 4.4, note:691; 4.16 uses `C_m K̂_m = Π`, note:942);
  `0 ≤ C_K`, `C_K(-k) = \overline{C_K(k)}` and integrability (Definition 4.1(b), note:650:
  "under the hypotheses of Statement 4.4, `Y = C_K` is an example"); integrability of `f̂*C_Kf̂`, so
  that `fourierPair` is not the default `0` of a non-integrable Bochner integral (pitfall 1).
* The supremum is stated with `IsLUB`, since `⨆` in `ℝ` of a set not bounded above is `0`.

Uses: Definition 4.1; `Facts.Fourier.Stmt`, `Facts.Fourier.L1Stmt`, `Facts.LaplacianStmt`
(integrability of `|h|⁻²`); Mathlib: monotone convergence; Defs/Fourier: `transInvMat_mul`,
`transInvMat_unique`, `fourierPair_eq_sum`. -/
def Stmt : Prop :=
  ∀ η : ℝ, 0 < η → ∀ K : Kern, Hyp η K → Concl η K

end Legendre

/-! ## Statement 4.5 (s:symbols, note:694-717) -/

namespace Symbols

/-- (e.tj): `T^j` maps the plane wave `e^{ik·x} v` to `e^{iℓ_j k·y} T̂_j(k) v`, for every real `k`
(the series over the fine links is finite; stated as a `HasSum`). -/
def PlaneWave (b r j : ℕ) : Prop :=
  ∀ (k : Dir → ℝ) (v : Dir → ℂ) (f : Link ℤ),
    HasSum (fun e : Link ℤ => (Tpow b r j f e : ℂ) * (ewave k e.1 * v e.2))
      (ewave (((b : ℝ) ^ j) • k) f.1 * (That b r j (realK k) *ᵥ v) f.2)

/-- (e.alias), for real `k ∈ [-π,π]⁴`: the bound on `T̂_j(k_z)` for the `z` with `k_z ∈ [-π,π]⁴`, the
lower bound `|k_z| ≥ π|z|/ℓ_j` for all `z ∈ ℤ⁴` (`|z|` Euclidean), and the lower bound on the
diagonal of `T̂_j(k_0)`. -/
def Alias (b r j : ℕ) : Prop :=
  ∀ k ∈ kbox,
    (∀ z : Pt ℤ, fineMom b j k z ∈ kbox →
      mnorm (That b r j (realK (fineMom b j k z))) ≤
        2 ^ (4 * r) * (b : ℝ) ^ j * ∏ α, ((1 + |((z α : ℤ) : ℝ)|)⁻¹) ^ r) ∧
    (∀ z : Pt ℤ, Real.pi * Real.sqrt (Analytic.zsq z) / (b : ℝ) ^ j ≤ kEuc (fineMom b j k z)) ∧
    ∀ i : Dir, (2 / Real.pi) ^ (4 * r + 1) * (b : ℝ) ^ j ≤ ‖That b r j (realK (fineMom b j k 0)) i i‖

/-- (e.conj) as an identity of kernels and of pairings, for every symbol `Y` with integrable entries,
and the bound `|(e.conj)| ≤ C ℓ_j⁻² sup|Ŷ|` for every symbol bounded on `[-π,π]⁴`. -/
def Conj (b r j : ℕ) (C : ℝ) : Prop :=
  (∀ Y : (Dir → ℝ) → Matrix Dir Dir ℂ, (∀ i i', IntegrableOn (fun k => Y k i i') kbox) →
    (∀ i i', IntegrableOn (fun k => conjSymbol b r j Y k i i') kbox) ∧
    ((Tpow b r j).comp (covKernel Y)).comp (Tpow b r j).transpose = covKernel (conjSymbol b r j Y) ∧
    ∀ g : Field ℤ ℝ, Summable (fun e => |g e|) →
      fourierPair Y ((Tpow b r j).transpose.act g) ((Tpow b r j).transpose.act g) =
        fourierPair (conjSymbol b r j Y) g g) ∧
  ∀ (Y : (Dir → ℝ) → Matrix Dir Dir ℂ) (M : ℝ), (∀ k ∈ kbox, mnorm (Y k) ≤ M) →
    ∀ k ∈ kbox, mnorm (conjSymbol b r j Y k) ≤ C * (((b : ℝ) ^ j)⁻¹) ^ 2 * M

/-- `Π(ℓ_j k) T̂_j(k) Π(k) = Π(ℓ_j k) T̂_j(k)` for every real `k`. -/
def Proj (b r j : ℕ) : Prop :=
  ∀ k : Dir → ℝ, piK (((b : ℝ) ^ j) • k) * That b r j (realK k) * piK k =
    piK (((b : ℝ) ^ j) • k) * That b r j (realK k)

/-- The symbol of `T^j G_0 (T^*)^j` (the sum (e.conj) for `Y = |h|⁻² 1`) is diagonal, lies between
`c|h|⁻²` and `C|h|⁻²`, and differs from `|h|⁻²` by at most `C`, at every real `k` with `|h(k)|² ≠ 0`. -/
def Green (b r j : ℕ) (c C : ℝ) : Prop :=
  ∀ k : Dir → ℝ, hsq k ≠ 0 →
    let S : Matrix Dir Dir ℂ := conjSymbol b r j (fun u => ((hsq u : ℂ)⁻¹) • (1 : Matrix Dir Dir ℂ)) k
    let D : Matrix Dir Dir ℂ := ((hsq k : ℂ)⁻¹) • (1 : Matrix Dir Dir ℂ)
    Matrix.IsDiag S ∧ (c : ℂ) • D ≤ S ∧ S ≤ (C : ℂ) • D ∧ mnorm (S - D) ≤ C

/-- **Statement 4.5** (s:symbols, l.symbols, note:694-717). There are `c > 0` and `C` (depending only
on `b`, `r`) such that for every `j ≥ 0`: (e.tj) for every real `k` (`PlaneWave`); (e.alias)
(`Alias`); (e.conj): `T^j Y (T^*)^j` is the kernel of the symbol `ℓ_j⁻⁴ Σ_z T̂_j(k_z) Ŷ(k_z) T̂_j(k_z)*`,
also as a pairing on the absolutely summable coarse fields, and this symbol is at most
`C ℓ_j⁻² sup|Ŷ|` (`Conj`); `Π(ℓ_jk)T̂_j(k)Π(k) = Π(ℓ_jk)T̂_j(k)` (`Proj`); the statement on
`T^jG_0(T^*)^j` (`Green`).

Differences from the note, with reasons:
* (e.alias) is stated for real `k ∈ [-π,π]⁴` and the `z` with `k_z` in the closed cube `[-π,π]⁴`
  (the note: `(-π,π]⁴`, note:714), so that it covers every centred alias at every `k` of the closed
  cube, which is the sum in `conjSymbol`; the proof is the same (`|sin(x/2)| ≥ |x|/π` for `|x| ≤ π`).
  The lower bound on `|k_z|` holds for every `z ∈ ℤ⁴` and is stated so.
* (e.conj): the hypothesis of the note (symbol continuous for `k ≠ 0` and at most `C|k|⁻²`) is replaced
  by the weaker integrability of the entries, which is all the alias change of variables uses; the
  operator `T^jY(T^*)^j` is the composed kernel (the rows of `T^j` are finite), and "has the symbol" is
  the identity of kernels with `covKernel` and, as in note:714, of the pairings. The pairing is stated
  for every coarse `g` with `Σ|g| < ∞` (finitely supported fields and test fields are such). The bound
  is stated for a bound `M` of `Ŷ` on `[-π,π]⁴` (the note's `sup|Ŷ|`).
* `Green` is stated at every real `k` with `|h(k)|² ≠ 0` (the guard of 4.10, `Km.Stmt`), not only
  on `[-π,π]⁴`; the sum (e.conj) is `2π`-periodic in `k` for a periodic `Y`.

Uses: Definition 4.1; `Facts.Fourier.Stmt`, `Facts.Fourier.L1Stmt`, `Facts.LaplacianStmt`; Mathlib:
change of variables for affine maps, Fubini for finite sums. Axiom a.average(iv) is
not needed in Lean: `Proj` follows from `T̂_j(k)h(k) = ŵ_j(k)h(ℓ_jk)`, a computation with (e.tj).
Consumers: 4.9 (e.covstep with `Y = C_K`), 4.10 and 4.11 (`Y = 1`, `Y = |h|⁻²`, `Green`), 4.13 (the
bound), 4.16 (`Proj`, `Alias`). -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ j : ℕ,
    PlaneWave K.b K.r j ∧ Alias K.b K.r j ∧ Conj K.b K.r j C ∧ Proj K.b K.r j ∧ Green K.b K.r j c C

end Symbols

/-! ## Statement 4.6 (s:quadratic, note:719-734) -/

namespace Quadratic

/-- **Statement 4.6** (s:quadratic, l.quadratic, note:719-734). There is `C` such that every symmetric
translation invariant kernel `F`, invariant under the symmetries of `ℤ⁴` and vanishing on gradients,
with `‖F‖_(4) < ∞`, has a Maxwell coefficient, and every Maxwell coefficient `π` of `F` satisfies
`|π| ≤ C‖F‖_(4)` and `|F̂(k) - πK̂_0(k)| ≤ C‖F‖_(4)|k|⁴` for every real `k`. Moreover for every `ν > 0`
there is `C(ν)` with `‖F‖_(4) ≤ C(ν)‖F‖_ν` for every kernel `F`.

Differences from the note, with reasons:
* The form is a scalar kernel `F : Kern` (acting in the same way on each component); the note's
  "invariant under conjugation by constants" serves only to make each coefficient a real multiple of
  the inner product of the Lie algebra (Statement 2.10, the commutant), which a `Kern` is by
  definition. All consumers apply 4.6 to scalar kernels (`Flow.Kt`, `Kern.prime`, `Kseq`: 4.13, 6.1,
  6.16, 7.1). The reduction from a conjugation invariant form to its scalar kernel belongs to 6.1.
* "Its Maxwell coefficient `π(F)`" is stated as existence (`∃ π, F.HasMaxwell π`) and the bounds for
  every `π` with `F.HasMaxwell π`; `Kern.HasMaxwell` asks for summable rows, so `F̂` is not a `tsum`
  default. The Maxwell coefficient is unique (doc of `Kern.HasMaxwell`), so this is the note's claim.
* The bound on `F̂` is stated for every real `k` (the symbols are `2π`-periodic).
* `‖·‖_(4)` is `Kern.norm4 ≠ ⊤`, `‖·‖_ν` is `Kern.wnorm ν`, both in `[0,∞]`.

Uses: Definition 4.1; `Facts.Fourier.Stmt` (absolutely convergent Fourier series); Fact 2.6(f)
(Mathlib `taylor_mean_remainder_bound`). Statement 2.10 is not needed for a scalar kernel.
Consumers: 4.13 (`ε_i ≤ C‖K̃_{i+1} - (K̃_i)'‖_(4)` with `π = 0`), 6.1, 6.16, 7.1. -/
def Stmt : Prop :=
  (∃ C : ℝ, 0 < C ∧ ∀ F : Kern, F.IsSymm → F.TransInv → F.SymInv → F.VanishesOnGrad →
    F.norm4 ≠ ⊤ →
      (∃ π : ℝ, F.HasMaxwell π) ∧
      ∀ π : ℝ, F.HasMaxwell π → |π| ≤ C * F.norm4.toReal ∧
        ∀ k : Dir → ℝ, mnorm (F.symbolK k - (π : ℂ) • symbolK0 k) ≤ C * F.norm4.toReal * kEuc k ^ 4) ∧
  ∀ ν : ℝ, 0 < ν → ∃ Cν : ℝ, 0 < Cν ∧ ∀ F : Kern, F.norm4 ≤ ENNReal.ofReal Cν * F.wnorm ν

end Quadratic

/-! ## Statement 4.7 (s:ct, note:736-749) -/

namespace CombesThomas

/-- The real Hilbert space `ℓ²(I)` of the square summable real functions on a set `I` of links. -/
abbrev L2On (I : Set (Link ℤ)) : Type := lp (fun _ : I => ℝ) 2

/-- The matrix entry `Y(e,e') = ⟨1_e, Y 1_{e'}⟩` of an operator on `ℓ²(I)`. -/
def entry {I : Set (Link ℤ)} (Y : L2On I →L[ℝ] L2On I) (e e' : I) : ℝ :=
  inner ℝ (lp.single 2 e (1 : ℝ)) (Y (lp.single 2 e' (1 : ℝ)))

/-- **Statement 4.7** (s:ct, Combes-Thomas bound, note:736-749). Let `I` be a set of links (countable,
as every set of links), `Y` a bounded symmetric operator on `ℓ²(I)` with `Y ≥ 1`, and `ν' > 0` with
`Σ_{e'∈I} |Y(e,e')|(e^{ν'|e-e'|} - 1) ≤ 1/2` for every `e ∈ I`. Then `Y` has a bounded two-sided
inverse `Y⁻¹`, and `|Y⁻¹(e,e')| ≤ 2 e^{-ν'|e-e'|}` for all `e, e' ∈ I`.

Differences from the note: the invertibility of `Y`, proved in the note's proof (note:746), is stated,
since `Y⁻¹` must exist for the claim to have a meaning. The sum in the hypothesis is in `[0,∞]`, so
that a divergent sum is not the default `0` (pitfall 1). `|e - e'|` is the distance of the base points
(`ldist`), as everywhere in Section 4.

Uses: Fact 2.6(b) (Neumann series; Mathlib `hasSum_geometric_of_norm_lt_one`, or the units of a
Banach algebra). Consumer: 4.9 (with `I` the free links and `Y = c⁻¹M`). -/
def Stmt : Prop :=
  ∀ (I : Set (Link ℤ)) (Y : L2On I →L[ℝ] L2On I) (ν' : ℝ),
    (∀ x y : L2On I, inner ℝ (Y x) y = inner ℝ x (Y y)) →
    (∀ x : L2On I, ‖x‖ ^ 2 ≤ inner ℝ x (Y x)) →
    0 < ν' →
    (∀ e : I, ∑' e' : I, ENNReal.ofReal
        (|entry Y e e'| * (Real.exp (ν' * (ldist (e : Link ℤ) (e' : Link ℤ) : ℝ)) - 1)) ≤ 2⁻¹) →
    ∃ Z : L2On I →L[ℝ] L2On I, Y.comp Z = ContinuousLinearMap.id ℝ (L2On I) ∧
      Z.comp Y = ContinuousLinearMap.id ℝ (L2On I) ∧
      ∀ e e' : I, |entry Z e e'| ≤ 2 * Real.exp (-(ν' * (ldist (e : Link ℤ) (e' : Link ℤ) : ℝ)))

end CombesThomas

/-! ## Statement 4.8 (s:cycles, note:751-754) -/

namespace Cycles

/-- The statement for fields with values in `M`: a field supported on the links with both endpoints in
the box `∏_i {a_i, …, b_i}` with divergence zero is `curl* F` for a plaquette field `F` supported on
the plaquettes with all four vertices in the box. -/
def For (M : Type) [AddCommGroup M] [Module ℝ M] : Prop :=
  ∀ a b : Pt ℤ, (∀ i, a i ≤ b i) →
    let inside := fun x : Pt ℤ => ∀ i, a i ≤ x i ∧ x i ≤ b i
    ∀ A : Field ℤ M, (∀ e, ¬ (inside e.1 ∧ inside e.tgt) → A e = 0) →
      divergence A = 0 → ∃ F : Plaq ℤ → M,
        (∀ p, ¬ (∀ k, inside (p.links k).1 ∧ inside (p.links k).tgt) → F p = 0) ∧
        A = curlStar F

/-- Statement 4.8 (finite cycles are boundaries): real fields, and Lie fields componentwise. -/
def Stmt (N : ℕ) : Prop := For ℝ ∧ For (Lie N)

end Cycles

/-! ## Statement 4.10 (s:km, note:799-807) -/

namespace Km

/-- Statement 4.10: every `K_m` is in the class (e.class) with constants depending on `m`; there are
`c > 0` and `C` (depending only on the construction) such that for every `m`: `K_m` is invariant under
the symmetries of `ℤ⁴`, its Maxwell coefficient is one, `c K̂_0 ≤ K̂_m ≤ C K̂_0` and
`|K̂_m(k) - K̂_0(k)| ≤ C|k|⁴` for real `k ≠ 0`, and where `|h(k)|² ≠ 0`: `C_m = Π Ĝ_m Π`,
`c|h|⁻² ≤ Ĝ_m ≤ C|h|⁻²` and `|Ĝ_m - |h|⁻²| ≤ C` (Loewner order of Hermitian matrices, `MatrixOrder`;
`|k|` Euclidean). -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  (∀ m : ℕ, ∃ η ν : ℝ, 0 < η ∧ η ≤ 1 ∧ 0 < ν ∧ InClass η ν (Kseq K.params m)) ∧
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ m : ℕ,
    let Km := Kseq K.params m
    Km.SymInv ∧ Km.HasMaxwell 1 ∧
    (∀ k : Dir → ℝ, k ≠ 0 →
      (c : ℂ) • symbolK0 k ≤ Km.symbolK k ∧ Km.symbolK k ≤ (C : ℂ) • symbolK0 k ∧
      mnorm (Km.symbolK k - symbolK0 k) ≤ C * kEuc k ^ 4) ∧
    ∀ k : Dir → ℝ, hsq k ≠ 0 →
      let G := Ghat K.b K.r m (realK k)
      let D := ((hsq k : ℂ)⁻¹) • (1 : Matrix Dir Dir ℂ)
      Km.transInv k = piK k * G * piK k ∧
      (c : ℂ) • D ≤ G ∧ G ≤ (C : ℂ) • D ∧ mnorm (G - D) ≤ C

end Km

/-! ## Statement 4.12 (s:kmstrip, note:879-888) -/

namespace KmStrip

/-- **Statement 4.12** (s:kmstrip, l.km(ii), note:879-888). There are `c ∈ (0,1]`, `ν > 0` and `C`
such that for every `m ≥ 0` the form `K_m` satisfies (e.class) with `η = c` and the rate `ν`, and
`|K_m(e,e')| ≤ C e^{-3ν|e-e'|}`.

Differences from the note: `c ≤ 1` is added, since (e.class) is defined for `0 < η ≤ 1` (note:639) and
the consumers apply Statement 4.9 with `η = c` (4.13, 4.14); it costs nothing (the class is monotone in
`η`). `InClass` contains the symmetry of `K_m`.

Uses: 4.10 (`Km.Stmt`), 4.11 (`Analytic.Stmt`, part (d)); `Facts.Fourier.Stmt`,
`Facts.Holo.ShiftStmt` (Fact 2.2(c)). Consumers: 4.13, 4.14, 7.1. -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∃ c ν C : ℝ, 0 < c ∧ c ≤ 1 ∧ 0 < ν ∧ ∀ m : ℕ,
    InClass c ν (Kseq K.params m) ∧
    ∀ e e' : Link ℤ, |Kseq K.params m e e'| ≤ C * Real.exp (-(3 * ν * (ldist e e' : ℝ)))

end KmStrip

/-! ## Statement 4.13 (s:stability, note:890-899) -/

namespace Stability

/-- `ε_i = sup_{k ≠ 0} |k|⁻⁴ |K̃̂_{i+1}(k) - (K̃_i)'^(k)|`, in `[0,∞]` (real `k`, Euclidean `|k|`). -/
def epsI (p : BlockParams) (Kt : ℕ → Kern) (i : ℕ) : ℝ≥0∞ :=
  ⨆ (k : Dir → ℝ) (_ : k ≠ 0),
    ENNReal.ofReal (mnorm ((Kt (i + 1)).symbolK k - ((Kt i).prime p).symbolK k) / kEuc k ^ 4)

/-- `Σ_{i<m} b^{-2(m-1-i)} ε_i`, in `[0,∞]`. -/
def accum (p : BlockParams) (Kt : ℕ → Kern) (m : ℕ) : ℝ≥0∞ :=
  ∑ i ∈ Finset.range m, ENNReal.ofReal (((p.b : ℝ)⁻¹) ^ (2 * (m - 1 - i))) * epsI p Kt i

/-- The conclusions of Statement 4.13 for the segment `K̃_0, …, K̃_{m₀}` (`Kt`) with the constants
`c`, `C`. -/
def Body (p : BlockParams) (c C : ℝ) (m0 : ℕ) (Kt : ℕ → Kern) : Prop :=
  (∀ m ≤ m0, ∀ k : Dir → ℝ,
    ENNReal.ofReal (mnorm ((Kt m).symbolK k - (Kseq p m).symbolK k)) ≤
      ENNReal.ofReal (C * kEuc k ^ 4) * accum p Kt m) ∧
  (∀ m ≤ m0, ∀ e e' : Link ℤ,
    ENNReal.ofReal |Kt m e e' - Kseq p m e e'| ≤
      ENNReal.ofReal C * min (accum p Kt m) (ENNReal.ofReal (Real.exp (-(c * (ldist e e' : ℝ)))))) ∧
  ∀ i < m0, (Kt (i + 1)).SymInv → ((Kt i).prime p).SymInv →
    (∃ π : ℝ, (Kt (i + 1)).HasMaxwell π ∧ ((Kt i).prime p).HasMaxwell π) →
    epsI p Kt i ≤ ENNReal.ofReal C * (Kt (i + 1) - (Kt i).prime p).norm4

/-- **Statement 4.13** (s:stability, l.stability for a finite segment, note:890-899). Let `0 < η ≤ 1`,
`ν > 0`. There are `c > 0` and `C`, depending only on the construction, `η` and `ν`, such that for every
`m₀` and every sequence `K̃_0 = K_0, K̃_1, …, K̃_{m₀}` with `K̃_i` in the class (e.class) for `η`, `ν`
(`1 ≤ i ≤ m₀`), for all `m ≤ m₀`: `|K̃̂_m(k) - K̂_m(k)| ≤ C|k|⁴ Σ_{i<m} b^{-2(m-1-i)} ε_i` in `[0,∞]` at
every real `k` (both sides `0` at `k = 0`); `|K̃_m(e,e') - K_m(e,e')| ≤ C min(Σ…, e^{-c|e-e'|})`; and for
`i < m₀`, if `K̃_{i+1}` and `(K̃_i)'` are invariant under the symmetries of `ℤ⁴` and have the same
Maxwell coefficient, then `ε_i ≤ C‖K̃_{i+1} - (K̃_i)'‖_(4)`.

Differences from the note, with reasons:
* The hypothesis "symmetric" of the last clause is dropped: `K̃_{i+1}` is in the class, which contains
  symmetry, and `(K̃_i)'` is in a class by 4.9(ii) (`K̃_0 = K_0` is in the class by
  `curlKern_inClass`). The hypothesis `m₀ ≥ 1` is dropped (for `m₀ = 0` the claims are trivial).
* "Same Maxwell coefficient" is `∃ π, both HasMaxwell π`; `HasMaxwell` includes summable rows.
* The decay rate `c` of the kernel bound is existential with `C` (the note's `e^{-c|e-e'|}`).
* At `k = 0` the right side is `0 · (…) = 0` in `[0,∞]`, which is the note's "both sides vanish".

Uses: 4.4 (`C_K ≤ η⁻¹|h|⁻²Π`, for the two factors `|k|⁻²` of the resolvent identity),
4.5 (the bound of `Conj`), 4.6, 4.9 ((ii) (e.covstep) and the class of `K'`), 4.12;
`Facts.Fourier.Stmt`. Consumer: 7.1. -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ η ν : ℝ, 0 < η → η ≤ 1 → 0 < ν → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (m0 : ℕ) (Kt : ℕ → Kern), Kt 0 = curlKern →
      (∀ i, 1 ≤ i → i ≤ m0 → InClass η ν (Kt i)) → Body K.params c C m0 Kt

end Stability

/-! ## Statement 4.14 (s:uniform, note:901-910) -/

namespace Uniform

/-- **Statement 4.14** (s:uniform, (e.uniform), note:901-910). There are `c, C > 0`, depending only on
the construction, such that for every `m ≥ 0`, all fine links `e, e'` and coarse links `f`:
`|Γ_m(e,e')| ≤ C e^{-c|e-e'|}` and `|J_m(e,f)| ≤ C e^{-c|e-bf|}`; and `J_m^*` maps test fields to test
fields.

Differences from the note: none. `J_m^* g` is `(Jseq p m).transpose.act g`, the series
`Σ_e J_m(e,f) g_e`, which converges absolutely by the two bounds (so it is not a `tsum` default).

Uses: 4.9 ((i) and (iv)), 4.12. Consumers: 4.15, 4.16, 4.17, 8.5. -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ m : ℕ,
    (∀ e e' : Link ℤ, |Gseq K.params m e e'| ≤ C * Real.exp (-(c * (ldist e e' : ℝ)))) ∧
    (∀ e f : Link ℤ,
      |Jseq K.params m e f| ≤ C * Real.exp (-(c * (pdist e.1 (coarseZ K.b f.1) : ℝ)))) ∧
    ∀ g : Field ℤ ℝ, IsTestField g → IsTestField ((Jseq K.params m).transpose.act g)

end Uniform

end YMFlow
