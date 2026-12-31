module

public import Phi44.Defs.S12.Links
public import Phi44.Defs.S12.WeakCalculus

/-!
# The chain of observations across several levels (paper, Section 12.1, lines 3825–3872)

Line 3753: "It is convenient to count the spins as the level `-1`, with `φ_{-1} = φ`, `ℓ_{-1} = 1`, `g_{-1} = g`,
`∂_{-1} = ∂`." Line 3797: "As `φ, φ_0, φ_1, …` is a Markov chain, iteration gives (e.chain)".

**Extended levels.** We index the levels `-1, 0, …, M` by `e = i + 1 ∈ {0, …, M + 1}`: the extended level `0` is the spins,
the extended level `e + 1` is the level `e`. Every statement of Section 12 that lets `i` run from `-1` writes `i + 1` for
`i`; this is a difference of form, listed in each docstring.

**Data.** `ObservationChain` collects what the chain is made of: the odd `b`, the depth `M`, the sides `side j` of the levels
`0 ≤ j ≤ M` with `side j = b · side (j + 1)` for `j < M` (for the torus of depth `M` and `Q = L/ℓ_M`, `side j = levelSide Q b M j
= Q b^{M-j}`, `Phi44.Defs.S8a.Stop`), the bare mass and coupling of the spins, and the energies `H j` of the levels. The
tuned torus is one such chain (`depthChain`, file `Tuned.lean`).

**Conditional expectations given a later level** are compositions of the one-step laws: the law of `φ_j` given `φ_{j+1}`
(`conditionalLaw`, density `∝ e^{-H_j(φ) - ½|Tφ - φ'|²}`, Section 7.5) and the law of the spins given `φ_0` (`spinConditionalLaw`).
`condExpUp C e d F` is `E[F(φ_{e-1}) | φ_{e+d-1}]` as a function of the later field; it is defined by applying the last step at
the top, `E[F | φ_{n+1}] = E[E[F | φ_n] | φ_{n+1}]`, which is the conditional expectation in the joint law by the Markov
property (the joint law is not constructed). Likewise `linkUp C J e d M = E[𝒥^*_{i,m} M | φ_m]` for arrays `M` that are
functions of `φ_i` (line 4012; Step 3 of the proof of Proposition 12.3: "given `φ_{n'}`, the fields `φ_{n'+1}, …, φ_m` are
independent of `φ_i, …, φ_{n'-1}`").

**Mean maps.** `meanMap C e d` is the matrix `A` with `E[φ_m | φ_i] = A φ_i`: `T^{m-i}` for `i ≥ 0` and `T^m B` for `i = -1`
(e.liftlaw, line 3834). `blockSum C e d = B_{i,m} = (ℓ_m/ℓ_i) A` (line 3829).
-/

@[expose] public section

open MeasureTheory
open scoped Matrix

namespace Phi44

/-- Transport of a field along an equality of sides. -/
def castField {N N' : ℕ} (h : N = N') (φ : TorusField N) : TorusField N' := h ▸ φ

/-- Transport of a site along an equality of sides. -/
def castSite {N N' : ℕ} (h : N = N') (x : TorusSite N) : TorusSite N' := h ▸ x

/-- The chain `φ, φ_0, …, φ_M` of a torus of depth `M` (paper, lines 274–284, 3825): the odd number `b`, the depth `M`, the sides
of the levels with `side j = b · side (j + 1)` for `j < M`, the bare mass and the coupling of the spins, and the energies `H j` of
the levels. -/
structure ObservationChain where
  /-- The odd integer `b ≥ 3`. -/
  b : ℕ
  /-- The depth `M`. -/
  M : ℕ
  /-- The side `L/ℓ_j` of the torus at level `j`. -/
  side : ℕ → ℕ
  side_pos : ∀ j, 0 < side j
  b_pos : 0 < b
  side_step : ∀ j, j < M → side j = b * side (j + 1)
  /-- The bare mass `λ` of the spins. -/
  mass : ℝ
  /-- The bare coupling `g`. -/
  g : ℝ
  /-- The energy `H_j` of the level `j` (the density of `φ_j` is `∝ e^{-H_j}`). -/
  H : (j : ℕ) → TorusField (side j) → ℝ

namespace ObservationChain

variable (C : ObservationChain)

instance (j : ℕ) : NeZero (C.side j) := ⟨(C.side_pos j).ne'⟩

instance : NeZero C.b := ⟨C.b_pos.ne'⟩

/-- The side of the extended level `e` (`e = i + 1`): the spins (`e = 0`) live on the torus of side `L = side 0`. -/
def extSide : ℕ → ℕ
  | 0 => C.side 0
  | e + 1 => C.side e

instance (e : ℕ) : NeZero (C.extSide e) := by
  cases e <;> exact ⟨(C.side_pos _).ne'⟩

/-- `ℓ_i` at the extended level `e = i + 1`: `ℓ_{-1} = 1`, `ℓ_j = b^j` (lines 586, 3825). -/
def extEll : ℕ → ℝ
  | 0 => 1
  | e + 1 => (C.b : ℝ) ^ e

/-- The law of the field at the extended level `e`: the Gibbs measure of the spins (`e = 0`, `e.gibbs` on the torus) and the law
with density `∝ e^{-H_j}` of `φ_j` (`e = j + 1`). -/
noncomputable def extLaw : (e : ℕ) → Measure (TorusField (C.extSide e))
  | 0 => torusGibbs (C.side 0) C.mass C.g
  | e + 1 => gibbsLaw (C.H e)

/-- The energy `H_j` on the type `TorusField (b · side (j + 1))` of the step from `j` to `j + 1` (`j < M`). -/
def stepEnergy (j : ℕ) (hj : j < C.M) : TorusField (C.b * C.side (j + 1)) → ℝ :=
  fun φ => C.H j (castField (C.side_step j hj).symm φ)

/-- The law of the field at the extended level `e` given the field `φ'` at the extended level `e + 1`: the law of the spins given
`φ_0 = φ'` (`e = 0`), the law of `φ_j` given `φ_{j+1} = φ'` (`e = j + 1`, `j < M`). -/
noncomputable def stepLaw : (e : ℕ) → e ≤ C.M → TorusField (C.extSide (e + 1)) → Measure (TorusField (C.extSide e))
  | 0, _, φ' => spinConditionalLaw (C.side 0) C.mass C.g φ'
  | j + 1, h, φ' =>
      (conditionalLaw C.b (C.stepEnergy j (Nat.lt_of_succ_le h)) φ').map
        (castField (C.side_step j (Nat.lt_of_succ_le h)).symm)

/-- `E[F | φ_{m}]` for a function `F` of the field at the extended level `e`, as a function of the field at the extended level
`e + d` (`m = e + d - 1`): the composition of the one-step laws, the last step applied at the top. -/
noncomputable def condExpUp (e : ℕ) : (d : ℕ) → e + d ≤ C.M + 1 →
    (TorusField (C.extSide e) → ℂ) → TorusField (C.extSide (e + d)) → ℂ
  | 0, _, F => F
  | d + 1, h, F => fun φ' =>
      ∫ φ, condExpUp e d (by omega) F φ ∂C.stepLaw (e + d) (by omega) φ'

/-- The conditional expectation of a vector field (or array) entry by entry. -/
noncomputable def condExpUpField {κ : Type*} (e d : ℕ) (h : e + d ≤ C.M + 1)
    (v : TorusField (C.extSide e) → κ → ℂ) : TorusField (C.extSide (e + d)) → κ → ℂ :=
  fun φ' x => C.condExpUp e d h (fun φ => v φ x) φ'

/-- `E[|F|² | φ_m]`, as a lower integral (no junk value): the composition of the one-step laws applied to `|F|²`. -/
noncomputable def condSqUp (e : ℕ) : (d : ℕ) → e + d ≤ C.M + 1 →
    (TorusField (C.extSide e) → ENNReal) → TorusField (C.extSide (e + d)) → ENNReal
  | 0, _, F => F
  | d + 1, h, F => fun φ' =>
      ∫⁻ φ, condSqUp e d (by omega) F φ ∂C.stepLaw (e + d) (by omega) φ'

/-- The conditional variance `var(F | φ_m) = E[|F - E[F | φ_m]|² | φ_m]` at the field `φ'` of the extended level `e + d`, as a
lower integral over the composed law. It is computed with the composed law `stepLawUp` of `φ_i` given `φ_m`. -/
noncomputable def stepLawUp (e : ℕ) : (d : ℕ) → e + d ≤ C.M + 1 →
    TorusField (C.extSide (e + d)) → Measure (TorusField (C.extSide e))
  | 0, _, φ' => Measure.dirac φ'
  | d + 1, h, φ' => (C.stepLaw (e + d) (by omega) φ').bind (stepLawUp e d (by omega))

/-- `var(F | φ_m)(φ') = E[|F - E[F | φ_m = φ']|² | φ_m = φ']` (paper, (T2), line 4030). -/
noncomputable def condVarUp (e d : ℕ) (h : e + d ≤ C.M + 1) (F : TorusField (C.extSide e) → ℂ)
    (φ' : TorusField (C.extSide (e + d))) : ENNReal :=
  ∫⁻ φ, ‖F φ - ∫ ψ, F ψ ∂C.stepLawUp e d h φ'‖ₑ ^ 2 ∂C.stepLawUp e d h φ'

/-- The matrix `T` from the extended level `e` to `e + 1` (as a matrix with rows at the later level): `B = 1 + Δ/64` from the
spins to `φ_0` (`φ_0 = Bφ + ξ`, line 396), and `T` from `φ_j` to `φ_{j+1}` (`φ_{j+1} = Tφ_j + ξ`, line 280). -/
noncomputable def stepMean : (e : ℕ) → e ≤ C.M →
    Matrix (TorusSite (C.extSide (e + 1))) (TorusSite (C.extSide e)) ℝ
  | 0, _ => smoothing (C.side 0)
  | j + 1, h => Matrix.of fun y x =>
      blockAvg C.b (C.side (j + 1)) y (castSite (C.side_step j (Nat.lt_of_succ_le h)) x)

/-- The mean map `A` with `E[φ_m | φ_i] = A φ_i` from the extended level `e` to `e + d`: `T^{m-i}`, or `T^m B` if `i = -1`
(e.liftlaw, line 3834). -/
noncomputable def meanMap (e : ℕ) : (d : ℕ) → e + d ≤ C.M + 1 →
    Matrix (TorusSite (C.extSide (e + d))) (TorusSite (C.extSide e)) ℝ
  | 0, _ => 1
  | d + 1, h => C.stepMean (e + d) (by omega) * meanMap e d (by omega)

/-- The block sum `B_{i,m} = (ℓ_m/ℓ_i) T^{m-i}`, and `B_{-1,m} = ℓ_m T^m B` (paper, line 3829), from the extended level `e`
to `e + d`. -/
noncomputable def blockSum (e d : ℕ) (h : e + d ≤ C.M + 1) :
    Matrix (TorusSite (C.extSide (e + d))) (TorusSite (C.extSide e)) ℝ :=
  (C.extEll (e + d) / C.extEll e) • C.meanMap e d h

/-- A family of links: `J e φ' φ` is the matrix `𝒥_{e-1}` (`𝒥_{-1}` for `e = 0`) at the field `φ` of the extended level `e`
given the field `φ'` at the extended level `e + 1`, with rows at the level `e` and columns at the level `e + 1`. -/
abbrev LinkFamily := (e : ℕ) → TorusField (C.extSide (e + 1)) → TorusField (C.extSide e) →
    Matrix (TorusSite (C.extSide e)) (TorusSite (C.extSide (e + 1))) ℝ

/-- `J` is the family of the links `𝒥_{-1}, 𝒥_0, …, 𝒥_{M-1}` of the chain (paper, lines 3858 and 3863): `J 0` is the spin link
`𝒥_{-1}` and `J (j + 1)` is `𝒥_j`, transported to the sides of the step. -/
def IsLinkFamily (J : C.LinkFamily) : Prop :=
  IsSpinLink (C.side 0) C.mass C.g (J 0) ∧
    ∀ (j : ℕ) (hj : j < C.M), IsLink C.b (C.stepEnergy j hj) fun φ' φ =>
      Matrix.of fun u y => J (j + 1) φ' (castField (C.side_step j hj).symm φ) (castSite (C.side_step j hj).symm u) y

/-- One link applied to an array with rows in `κ`: `E[𝒥^*_{e-1} M | φ_e](x, y) = E[∑_u 𝒥_{e-1}(u, y) M(x, u) | φ_e]`. -/
noncomputable def linkStepExt {κ : Type*} (J : C.LinkFamily) (e : ℕ) (h : e ≤ C.M)
    (M : TorusField (C.extSide e) → κ → TorusSite (C.extSide e) → ℂ) :
    TorusField (C.extSide (e + 1)) → κ → TorusSite (C.extSide (e + 1)) → ℂ :=
  fun φ' x y => ∫ φ, ∑ u, (J e φ' φ u y : ℂ) * M φ x u ∂C.stepLaw e h φ'

/-- `E[𝒥^*_{i,m} M | φ_m]` for an array `M` that is a function of `φ_i` (`𝒥_{i,m} = 𝒥_i ⋯ 𝒥_{m-1}`, e.chain line 3869), from the
extended level `e` to `e + d`: the iterated one-link transfers (Markov property). Domain: for the links of the tuned
chain and an array with entries in `L²` of the law of `φ_i`, every integral of the iteration is a true integral at every field,
`ReverseLinkDomain.Stmt` (`S12/Background/Existence.lean`). -/
noncomputable def linkUp {κ : Type*} (J : C.LinkFamily) (e : ℕ) : (d : ℕ) → e + d ≤ C.M + 1 →
    (TorusField (C.extSide e) → κ → TorusSite (C.extSide e) → ℂ) →
    TorusField (C.extSide (e + d)) → κ → TorusSite (C.extSide (e + d)) → ℂ
  | 0, _, M => M
  | d + 1, h, M => C.linkStepExt J (e + d) (by omega) (linkUp J e d (by omega) M)

end ObservationChain

end Phi44
