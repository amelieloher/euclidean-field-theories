module

public import Phi44Eps.Defs.S5.Volume
public import Phi44Eps.Defs.Core.Running

/-!
# The free state on `ℤ³`: convergence, invariance, second moments, and the results of Sections 5.2 and 5.3

Paper `paper/phi44eps.tex`, lines 861 and 976–983 (unnumbered facts). The free state is `freeState g b J 0` of the core, for a general interaction kernel `J` (`IsInteractionKernel`): even,
nonnegative off the origin, summable. This covers `J_R` for `0 < R ≤ ∞` at every mass (`InteractionIncreases.Stmt`), and the law (e.flow.law) of line 1689 with the additional kernel `sQ`,
`Q ≥ 0`. For a general kernel the second moments are bounded by integration by parts against the quartic term, for `g = ∞` because `φ² = b`.

* `FreeStateLimit.Stmt`: convergence along all finite sets, monotonicity, determination by the moments (line 983). Existence along the boxes is also background of part P1a.
* `FreeStateInvariant.Stmt`: "It is translation invariant", with the lattice symmetries (line 1549) and the tori.
* `FreeLawsIncrease.Stmt`, `FreeLawBelowTorus.Stmt`: monotonicity in volume and interaction, moments and signed cumulants.
* `FreeStateInequalities.Stmt`, `FreeStateComparison.Stmt`, `FreeStateCumulantSigns.Stmt`: Lemma 5.1, Lemma 5.2 and Theorem 5.4 on `ℤ³` ("the results of Sections 5.2 and 5.3 hold for it").
* `SecondMomentBound.Stmt` (e.ferro.second); `RunningCouplingPositive.Stmt` (line 861).
* `LinearObservables.Stmt`: "limits of such functions in `L²`" (line 1058).
-/

@[expose] public section

open Finset MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps

/-- **The free state** (unnumbered fact, line 983). Paper: "the moments of the free laws increase with `Λ`, and … they are bounded. So they converge along every increasing sequence of finite sets with
the union `ℤ³`. By (e.ferro.gauss) the limits are the moments of exactly one law, the *free state*."

Form. The free law in `Λ` is `boxLaw g b J Λ 0`, a law of fields that vanish outside `Λ`; its moments with a site outside `Λ` are zero, so they increase with `Λ` for every family of sites. The
convergence is along the directed set of all finite sets (`atTop`), which contains every increasing sequence with union `ℤ³`; it holds with all moments and exponential moments (`ConvergesLocally`). The last
part: a law with the same moments is the free state (used at line 5699: "these moments determine the law"). -/
def FreeStateLimit.Stmt : Prop :=
  ∀ (g : ℝ≥0∞) (b : ℝ) (J : Site → ℝ), IsFerroParam g b → IsInteractionKernel J →
    FreeStateExists g b J 0 ∧ HasExpMoments (freeState g b J 0) ∧
    ConvergesLocally (fun Λ : Finset Site => boxLaw g b J Λ 0) atTop (freeState g b J 0) ∧
    (∀ (m : ℕ) (x : Fin m → Site), Monotone (fun Λ : Finset Site => spinMoment (boxLaw g b J Λ 0) univ x) ∧
      ∀ Λ : Finset Site, spinMoment (boxLaw g b J Λ 0) univ x ≤ spinMoment (freeState g b J 0) univ x) ∧
    ∀ ν : Measure Field, IsProbabilityMeasure ν →
      (∀ (m : ℕ) (x : Fin m → Site), Integrable (fun φ : Field => ∏ i, φ (x i)) ν ∧ spinMoment ν univ x = spinMoment (freeState g b J 0) univ x) →
      ν = freeState g b J 0

/-- **Invariance** (unnumbered facts, line 983: "It is translation invariant", line 976 for the torus, and line 1549: "`G_R` is invariant under permutations and sign changes of the coordinates").
The free state, also in a uniform field `c ≥ 0` if it exists there (line 4630), is invariant under translations, and under every additive bijection `T` of `ℤ³` with `J ∘ T = J`; for `J = J_R` these
include the signed permutations (`InteractionIncreases.Stmt`). A law on a torus with a uniform field of any sign is invariant under its translations. -/
def FreeStateInvariant.Stmt : Prop :=
  (∀ (g : ℝ≥0∞) (b : ℝ) (J : Site → ℝ) (c : ℝ), IsFerroParam g b → IsInteractionKernel J → 0 ≤ c → FreeStateExists g b J (fun _ => c) →
    (∀ a : Site, (freeState g b J fun _ => c).map (fun φ x => φ (x + a)) = freeState g b J fun _ => c) ∧
    ∀ T : Site ≃+ Site, (∀ x, J (T x) = J x) → (freeState g b J fun _ => c).map (fun φ x => φ (T x)) = freeState g b J fun _ => c) ∧
  ∀ (N : ℕ) [NeZero N] (ε : ℝ) (g : ℝ≥0∞) (lam : ℝ) (D : TorusSite N → ℝ) (c : ℝ) (a : TorusSite N),
    (torusLaw N ε g lam D fun _ => c).map (fun φ x => φ (x + a)) = torusLaw N ε g lam D fun _ => c

/-- **Free laws increase with the volume and the interaction** (unnumbered fact, lines 756, 861, 981–983, 1041 and 1740). For interaction kernels `J ≤ J'` (on the diagonal too), `b ≤ b'` and `Λ ⊂ Λ'`
the moments and the signed cumulants of even order of the free law in `Λ` with `(b,J)` are at most those of the free law in `Λ'` with `(b',J')`, and these are at most those of the free state with `(b',J')`;
the free states increase in the same way. A spin outside `Λ` is zero in the free law in `Λ`. So for the laws `E_R` these numbers increase with `R` and decrease with `λ`. -/
def FreeLawsIncrease.Stmt : Prop :=
  ∀ (g : ℝ≥0∞) (b b' : ℝ) (J J' : Site → ℝ), IsFerroParam g b → IsInteractionKernel J → IsInteractionKernel J' → b ≤ b' → (∀ x, J x ≤ J' x) →
    (∀ (m : ℕ) (x : Fin m → Site),
      (∀ Λ Λ' : Finset Site, Λ ⊆ Λ' → spinMoment (boxLaw g b J Λ 0) univ x ≤ spinMoment (boxLaw g b' J' Λ' 0) univ x) ∧
      (∀ Λ : Finset Site, spinMoment (boxLaw g b J Λ 0) univ x ≤ spinMoment (freeState g b' J' 0) univ x) ∧
      spinMoment (freeState g b J 0) univ x ≤ spinMoment (freeState g b' J' 0) univ x) ∧
    ∀ (n : ℕ) (x : Fin (2 * n) → Site), 1 ≤ n →
      (∀ Λ Λ' : Finset Site, Λ ⊆ Λ' → signedCumulant (boxLaw g b J Λ 0) x ≤ signedCumulant (boxLaw g b' J' Λ' 0) x) ∧
      (∀ Λ : Finset Site, signedCumulant (boxLaw g b J Λ 0) x ≤ signedCumulant (freeState g b' J' 0) x) ∧
      signedCumulant (freeState g b J 0) x ≤ signedCumulant (freeState g b' J' 0) x

/-- **A free law has a weaker interaction than a large torus** (unnumbered fact, lines 981, 1012 and 1047). For `0 < R ≤ ∞`, if `Λ` embeds into the torus of side `N`, then the moments and the signed cumulants of
the free law of `E_R` in `Λ` are at most those of `E_R` on the torus at the projected sites. On the torus itself both increase with `R` and decrease with `λ` (Lemma 5.1, Theorem 5.4 and
`InteractionIncreases.Stmt`). -/
def FreeLawBelowTorus.Stmt : Prop :=
  ∀ ε ∈ Set.Icc (0 : ℝ) (1 / 5), ∀ (g : ℝ≥0∞) (lam : ℝ) (R : ℝ≥0∞), IsFerroParam g (-lam) → 0 < R →
    ∀ (Λ : Finset Site) (N : ℕ) [NeZero N], EmbedsInTorus N Λ →
      (∀ (m : ℕ) (x : Fin m → Site),
        spinMoment (cutBoxLaw ε g lam R Λ) univ x ≤ spinMoment (torusCutLawTop N ε g lam R 0) univ fun i => torusProj N (x i)) ∧
      ∀ (n : ℕ) (x : Fin (2 * n) → Site), 1 ≤ n →
        signedCumulant (cutBoxLaw ε g lam R Λ) x ≤ signedCumulant (torusCutLawTop N ε g lam R 0) fun i => torusProj N (x i)

/-- **Lemma 5.1 for the free state** (`l.ferro.ineq`, line 780, on `ℤ³` by line 983). Functions `f` have finite support. That the moments increase with the interaction is `FreeLawsIncrease.Stmt`. -/
def FreeStateInequalities.Stmt : Prop :=
  ∀ (g : ℝ≥0∞) (b : ℝ) (J : Site → ℝ), IsFerroParam g b → IsInteractionKernel J →
    FreeStateExists g b J 0 ∧ CorrelationInequalitiesHold (freeState g b J 0)

/-- **Lemma 5.2 for free states** (`l.ferro.compare`, line 809, on `ℤ³` by line 983): `0 ≤ G(x,y) - G'(x,y) ≤ ∑_{u,v} G'(x,u) (J-J')(u-v) G(v,y)`.

Form. The sum over `u, v ∈ ℤ³` has nonnegative terms and is taken in `ℝ≥0∞`; it may be infinite. If the susceptibilities are finite, it is the sum in `ℝ`. -/
def FreeStateComparison.Stmt : Prop :=
  ∀ (g : ℝ≥0∞) (b : ℝ) (J J' : Site → ℝ), IsFerroParam g b → IsInteractionKernel J → IsInteractionKernel J' → (∀ x, J' x ≤ J x) →
    FreeStateExists g b J 0 ∧ FreeStateExists g b J' 0 ∧
    ∀ x y : Site,
      0 ≤ pairMoment (freeState g b J 0) x y - pairMoment (freeState g b J' 0) x y ∧
      ENNReal.ofReal (pairMoment (freeState g b J 0) x y - pairMoment (freeState g b J' 0) x y) ≤
        ∑' u : Site, ∑' v : Site, ENNReal.ofReal (pairMoment (freeState g b J' 0) x u) * ENNReal.ofReal (J (u - v) - J' (u - v)) *
          ENNReal.ofReal (pairMoment (freeState g b J 0) v y)

/-- **Theorem 5.4 for the free state** (`t.sign`, line 851, on `ℤ³` by line 983; line 861: "So `V_n ≥ 0`"). The monotonicity is `FreeLawsIncrease.Stmt`. The family is indexed by any finite type with a
positive even number of elements. -/
def FreeStateCumulantSigns.Stmt : Prop :=
  ∀ (g : ℝ≥0∞) (b : ℝ) (J : Site → ℝ), IsFerroParam g b → IsInteractionKernel J →
    FreeStateExists g b J 0 ∧ HasExpMoments (freeState g b J 0) ∧
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (x : ι → Site), Even (Fintype.card ι) → 0 < Fintype.card ι → 0 ≤ signedCumulant (freeState g b J 0) x

/-- **The second moments are bounded** (e.ferro.second, line 979, unnumbered fact): for `g < ∞` and `0 < R ≤ ∞`, `E_R[φ²(x)] ≤ λ₋/g + 1/√g` with `λ₋ = max(-λ, 0)`, on every torus, for the free law in every
finite set and for the free state. On a torus also `λ E_R[φ²(x)] + g E_R[φ⁴(x)] ≤ 1` (line 976). If `g = ∞`, then `φ²(x) = b` (first part). -/
def SecondMomentBound.Stmt : Prop :=
  ∀ ε ∈ Set.Icc (0 : ℝ) (1 / 5), ∀ (g : ℝ≥0∞) (lam : ℝ) (R : ℝ≥0∞), IsFerroParam g (-lam) → 0 < R →
    (g = ⊤ → (∀ (N : ℕ) [NeZero N] (h : TorusField N), ∀ᵐ φ ∂torusCutLawTop N ε g lam R h, ∀ x, φ x ^ 2 = -lam) ∧
      ∀ᵐ φ ∂cutLawTop ε g lam R 0, ∀ x, φ x ^ 2 = -lam) ∧
    (g < ⊤ →
      let M := max (-lam) 0 / g.toReal + 1 / √g.toReal
      (∀ (N : ℕ) [NeZero N] (x : TorusSite N),
        HasExpMoments (torusCutLawTop N ε g lam R 0) ∧
        lam * pairMoment (torusCutLawTop N ε g lam R 0) x x + g.toReal * ∫ φ, φ x ^ 4 ∂torusCutLawTop N ε g lam R 0 ≤ 1 ∧
        pairMoment (torusCutLawTop N ε g lam R 0) x x ≤ M) ∧
      (∀ (Λ : Finset Site) (x : Site), pairMoment (cutBoxLaw ε g lam R Λ) x x ≤ M) ∧
      ∀ x : Site, pairMoment (cutLawTop ε g lam R 0) x x ≤ M)

/-- **The running coupling is positive** (unnumbered fact, line 861: "Hence `g_R > 0` for every `R`"), for `0 < R < ∞` with `χ_R < ∞`, where `g_R` is defined. The fourth cumulants are summable, and
`χ_R > 0`. -/
def RunningCouplingPositive.Stmt : Prop :=
  ∀ ε ∈ Set.Icc (0 : ℝ) (1 / 5), ∀ (g : ℝ≥0∞) (lam R : ℝ), IsFerroParam g (-lam) → 0 < R → cutSusceptibility ε g lam R < ⊤ →
    0 < cutChi ε g lam R ∧ Summable (fun x : PinnedFamily Site 4 => signedCumulant (cutLaw ε g lam R 0) x.1) ∧ 0 < runningCoupling ε g lam R

/-- **Linear observables with summable weights** (background for "limits of such functions in `L²`", line 1058, and for `X_v = ⟨v,φ⟩` with `v ∈ ℓ¹(ℤ³)`, line 5457). If the second moments of the spins are bounded and
`f ∈ ℓ¹(ℤ³)`, then almost surely the series `∑_x f(x)φ(x)` converges absolutely, its sum `⟨f,φ⟩` is in `L²`, and the sums over finite sets converge to it in `L²`. -/
def LinearObservables.Stmt : Prop :=
  ∀ (μ : Measure Field) (M : ℝ) (f : Field), IsProbabilityMeasure μ → (∀ x, MemLp (fun φ : Field => φ x) 2 μ ∧ ∫ φ, φ x ^ 2 ∂μ ≤ M) → Summable (fun x => |f x|) →
    (∀ᵐ φ ∂μ, Summable fun x => |f x * φ x|) ∧ MemLp (fieldPairing f) 2 μ ∧
    Tendsto (fun s : Finset Site => ∫ φ, (linearSum s f φ - fieldPairing f φ) ^ 2 ∂μ) atTop (𝓝 0)

end Phi44Eps
