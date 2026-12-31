module

public import Phi44Eps.Defs.S5.Volume

/-!
# Lemma 5.7 (a test in a finite set), Lemma 5.8 (limits), and their consequences for the laws in a source

Paper `paper/phi44eps.tex`, lines 985–1060. All laws are those of the paper, `E_{R,h}` with `0 < R ≤ ∞`, `0 ≤ ε ≤ 1/5`, `0 < g ≤ ∞` and any mass (`b = -λ > 0` if `g = ∞`): `cutLawTop` on `ℤ³`,
`torusCutLawTop N` on the torus, `torusFieldLaw N` for the latter as a law of fields on `ℤ³`.

Sums of nonnegative terms are taken in `ℝ≥0∞`: a bound includes summability. The terms are nonnegative by Lemma 5.1 and Theorem 5.4.
-/

@[expose] public section

open Finset MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps

/-! ### Lemma 5.7 -/

/-- The left side of e.ferro.decay (line 1000) for a law of fields on `ℤ³`: `∑_{x₂,…,x_{2n}} V_n(0,x₂,…,x_{2n}) e^{c max_i |x_i|}`, in `ℝ≥0∞`. -/
noncomputable def cumulantDecaySum (μ : Measure Field) (n : ℕ) (c : ℝ) : ℝ≥0∞ :=
  ∑' x : PinnedFamily Site (2 * n), ENNReal.ofReal (signedCumulant μ x.1) * ENNReal.ofReal (Real.exp (c * familyNorm x.1))

/-- The same sum on the torus of side `N`, with periodic distances. -/
noncomputable def torusCumulantDecaySum {N : ℕ} [NeZero N] (μ : Measure (TorusField N)) (n : ℕ) (c : ℝ) : ℝ≥0∞ :=
  ∑' x : PinnedFamily (TorusSite N) (2 * n), ENNReal.ofReal (signedCumulant μ x.1) * ENNReal.ofReal (Real.exp (c * torusFamilyNorm x.1))

/-- **Lemma 5.7(i)** (`l.ferro.test`, line 990; a test in a finite set). Paper: "Let `0 < R ≤ ∞` and `w(x) = e^{s|x|}` with `s ≥ 0`. If `ρ_Λ(w) < 1`, then on `ℤ³` and on every torus into which `Λ`
embeds `∑_x G_R(x) w(x) ≤ (1 - ρ_Λ(w))⁻¹ ∑_{x ∈ Λ} E_Λ[φ(0)φ(x)] w(x)`." `Λ` is a finite set with `0 ∈ Λ` (line 985). On the torus `|x|` is the periodic distance to the origin. The inequality is in
`ℝ≥0∞`; since `ρ_Λ(w) < 1` its right side is finite. -/
def FiniteSetTest.partCriterion.Stmt : Prop :=
  ∀ ε ∈ Set.Icc (0 : ℝ) (1 / 5), ∀ (g : ℝ≥0∞) (lam : ℝ) (R : ℝ≥0∞), IsFerroParam g (-lam) → 0 < R →
    ∀ (Λ : Finset Site) (s : ℝ), 0 ∈ Λ → 0 ≤ s →
      let w : Site → ℝ := fun x => Real.exp (s * siteNorm x)
      let ρ : ℝ≥0∞ := exitWeight g (-lam) (cutInteraction ε lam R) Λ w
      let S : ℝ≥0∞ := ∑ x ∈ Λ, ENNReal.ofReal (twoPoint (cutBoxLaw ε g lam R Λ) x) * ENNReal.ofReal (w x)
      ρ < 1 →
        CutLawTopExists ε g lam R 0 ∧
        ∑' x : Site, ENNReal.ofReal (twoPoint (cutLawTop ε g lam R 0) x) * ENNReal.ofReal (w x) ≤ (1 - ρ)⁻¹ * S ∧
        ∀ (N : ℕ) [NeZero N], EmbedsInTorus N Λ →
          ∑ x : TorusSite N, ENNReal.ofReal (twoPoint (torusCutLawTop N ε g lam R 0) x) * ENNReal.ofReal (Real.exp (s * torusNorm x)) ≤ (1 - ρ)⁻¹ * S

/-- **Lemma 5.7(ii)** (`l.ferro.test`, line 990). Paper: "For all `R₁, C_χ < ∞` and `n ≥ 1` there are `c > 0` and `C`, depending only on these numbers, such that `R ≤ R₁` and `χ_R ≤ C_χ` on `ℤ³` imply, on `ℤ³` and on
every torus of side at least `C`, `∑_{x₂,…,x_{2n}} V_n(0,x₂,…,x_{2n}) e^{c max_i |x_i|} ≤ C`."

The constants do not depend on `ε`, `g` or the mass. For `n = 1` the function `V₁(0,x)` is `G_R(x)`. -/
def FiniteSetTest.partDecay.Stmt : Prop :=
  ∀ (R₁ Cchi : ℝ) (n : ℕ), 1 ≤ n → ∃ c > (0 : ℝ), ∃ C : ℝ,
    ∀ ε ∈ Set.Icc (0 : ℝ) (1 / 5), ∀ (g : ℝ≥0∞) (lam R : ℝ), IsFerroParam g (-lam) → 0 < R → R ≤ R₁ → cutSusceptibility ε g lam R ≤ ENNReal.ofReal Cchi →
      LatticeLawExists ε g lam (cutKernel ε R) 0 ∧
      cumulantDecaySum (cutLaw ε g lam R 0) n c ≤ ENNReal.ofReal C ∧
      ∀ (N : ℕ) [NeZero N], C ≤ N → torusCumulantDecaySum (torusCutLaw N ε g lam R 0) n c ≤ ENNReal.ofReal C

/-! ### Lemma 5.8 -/

/-- **Lemma 5.8(i)** (`l.ferro.limit`, line 1028; limits). Paper: "As `Λ ↑ ℤ³`, `R ↑ R₀ ≤ ∞` and `λ ↓ λ₀`, or `b ↑ b₀`, in any order, the moments and the susceptibilities of the free laws increase to those of the free
state at `(λ₀, R₀)`. The limit of the susceptibilities may be infinite."

Form. "In any order" is the joint convergence as `(Λ, R, λ) → (ℤ³, R₀, λ₀)` with `R ≤ R₀` and `λ ≥ λ₀`, together with the monotonicity in each variable (`FreeLawsIncrease.Stmt`) and the bound by the limit; every iterated
limit follows, with free laws in finite sets or with free states. For the Ising model `b = -λ`. The susceptibility of the free law in `Λ` is `∑_x E_Λ[φ(0)φ(x)]`. -/
def FreeLawLimits.partMonotone.Stmt : Prop :=
  ∀ ε ∈ Set.Icc (0 : ℝ) (1 / 5), ∀ (g : ℝ≥0∞) (lam₀ : ℝ) (R₀ : ℝ≥0∞), IsFerroParam g (-lam₀) → 0 < R₀ →
    CutLawTopExists ε g lam₀ R₀ 0 ∧
    (∀ (m : ℕ) (x : Fin m → Site),
      Tendsto (fun q : Finset Site × ℝ≥0∞ × ℝ => spinMoment (cutBoxLaw ε g q.2.2 q.2.1 q.1) univ x)
        (atTop ×ˢ 𝓝[≤] R₀ ×ˢ 𝓝[≥] lam₀) (𝓝 (spinMoment (cutLawTop ε g lam₀ R₀ 0) univ x)) ∧
      Tendsto (fun q : ℝ≥0∞ × ℝ => spinMoment (cutLawTop ε g q.2 q.1 0) univ x) (𝓝[≤] R₀ ×ˢ 𝓝[≥] lam₀) (𝓝 (spinMoment (cutLawTop ε g lam₀ R₀ 0) univ x))) ∧
    Tendsto (fun q : Finset Site × ℝ≥0∞ × ℝ => lawSusceptibility (cutBoxLaw ε g q.2.2 q.2.1 q.1)) (atTop ×ˢ 𝓝[≤] R₀ ×ˢ 𝓝[≥] lam₀) (𝓝 (chiTop ε g lam₀ R₀)) ∧
    Tendsto (fun q : ℝ≥0∞ × ℝ => chiTop ε g q.2 q.1) (𝓝[≤] R₀ ×ˢ 𝓝[≥] lam₀) (𝓝 (chiTop ε g lam₀ R₀)) ∧
    ∀ (R : ℝ≥0∞) (lam : ℝ), 0 < R → R ≤ R₀ → lam₀ ≤ lam → IsFerroParam g (-lam) →
      chiTop ε g lam R ≤ chiTop ε g lam₀ R₀ ∧ ∀ Λ : Finset Site, lawSusceptibility (cutBoxLaw ε g lam R Λ) ≤ chiTop ε g lam R

/-- The laws `μ i` converge to `ν` as in Lemma 5.8(ii) (line 1032): the moments (and exponential moments) converge, the susceptibilities converge, and the covariances converge in `ℓ¹`. -/
def ConvergesWithSusceptibility {ι : Type*} (μ : ι → Measure Field) (l : Filter ι) (ν : Measure Field) : Prop :=
  ConvergesLocally μ l ν ∧ Tendsto (fun i => lawSusceptibility (μ i)) l (𝓝 (lawSusceptibility ν)) ∧
    Tendsto (fun i => ∑' x : Site, ENNReal.ofReal |twoPoint (μ i) x - twoPoint ν x|) l (𝓝 0)

/-- `∑_{x₂,…,x_{2n}} |V_n^{(k)} - V_n|(0,x₂,…,x_{2n}) e^{c max_i |x_i|}` (e.ferro.limit, line 1034), in `ℝ≥0∞`. -/
noncomputable def cumulantDistance (μ ν : Measure Field) (n : ℕ) (c : ℝ) : ℝ≥0∞ :=
  ∑' x : PinnedFamily Site (2 * n), ENNReal.ofReal |signedCumulant μ x.1 - signedCumulant ν x.1| * ENNReal.ofReal (Real.exp (c * familyNorm x.1))

/-- **Lemma 5.8(ii)** (`l.ferro.limit`, line 1028; limits). Paper: "Let `(ε_k,g_k,λ_k,R_k)` converge to `(ε,g,λ,R)` with `χ_R < ∞`. Let `E^{(k)}` be the free state on `ℤ³`, or the law on a torus whose side tends to infinity,
with the parameters of index `k`. Then its moments and its susceptibility converge to those of the free state at the limit, and its covariance converges in `ℓ¹`. If `R < ∞`, then for every `n ≥ 1` there is `c > 0` with
`lim ∑_{x₂,…,x_{2n}} |V_n^{(k)} - V_n|(0,x₂,…,x_{2n}) e^{c max_i |x_i|} = 0`."

Form. The parameters converge along an arbitrary filter (`ParamsConverge`); a sequence is a special case, and the general form contains uniformity on compact sets of parameters (line 1056). A torus is regarded as its cube in
`ℤ³` (`torusFieldLaw`, line 1026). The number `c` is chosen after the limit parameters and `n`, and before the family; the proof gives this, because (e.ferro.decay) has uniform constants, and line 1056 needs it. The covariance is
stated through `G(x) = E[φ(0)φ(x)]`, which is enough by translation invariance. -/
def FreeLawLimits.partParameters.Stmt : Prop :=
  ∀ (ε : ℝ) (g : ℝ≥0∞) (lam : ℝ) (R : ℝ≥0∞), chiTop ε g lam R < ⊤ →
    (∀ (ι : Type) (l : Filter ι) (εs : ι → ℝ) (gs : ι → ℝ≥0∞) (lams : ι → ℝ) (Rs : ι → ℝ≥0∞), ParamsConverge l εs gs lams Rs ε g lam R →
      CutLawTopExists ε g lam R 0 ∧ (∀ᶠ i in l, CutLawTopExists (εs i) (gs i) (lams i) (Rs i) 0) ∧
      ConvergesWithSusceptibility (fun i => cutLawTop (εs i) (gs i) (lams i) (Rs i) 0) l (cutLawTop ε g lam R 0) ∧
      ∀ (Ns : ι → ℕ) [∀ i, NeZero (Ns i)], Tendsto Ns l atTop →
        ConvergesWithSusceptibility (fun i => torusFieldLaw (Ns i) (εs i) (gs i) (lams i) (Rs i) 0) l (cutLawTop ε g lam R 0)) ∧
    (R < ⊤ → ∀ n : ℕ, 1 ≤ n → ∃ c > (0 : ℝ),
      ∀ (ι : Type) (l : Filter ι) (εs : ι → ℝ) (gs : ι → ℝ≥0∞) (lams : ι → ℝ) (Rs : ι → ℝ≥0∞), ParamsConverge l εs gs lams Rs ε g lam R →
        Tendsto (fun i => cumulantDistance (cutLawTop (εs i) (gs i) (lams i) (Rs i) 0) (cutLawTop ε g lam R 0) n c) l (𝓝 0) ∧
        ∀ (Ns : ι → ℕ) [∀ i, NeZero (Ns i)], Tendsto Ns l atTop →
          Tendsto (fun i => cumulantDistance (torusFieldLaw (Ns i) (εs i) (gs i) (lams i) (Rs i) 0) (cutLawTop ε g lam R 0) n c) l (𝓝 0))

/-- **The susceptibility is continuous, and `χ_R < ∞` is an open condition** (unnumbered fact, line 1056). Paper: "So the set of parameters with `χ_R < ∞` is open, and `χ_R` is continuous on it. … If `χ_R = ∞` at the limit, then
the susceptibilities of `E^{(k)}` tend to infinity, since they are at least those of the free laws."

Form. In all cases `χ^{(k)} → χ_R` in `[0,∞]`, on `ℤ³` and on tori whose side tends to infinity. The last part is the case of fixed `ε` and `g`: `(λ,R) ↦ χ_R` is continuous with values in `[0,∞]` on the set of all
parameters, so `{χ_R < ∞}` is open in this set. -/
def SusceptibilityContinuous.Stmt : Prop :=
  (∀ (ε : ℝ) (g : ℝ≥0∞) (lam : ℝ) (R : ℝ≥0∞) (ι : Type) (l : Filter ι) (εs : ι → ℝ) (gs : ι → ℝ≥0∞) (lams : ι → ℝ) (Rs : ι → ℝ≥0∞),
    ParamsConverge l εs gs lams Rs ε g lam R →
      Tendsto (fun i => chiTop (εs i) (gs i) (lams i) (Rs i)) l (𝓝 (chiTop ε g lam R)) ∧
      ∀ (Ns : ι → ℕ) [∀ i, NeZero (Ns i)], Tendsto Ns l atTop →
        Tendsto (fun i => lawSusceptibility (torusFieldLaw (Ns i) (εs i) (gs i) (lams i) (Rs i) 0)) l (𝓝 (chiTop ε g lam R))) ∧
  ∀ ε ∈ Set.Icc (0 : ℝ) (1 / 5), ∀ g : ℝ≥0∞,
    ContinuousOn (fun q : ℝ × ℝ≥0∞ => chiTop ε g q.1 q.2) {q | IsFerroParam g (-q.1) ∧ 0 < q.2}

/-- **Uniform convergence on compact sets of parameters** (unnumbered fact, line 1056). Paper: "The convergence in (ii) is uniform on compact subsets, for instance for `R` in a compact interval."

Form. `ε` and `g` are fixed, and `K` is a compact set of pairs `(λ, R)` with `0 < R ≤ ∞` and `χ_R(λ) < ∞`. The laws are those on tori; on `ℤ³` the statement is the continuity in Lemma 5.8(ii). For every accuracy `η` there is one side
`N₀` for all of `K`. If the parameters also vary in `ε` and `g`, use Lemma 5.8(ii) with the filter of the family. -/
def UniformTorusLimit.Stmt : Prop :=
  ∀ ε ∈ Set.Icc (0 : ℝ) (1 / 5), ∀ (g : ℝ≥0∞) (K : Set (ℝ × ℝ≥0∞)), IsCompact K →
    (∀ q ∈ K, IsFerroParam g (-q.1) ∧ 0 < q.2 ∧ chiTop ε g q.1 q.2 < ⊤) →
    (∀ (s : Finset Site) (F : (s → ℝ) → ℝ), Continuous F → ExpBounded F → ∀ η > (0 : ℝ), ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N₀ ≤ N → ∀ q ∈ K,
      |∫ φ, F (restrictTo s φ) ∂torusFieldLaw N ε g q.1 q.2 0 - ∫ φ, F (restrictTo s φ) ∂cutLawTop ε g q.1 q.2 0| ≤ η) ∧
    (∀ η > (0 : ℝ), ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N₀ ≤ N → ∀ q ∈ K,
      ∑' x : Site, ENNReal.ofReal |twoPoint (torusFieldLaw N ε g q.1 q.2 0) x - twoPoint (cutLawTop ε g q.1 q.2 0) x| ≤ ENNReal.ofReal η) ∧
    ((∀ q ∈ K, q.2 < ⊤) → ∀ n : ℕ, 1 ≤ n → ∃ c > (0 : ℝ), ∀ η > (0 : ℝ), ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N₀ ≤ N → ∀ q ∈ K,
      cumulantDistance (torusFieldLaw N ε g q.1 q.2 0) (cutLawTop ε g q.1 q.2 0) n c ≤ ENNReal.ofReal η)

/-! ### Laws in a source on `ℤ³` -/

/-- **Lemmas 5.5 and 5.6 on `ℤ³`** (unnumbered fact, lines 1058–1060). Paper: "If `h` has finite support, then `E_{R,h}` is the free state with the weight `e^{⟨h,φ⟩}`, for every `R ≤ ∞`. Lemmas 5.5 and 5.6 pass to it from finite sets, for
functions `F_i` of finitely many spins, for `f_i` with finite support, and for limits of such functions in `L²`. … [`R < ∞`, `χ_R < ∞`, `h` of polynomial growth:] This defines `E_{R,h}`, and both lemmas hold for it."

Form. `AdmissibleSource` contains both cases. The limits in `L²` are not written out: a covariance is continuous in `L²`, and `LinearObservables.Stmt` gives the limits of linear functions. That the law in a source of finite support is the weighted
free state, and that for growing `h` it is the limit of the laws in the fields `h 1_B`, is background of part P1a (`FreeStateFiniteSource.Stmt`, `FreeStateGrowingSource.Stmt`). -/
def ArbitraryFieldLattice.Stmt : Prop :=
  ∀ ε ∈ Set.Icc (0 : ℝ) (1 / 5), ∀ (g : ℝ≥0∞) (lam : ℝ) (R : ℝ≥0∞) (h : Field), IsFerroParam g (-lam) → 0 < R → AdmissibleSource ε g lam R h →
    CutLawTopExists ε g lam R h ∧ HasExpMoments (cutLawTop ε g lam R h) ∧ HasExpMoments (cutLawTop ε g lam R 0) ∧
    PositivelyCorrelated (cutLawTop ε g lam R h) ∧
    CovarianceDominated (cutLawTop ε g lam R h) (cutLawTop ε g lam R 0) ∧
    LipschitzCovarianceBound (cutLawTop ε g lam R h) ∧
    SubgaussianBy (cutLawTop ε g lam R h) (cutLawTop ε g lam R 0) ∧
    ThirdCumulantBound (cutLawTop ε g lam R h) (cutLawTop ε g lam R 0)

/-- **Convergence of the laws in a source** (unnumbered fact, line 1060). Paper: "Let now `R < ∞` and `χ_R < ∞`, and let `h` grow at most like a power of `|x|`. … So the laws in the fields `h 1_B` converge with all moments as the ball `B` increases. … The laws on `𝕋_n` in the
same field on the cube have the same limit, since (e.ferro.decay) is uniform in large tori."

Form, as later sections use it. The convergence is uniform in all sources with `|h(x)| ≤ a(1+|x|)^p`, for fixed `a` and `p` (line 5356: "uniformly for sources of bounded amplitude"), and the parameters may converge as in Lemma 5.8(ii), for the laws on `ℤ³` and on tori whose
side tends to infinity (lines 3001, 3171, 3188: compact intervals of `R`, and `λ ↓ λ_c`). `F` is any continuous function of finitely many spins that grows at most exponentially; this contains all moments and exponential moments. Constant parameters give the statement of the paper. -/
def SourcedLawsConverge.Stmt : Prop :=
  ∀ (ε : ℝ) (g : ℝ≥0∞) (lam : ℝ) (R : ℝ≥0∞), R < ⊤ → chiTop ε g lam R < ⊤ →
    ∀ (ι : Type) (l : Filter ι) (εs : ι → ℝ) (gs : ι → ℝ≥0∞) (lams : ι → ℝ) (Rs : ι → ℝ≥0∞), ParamsConverge l εs gs lams Rs ε g lam R →
      ∀ (a : ℝ) (p : ℕ) (s : Finset Site) (F : (s → ℝ) → ℝ), Continuous F → ExpBounded F →
        (∀ h, HasGrowth a p h → CutLawTopExists ε g lam R h ∧ Integrable (fun φ => F (restrictTo s φ)) (cutLawTop ε g lam R h)) ∧
        ∀ η > (0 : ℝ),
          (∀ᶠ i in l, ∀ h, HasGrowth a p h → Integrable (fun φ => F (restrictTo s φ)) (cutLawTop (εs i) (gs i) (lams i) (Rs i) h) ∧
            |∫ φ, F (restrictTo s φ) ∂cutLawTop (εs i) (gs i) (lams i) (Rs i) h - ∫ φ, F (restrictTo s φ) ∂cutLawTop ε g lam R h| ≤ η) ∧
          ∀ (Ns : ι → ℕ) [∀ i, NeZero (Ns i)], Tendsto Ns l atTop →
            ∀ᶠ i in l, ∀ h, HasGrowth a p h → Integrable (fun φ => F (restrictTo s φ)) (torusFieldLaw (Ns i) (εs i) (gs i) (lams i) (Rs i) h) ∧
              |∫ φ, F (restrictTo s φ) ∂torusFieldLaw (Ns i) (εs i) (gs i) (lams i) (Rs i) h - ∫ φ, F (restrictTo s φ) ∂cutLawTop ε g lam R h| ≤ η

end Phi44Eps
