module

public import Phi44Eps.Defs.Core.Ferromagnet
public import Phi44Eps.Defs.Core.Cumulant
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# The free state, the laws `E_{R,h}` on `ℤ³`, the susceptibility and the critical point

Paper `paper/phi44eps.tex`, lines 160–166, 186–206, 210, 744–761, 983, 1058–1060.

* `freeState g b J h`: the limit, as `n → ∞`, of the free laws in the boxes `[-n,n]³` with the interaction kernel `J`, the source `h` restricted to the box and zero
  exterior spins (lines 164, 983), for the weak convergence of finite measures on `ℝ^{ℤ³}` with the product topology, that is, convergence in law of finitely many
  spins. It is a literal limit (`limUnder`); where the limit exists, `freeState_eq_of_tendsto` identifies it.
* `IsFreeState g b J h ν`: the box laws converge to the probability measure `ν` locally, with all moments and exponential moments. `FreeStateExists g b J h` says this of
  `freeState g b J h`; it is the condition that a statement asserts or assumes when it reads the free state (rule J).
* One definition for all sources (lines 1058–1060). The paper defines `E_{R,h}` as the free state with the weight `e^{⟨h,φ⟩}` if `h` has finite support, and for
  `R < ∞`, `χ_R < ∞` and `h` of polynomial growth as the limit of the laws in the fields `h 1_B` as the ball `B` increases. For a finite support the box law with the
  source `h` is the box law without source with the weight `e^{⟨h,φ⟩}`, as soon as the box contains the support; so the limit of the box laws is the weighted free state.
  For polynomial growth the source at `z` changes local means by at most `C|h(z)|e^{-c|z|}`, uniformly in the box, so the limits in the box and in `B` commute. Both facts are
  background: `Phi44Eps.FreeStateFiniteSource.Stmt` and `Phi44Eps.FreeStateGrowingSource.Stmt`. The same definition gives the free state in a uniform field `h > 0`,
  with or without cutoff (line 4630).
* `latticeLaw ε g lam D h`: the law on `ℤ³` with the mass `lam`, the additional energy `½⟨φ,Dφ⟩` and the source `h`. `D = 0`: without cutoff. `D = cutKernel ε R`: the
  law `E_{R,h}`, called `cutLaw ε g lam R h`. For `g = ∞`, `b = -lam`.
* `susceptibility ε g lam D = ∑ₓ E[φ(0)φ(x)]` in `ℝ≥0∞`: `χ(λ)` for `D = 0` (e.chi), `χ_R` for `D = cutKernel ε R` (line 210). The terms are nonnegative (Griffiths), so
  `ENNReal.ofReal` clips nothing, and the value is `⊤` exactly when the paper's sum is infinite. It is read for the interactions of the paper, which are ferromagnetic, and
  under `LatticeLawExists ε g lam D 0`.
* `criticalMass ε g = inf {λ : χ(λ) < ∞}` (line 164). For `g = ∞` it is `-b_c` with `b = -λ`: by Proposition `p.ferro.crit`(i), for the masses with `b > 0`, the set of
  finite susceptibility is not empty and has a finite positive supremum `b_c`; the masses `λ ≥ 0` give the field `0` with `χ = 0`, and adjoining `[0,∞)` leaves the infimum `-b_c` unchanged.
* `criticalLaw ε g` is the critical field, `criticalCutLaw ε g R h` its law `E_{R,h}`.
-/

@[expose] public noncomputable section

open MeasureTheory Filter ProbabilityTheory
open scoped ENNReal Topology

namespace Phi44Eps

/-! ### Means, covariances and pairings of a law of fields -/

section Law

variable {X : Type*}

/-- The mean `x ↦ E[φ(x)]` of a law of fields: `m_R(h)` for the law `E_{R,h}` (e.meancov, line 192). As for the covariance and `twoPoint`, the integral is the paper's number if the
spins have second moments (`LatticeLawExists` on `ℤ³`, `0 < g` on finite sets); otherwise it can be a default value. -/
def fieldMean (μ : Measure (X → ℝ)) (x : X) : ℝ := ∫ φ, φ x ∂μ

/-- The covariance matrix of a law of fields: `G_R(h)` for the law `E_{R,h}` (e.meancov, line 192). -/
def fieldCov (μ : Measure (X → ℝ)) (x y : X) : ℝ := cov[fun φ => φ x, fun φ => φ y; μ]

/-- `x ↦ E[φ(0)φ(x)]`: `G_R(x)` for the law `E_R` (line 210). -/
def twoPoint [Zero X] (μ : Measure (X → ℝ)) (x : X) : ℝ := ∫ φ, φ 0 * φ x ∂μ

/-- `⟨f,φ⟩ = ∑ₓ f(x)φ(x)`. It is a finite sum if `f` has finite support or `X` is finite; otherwise a statement that reads it asserts summability. -/
def fieldPairing (f φ : X → ℝ) : ℝ := ∑' x, f x * φ x

/-- For a nonempty family `q`, the derivative of `log Z` in the source at the directions `q₁,…,q_ℓ`: the joint cumulant of the variables `⟨qᵢ,φ⟩` under the law `μ` that
belongs to the source (lines 201, 206, 2799). On `ℤ³` the paper uses `log Z_R` only through these numbers (line 206); in finite volume see `torusLogZ`. -/
def logZDeriv {ι : Type*} [Fintype ι] [DecidableEq ι] (μ : Measure (X → ℝ)) (q : ι → X → ℝ) : ℝ :=
  jointCumulant μ fun i φ => fieldPairing (q i) φ

end Law

/-! ### Local convergence -/

/-- The spins of `φ` in the finite set `s`. -/
def restrictTo (s : Finset Site) (φ : Field) : s → ℝ := fun x => φ x

/-- `F` grows at most exponentially. This contains all polynomials and all exponentials of linear functions. -/
def ExpBounded {ι : Type*} [Fintype ι] (F : (ι → ℝ) → ℝ) : Prop := ∃ C : ℝ, ∀ z, |F z| ≤ C * Real.exp (C * ∑ i, |z i|)

/-- The laws `μ i` converge to `ν` locally, with all moments and exponential moments: for every continuous function `F` of finitely many spins that grows at most
exponentially, `F` is integrable under `ν` and eventually under `μ i`, and its means converge (lines 983, 1058–1060). -/
def ConvergesLocally {ι : Type*} (μ : ι → Measure Field) (l : Filter ι) (ν : Measure Field) : Prop :=
  ∀ (s : Finset Site) (F : (s → ℝ) → ℝ), Continuous F → ExpBounded F →
    Integrable (fun φ => F (restrictTo s φ)) ν ∧ (∀ᶠ i in l, Integrable (fun φ => F (restrictTo s φ)) (μ i)) ∧
      Tendsto (fun i => ∫ φ, F (restrictTo s φ) ∂μ i) l (𝓝 (∫ φ, F (restrictTo s φ) ∂ν))

/-! ### The free state -/

/-- The free law in the box `[-n,n]³` as an element of `FiniteMeasure Field`, which carries the topology of weak convergence. -/
def boxLawFinite (g : ℝ≥0∞) (b : ℝ) (J : Site → ℝ) (h : Field) (n : ℕ) : FiniteMeasure Field :=
  ⟨boxLaw g b J (box n) h, inferInstance⟩

/-- The free state with the interaction kernel `J` and the source `h`: the limit of the free laws in boxes (lines 164, 983, 1058–1060). -/
def freeState (g : ℝ≥0∞) (b : ℝ) (J : Site → ℝ) (h : Field) : Measure Field :=
  ((limUnder atTop (boxLawFinite g b J h) : FiniteMeasure Field) : Measure Field)

/-- `ν` is a probability measure to which the free laws in boxes converge locally, with all moments and exponential moments. -/
def IsFreeState (g : ℝ≥0∞) (b : ℝ) (J : Site → ℝ) (h : Field) (ν : Measure Field) : Prop :=
  IsProbabilityMeasure ν ∧ ConvergesLocally (fun n => boxLaw g b J (box n) h) atTop ν

/-- The free state exists: the box laws converge to `freeState g b J h`. -/
def FreeStateExists (g : ℝ≥0∞) (b : ℝ) (J : Site → ℝ) (h : Field) : Prop := IsFreeState g b J h (freeState g b J h)

/-- If the box laws converge weakly to `ν`, then `ν` is the free state. -/
theorem freeState_eq_of_tendsto {g : ℝ≥0∞} {b : ℝ} {J : Site → ℝ} {h : Field} {ν : FiniteMeasure Field}
    (H : Tendsto (boxLawFinite g b J h) atTop (𝓝 ν)) : freeState g b J h = ν := by
  unfold freeState
  rw [H.limUnder_eq]

/-! ### The laws of the paper on `ℤ³` -/

/-- The law on `ℤ³` with the mass `lam` (`b = -lam` if `g = ∞`), the source `h` and the additional energy `½⟨φ,Dφ⟩` (e.posterior, line 186; line 754). -/
def latticeLaw (ε : ℝ) (g : ℝ≥0∞) (lam : ℝ) (D : Site → ℝ) (h : Field) : Measure Field :=
  freeState g (-lam) (interactionKernel ε lam D) h

/-- The free state defining `latticeLaw ε g lam D h` exists. -/
def LatticeLawExists (ε : ℝ) (g : ℝ≥0∞) (lam : ℝ) (D : Site → ℝ) (h : Field) : Prop :=
  FreeStateExists g (-lam) (interactionKernel ε lam D) h

/-- The law `E_{R,h}` on `ℤ³`, for `0 < R < ∞` (line 190). -/
abbrev cutLaw (ε : ℝ) (g : ℝ≥0∞) (lam R : ℝ) (h : Field) : Measure Field := latticeLaw ε g lam (cutKernel ε R) h

/-- The susceptibility `∑ₓ E[φ(0)φ(x)]` of `latticeLaw ε g lam D 0`, in `ℝ≥0∞`: `χ(λ)` for `D = 0` (e.chi, lines 159–163). -/
def susceptibility (ε : ℝ) (g : ℝ≥0∞) (lam : ℝ) (D : Site → ℝ) : ℝ≥0∞ := ∑' x : Site, ENNReal.ofReal (twoPoint (latticeLaw ε g lam D 0) x)

/-- The susceptibility `χ_R = ∑ₓ G_R(x)` (line 210), in `ℝ≥0∞`. -/
abbrev cutSusceptibility (ε : ℝ) (g : ℝ≥0∞) (lam R : ℝ) : ℝ≥0∞ := susceptibility ε g lam (cutKernel ε R)

/-- The critical mass `λ_c = inf {λ : χ(λ) < ∞}` (line 164); for `g = ∞` it is `-b_c`. In Lean the infimum of an empty set or of a set that is not bounded below is `0`. So the number
is the paper's if the set is nonempty and bounded below (Proposition `p.ferro.crit`, line 1108), which Theorem A asserts: `χ(λ) < ∞` exactly for `λ > λ_c`. For `g = ⊤` the
masses `λ ≥ 0` are not in the paper; there the field is `0`, `χ = 0`, and this equivalence holds because `λ_c < 0`. -/
def criticalMass (ε : ℝ) (g : ℝ≥0∞) : ℝ := sInf {lam : ℝ | susceptibility ε g lam 0 < ⊤}

/-- The critical field: the free state at `λ_c`, or at `b_c` (line 164). -/
def criticalLaw (ε : ℝ) (g : ℝ≥0∞) : Measure Field := latticeLaw ε g (criticalMass ε g) 0 0

/-- The law `E_{R,h}` of the critical field, for `0 < R < ∞`. -/
abbrev criticalCutLaw (ε : ℝ) (g : ℝ≥0∞) (R : ℝ) (h : Field) : Measure Field := cutLaw ε g (criticalMass ε g) R h

/-- If `χ(λ)` is finite exactly for `λ > a`, then `λ_c = a`. -/
theorem criticalMass_eq_of_iff {ε : ℝ} {g : ℝ≥0∞} {a : ℝ} (h : ∀ lam, susceptibility ε g lam 0 < ⊤ ↔ a < lam) : criticalMass ε g = a := by
  have hset : {lam : ℝ | susceptibility ε g lam 0 < ⊤} = Set.Ioi a := Set.ext h
  rw [criticalMass, hset, csInf_Ioi]

end Phi44Eps
