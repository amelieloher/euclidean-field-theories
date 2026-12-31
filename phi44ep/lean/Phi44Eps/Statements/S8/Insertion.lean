module

public import Phi44Eps.Defs.S7.Shapes
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# The insertion of a quadratic term and its response

Paper `paper/phi44eps.tex`, lines 2300–2304. "At every `R ∈ [r,R₁]` we add the term `(s/2) α d_r⟨φ,K_rφ⟩` to the exponent of the weight of `E_R`, and we denote the derivative at
`s = 0` by a prime." The law with the additional term is `insertedLaw ε g lam R s Q` of Section 7, here with `Q = flowKernel ε r = α d_r K_r`; line 2383 uses the same derivative `∂_Q`
for a general kernel `Q ≥ 0`, so `Q` is an argument.

* `insertedCumulant … Q x = V_n'(x)`, `insertedChi … Q = χ_R'`: derivatives at `s = 0` from the right (`derivWithin` on `[0,∞)`), since the law is defined for `s ≥ 0` (line 1685).
* `response ε g lam R r = θ_{r,R}`, `insertedMassLoop ε g lam R r = ι_R` (first the length `R` of the law, then the length `r` of the insertion), `insertedShapeWeight … Q` the weights of `μ_{n,R}'` (as in Section 7, a measure on lattice configurations is its weight
  function).
* `InsertionSeriesConverge ε g lam R Q`: the conditions under which all these are the paper's objects (rule J). They hold whenever `χ_R < ∞`: `InsertionDerivatives.Stmt`.
-/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace Phi44Eps

section

variable (ε : ℝ) (g : ℝ≥0∞) (lam R : ℝ)

/-- `V_n'(x₁,…,x_{2n})`: the derivative at `s = 0` of the signed cumulant of the law with the additional term `(s/2)⟨φ,Qφ⟩` in the exponent (line 2300), for a family of sites with any index
type with `2n` elements. For `n = 1` it is `G_R'`. -/
def insertedCumulant (Q : Site → ℝ) {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → Site) : ℝ :=
  derivWithin (fun s => signedCumulant (insertedLaw ε g lam R s Q) x) (Set.Ici 0) 0

/-- `χ_R`, as a real number, for the law with the additional term `(s/2)⟨φ,Qφ⟩` in the exponent. -/
def perturbedChi (Q : Site → ℝ) (s : ℝ) : ℝ := (susceptibility ε g lam (insertedCutoff ε R s Q)).toReal

/-- `χ_R'`, the derivative of `χ_R` at `s = 0` (line 2300); `∂_Q χ_R` of line 2383. -/
def insertedChi (Q : Site → ℝ) : ℝ := derivWithin (perturbedChi ε g lam R Q) (Set.Ici 0) 0

/-- The weights of `μ_{n,R}'`: the measure (e.mun) with `V_n'` in place of `V_n`; "the prefactor in (e.mun) is not differentiated" (line 2304). -/
def insertedShapeWeight (Q : Site → ℝ) {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → Site) : ℝ :=
  R ^ (((Fintype.card ι / 2 : ℕ) : ℝ) * alphaExp ε - 3 * (((Fintype.card ι / 2 : ℕ) : ℝ) - 1)) / cutChi ε g lam R ^ (2 * (Fintype.card ι / 2)) *
    insertedCumulant ε g lam R Q x

/-- The *response* `θ_{r,R} = χ_R'/χ_R` at the length `R` to the insertion of `(s/2) α d_r⟨φ,K_rφ⟩` (line 2302). -/
def response (r : ℝ) : ℝ := insertedChi ε g lam R (flowKernel ε r) / cutChi ε g lam R

/-- `ι_R = (α d_R/(2χ_R')) ∑_{x,y,z} K_R(y-z) V₂'(0,x,y,z)` (line 2302), for the insertion at the length `r`. The sum is written as in `loopSum`. -/
def insertedMassLoop (r : ℝ) : ℝ :=
  alphaExp ε * cutMass ε R / (2 * insertedChi ε g lam R (flowKernel ε r)) *
    ∑' p : PinnedFamily Site 2 × Site × Site,
      smoothingKernel R (p.2.1 - p.2.2) * insertedCumulant ε g lam R (flowKernel ε r) (attachSite (attachSite p.1.1 p.2.1) p.2.2)

/-- The conditions under which the objects above are the paper's: near `s = 0` the laws exist and have a finite susceptibility, the derivatives at `s = 0` exist, `V_n' ≥ 0` (line 2300, by
Theorem 5.4), `χ_R' = ∑ₓ G_R'(x) > 0`, and the series converge absolutely. `Q` is the kernel of the insertion. -/
structure InsertionSeriesConverge (Q : Site → ℝ) : Prop where
  lawExists : ∀ᶠ s in 𝓝[≥] (0 : ℝ), LatticeLawExists ε g lam (insertedCutoff ε R s Q) 0 ∧ susceptibility ε g lam (insertedCutoff ε R s Q) < ⊤
  chi : DifferentiableWithinAt ℝ (perturbedChi ε g lam R Q) (Set.Ici 0) 0
  chi_pos : 0 < cutChi ε g lam R
  cumulant : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (x : ι → Site), Even (Fintype.card ι) → 0 < Fintype.card ι →
    DifferentiableWithinAt ℝ (fun s => signedCumulant (insertedLaw ε g lam R s Q) x) (Set.Ici 0) 0 ∧ 0 ≤ insertedCumulant ε g lam R Q x
  /-- The sums over `x₂,…,x_{2n}`, with an exponential weight. -/
  summable : ∀ n : ℕ, 1 ≤ n → ∃ c > 0, Summable fun x : PinnedFamily Site (2 * n) => insertedCumulant ε g lam R Q x.1 * Real.exp (c * familyNorm x.1)
  /-- The sum over `x` of the derivatives is the derivative of the sum. -/
  chi_eq : insertedChi ε g lam R Q = ∑' x : Site, insertedCumulant ε g lam R Q (![0, x] : Fin 2 → Site)
  /-- The loops in `ι_R` (`n = 1`) and in the equation of `V₂'` (`n = 2`). -/
  loop : ∀ n : ℕ, 1 ≤ n → Summable fun p : PinnedFamily Site (2 * n) × Site × Site =>
    smoothingKernel R (p.2.1 - p.2.2) * insertedCumulant ε g lam R Q (attachSite (attachSite p.1.1 p.2.1) p.2.2)

end

/-- **The derivatives of an insertion** (facts without a number, lines 2300 and 2339). Paper: "The interaction increases with `s`, so `V_n' ≥ 0` by Theorem 5.4. At `R = r` the prime is the
derivative `r ∂_r` of the flow, since `-r ∂_r D_r = α d_r K_r`"; "There `θ_{r,r} = α y_r - ρ_r`". They follow from Proposition 7.1 (`p.flow`), which gives the derivatives and the convergence for the
law (e.flow.law) with `Q = α d_r K_r`, and Theorem 5.4.

Form. The range of `ε` is that of Section 7. No smallness of the coupling and no relation between `r` and `R` is needed. `χ_R' > 0` holds because `χ_R' = ∑_i Q(i) 𝒯(i)` with `𝒯 ≥ 0`
(`ReplicaDerivatives.Stmt`), and `𝒯(i) > 0` for `i ≠ 0`, also in the Ising model. The last clause is about `R = r`. -/
def InsertionDerivatives.Stmt : Prop :=
  ∀ ε ∈ Set.Icc (0 : ℝ) (1 / 10), ∀ (g : ℝ≥0∞) (lam : ℝ), IsFerroParam g (-lam) → ∀ r R : ℝ, 0 < r → 0 < R → cutSusceptibility ε g lam R < ⊤ →
    InsertionSeriesConverge ε g lam R (flowKernel ε r) ∧ 0 < insertedChi ε g lam R (flowKernel ε r) ∧
    (r = R →
      response ε g lam R R = alphaExp ε * runningMass ε g lam R - massLoop ε g lam R ∧
      ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (x : ι → Site), Even (Fintype.card ι) → 0 < Fintype.card ι →
        HasDerivAt (fun R' => signedCumulant (cutLaw ε g lam R' 0) x) (R⁻¹ * insertedCumulant ε g lam R (flowKernel ε R) x) R)

/-! ### Checks -/

/-- At `s = 0` the susceptibility is `χ_R`. -/
theorem perturbedChi_zero (ε : ℝ) (g : ℝ≥0∞) (lam R : ℝ) (Q : Site → ℝ) : perturbedChi ε g lam R Q 0 = cutChi ε g lam R := by
  have h : insertedCutoff ε R 0 Q = cutKernel ε R := by funext x; simp [insertedCutoff]
  rw [perturbedChi, h, cutChi]

/-- The weights of `μ_{n,R}'` for families indexed by `Fin (2n)`. -/
theorem insertedShapeWeight_fin (ε : ℝ) (g : ℝ≥0∞) (lam R : ℝ) (Q : Site → ℝ) (n : ℕ) (x : Fin (2 * n) → Site) :
    insertedShapeWeight ε g lam R Q x =
      R ^ (n * alphaExp ε - 3 * (n - 1)) / cutChi ε g lam R ^ (2 * n) * insertedCumulant ε g lam R Q x := by
  have h : Fintype.card (Fin (2 * n)) / 2 = n := by simp
  rw [insertedShapeWeight, h]

end Phi44Eps
