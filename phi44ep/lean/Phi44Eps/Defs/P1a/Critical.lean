module

public import Phi44Eps.Defs.Core.Running

/-!
# The conditions of rule J for the critical field, and block spins

Paper `paper/phi44eps.tex`, lines 160–166, 210, 249–281.

The core definitions are literal formulas (limits, infima, series). `CriticalObjectsWellDefined ε g` collects the conditions under which they are the paper's objects at
`(ε, g)`. Each of Theorems A to E asserts it for the `(ε, g)` that it concerns. All of it is proved in Section 5 of the paper: the existence of the free states (line 983),
`χ(λ) < ∞ ↔ λ > λ_c` (Proposition `p.ferro.crit`, for the Ising model with `λ = -b`), and `χ_R < ∞` with summable cumulants at the critical point
(`p.ferro.crit`(iii), `l.ferro.test`(ii)). For the Ising model `g = ⊤` a mass `λ` stands for `b = -λ`, and the paper has `b > 0`: hence the condition `g = ⊤ → lam < 0`.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace Phi44Eps

/-- The conditions under which `criticalMass ε g`, `criticalLaw ε g`, the running quantities of the critical field and `greenKernel ε` are the paper's objects. -/
structure CriticalObjectsWellDefined (ε : ℝ) (g : ℝ≥0∞) : Prop where
  /-- For the Ising model `b_c = -λ_c > 0`: the critical point is one of the paper's parameters. -/
  criticalIsingMass : g = ⊤ → criticalMass ε g < 0
  /-- The infimum in `criticalMass` is that of a nonempty set which is bounded below. -/
  criticalMass_nonempty : {lam : ℝ | susceptibility ε g lam 0 < ⊤}.Nonempty
  criticalMass_bddBelow : BddBelow {lam : ℝ | susceptibility ε g lam 0 < ⊤}
  /-- The free state without cutoff exists at every admissible mass, with all moments and exponential moments (line 983). -/
  latticeLawExists : ∀ lam : ℝ, (g = ⊤ → lam < 0) → LatticeLawExists ε g lam 0 0
  /-- The free state with the cutoff `R` exists at every admissible mass. -/
  cutLawExists : ∀ lam R : ℝ, (g = ⊤ → lam < 0) → 0 < R → LatticeLawExists ε g lam (cutKernel ε R) 0
  /-- `χ(λ) < ∞` exactly for `λ > λ_c`. -/
  susceptibility_lt_top_iff : ∀ lam : ℝ, (g = ⊤ → lam < 0) → (susceptibility ε g lam 0 < ⊤ ↔ criticalMass ε g < lam)
  /-- `0 < χ_R < ∞` at the critical point, for `0 < R < ∞`. -/
  cutSusceptibility_pos : ∀ R : ℝ, 0 < R → 0 < cutSusceptibility ε g (criticalMass ε g) R
  cutSusceptibility_lt_top : ∀ R : ℝ, 0 < R → cutSusceptibility ε g (criticalMass ε g) R < ⊤
  /-- The series of the cumulants that define `g_R` and `μ_{n,R}` at the critical point converge absolutely. -/
  summable_cumulants : ∀ R : ℝ, 0 < R → ∀ n : ℕ, 1 ≤ n →
    Summable fun x : PinnedFamily Site (2 * n) => signedCumulant (criticalCutLaw ε g R 0) x.1
  /-- `1/ω` is integrable, so `greenKernel ε` is the Green function. -/
  integrableOn_inv_latticeSymbol : IntegrableOn (fun p => (latticeSymbol ε p)⁻¹) brillouinZone

/-- The sites with `|x|_∞ ≤ r`. -/
def supBall (r : ℝ) : Finset Site := (box ⌈r⌉₊).filter fun x => siteSupNorm x ≤ r

/-- The sites with `|x| ≤ r`, for the Euclidean norm. -/
def siteBall (r : ℝ) : Finset Site := (box ⌈r⌉₊).filter fun x => siteNorm x ≤ r

/-- The normalised block spin `S_R = R^{-(3+α)/2} ∑_{|x|_∞ ≤ R/2} φ(x)` (line 276). -/
def blockSpin (ε R : ℝ) (φ : Field) : ℝ := R ^ (-((3 + alphaExp ε) / 2)) * ∑ x ∈ supBall (R / 2), φ x

theorem mem_supBall {r : ℝ} {x : Site} : x ∈ supBall r ↔ siteSupNorm x ≤ r := by
  refine ⟨fun h => (Finset.mem_filter.1 h).2, fun h => Finset.mem_filter.2 ⟨?_, h⟩⟩
  refine Fintype.mem_piFinset.2 fun k => ?_
  have h1 : ((|x k| : ℤ) : ℝ) ≤ (⌈r⌉₊ : ℝ) := by
    have h2 : ‖x k‖ ≤ siteSupNorm x := norm_le_pi_norm x k
    rw [Int.norm_eq_abs] at h2
    push_cast
    exact h2.trans (h.trans (Nat.le_ceil r))
  have h3 : |x k| ≤ (⌈r⌉₊ : ℤ) := by exact_mod_cast h1
  exact Finset.mem_Icc.2 (abs_le.1 h3)

end Phi44Eps
