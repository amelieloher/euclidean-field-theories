module

public import KPZ.Defs.Disk
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.Analytic.Basic

/-!
# Proposition 5.4: the disk problem

It concerns (2.11) and (2.12) in Section 2.2.

Used in Step 1 of the proof of Lemma 5.5 (the minimiser at radius `rR`, its bounds and the
equation), in the proof of Lemma 5.7 (`|z||∇log χ| ≤ Cu`, and smoothness of `χ`), in Section 6.2
((2.12) at every cutoff `d ≤ 1`, analyticity, `𝔞(0) = 0`, `𝔞'(0) = 1`), in the proof of
Lemma 6.9, in Section 6.7 (`𝔞` increasing), in Step 1 of the proof of Proposition 7.5, and in
Sections 8.1, 9.1, 10.1 and 10.7 (`v ≤ 𝔞(v) ≤ v + Cv²`).

No noise enters this proposition.
-/

@[expose] public section

open MeasureTheory Laplacian
open scoped ContDiff

namespace KPZ

/-- **Proposition 5.4**, The disk problem.

"There are `v₁ > 0` and `C`, depending only on `η`, such that `𝔞` is real analytic on `[0, v₁]`
with `𝔞(0) = 0` and `v ≤ 𝔞(v) ≤ v + Cv²`, and the following holds. Let `0 < v ≤ v₁` and `R ≥ ε`
with `(2π)⁻¹ log(R/ε) < 1/𝔞(v)`. Then the minimum in (2.11) is attained at a unique `χ`,
(2.12) holds, `∫ wχ = u_R`, and `χ(z) = Γ_{|z|}` (`d ≤ |z| ≤ 1`),
`Γ_d ≤ χ(z) ≤ (1 + Cv) Γ_d` (`|z| ≤ d`), `|z| |∇χ(z)| ≤ C u_R χ(z)`."
Here `Γ_h = 1 + (u/2π) log(1/(h ∨ d))` (Section 5.2) and `u = u_R`.

Differences of form, each with its reason:
* `R` enters only through `d = ε/R ∈ (0, 1]` (`R ≥ ε`), so `u_R = referenceCoupling η d v` and the
  condition reads `(2π)⁻¹ log(1/d) < 1/𝔞(v)`.
* "real analytic on `[0, v₁]`" is `AnalyticOnNhd` (analytic at each point of `[0, v₁]`, two-sided
  at `0`); the proof gives analyticity on `|v| < 2v₁`.
* Added: `𝔞` is monotone on `[0, v₁]`. It follows from (2.11) (the energy decreases in `v`),
  used in Section 6.7; stated here because Lean's `sInf` needs the finiteness that only
  this proposition provides.
* "the minimum is attained at a unique `χ`" (over `f - 1 ∈ H¹₀(B_1)`): `H¹₀(B_1)` is the closure
  of the jets of `C_c^∞(B_1)` in `L² × L²` (`DiskJet`). The
  jet `q₀ = (χ - 1, ∇χ)` lies in this closure, its energy is `-u_R`, every jet in the closure has
  energy at least `-u_R`, and `q₀` is the only one with energy `-u_R`. Also `diskEnergy χ = -u_R`
  (the smooth-core energy; `u_R` is minus the infimum over `1 + C_c^∞(B_1)`).
* Added (true, used): `χ` is `C^∞` on the plane (extended outside the disk by the same logarithm,
  which is harmonic for `|z| > d/4`) and solves `Δχ + wχ = 0` in `B_1` (Section 2.2, "The
  minimiser `χ` solves `Δχ + wχ = 0` in `B_1`"). Lemma 5.5 uses the equation, Lemma 5.7 the
  smoothness ("smooth by interior regularity", in the proof of Lemma 5.7).
* Added (true, used): `χ` is radial. Lemma 5.5 uses "the radial weight `vρ_hχ`"
  (Step 4 of the proof of Lemma 5.5) and "`h` is radial" (in the proof of Lemma 5.7); the proof
  constructs `χ` from radial functions, and radiality also follows from uniqueness in the `H¹₀`
  closure by rotating jets.
* `∫ wχ` is over the plane; `w` vanishes outside `B_{d/4} ⊆ B_1`.
* The gradient bound is stated on the closed unit disk. -/
def DiskProblem.Stmt : Prop :=
  ∀ η : Mollifier, ∃ v₁ C : ℝ, 0 < v₁ ∧ 0 ≤ C ∧
    AnalyticOnNhd ℝ (cutoffCoupling η) (Set.Icc 0 v₁) ∧
    cutoffCoupling η 0 = 0 ∧
    MonotoneOn (cutoffCoupling η) (Set.Icc 0 v₁) ∧
    (∀ v ∈ Set.Icc 0 v₁, v ≤ cutoffCoupling η v ∧ cutoffCoupling η v ≤ v + C * v ^ 2) ∧
    ∀ v : ℝ, 0 < v → v ≤ v₁ → ∀ d : ℝ, 0 < d → d ≤ 1 →
      (2 * Real.pi)⁻¹ * Real.log (1 / d) < 1 / cutoffCoupling η v →
      let u := referenceCoupling η d v
      let Γ : ℝ → ℝ := fun h => 1 + u / (2 * Real.pi) * Real.log (1 / max h d)
      1 / u = 1 / cutoffCoupling η v - (2 * Real.pi)⁻¹ * Real.log (1 / d) ∧
      ∃ χ : Plane → ℝ, ContDiff ℝ ∞ χ ∧
        (∀ z z' : Plane, ‖z‖ = ‖z'‖ → χ z = χ z') ∧
        (∀ z : Plane, ‖z‖ = 1 → χ z = 1) ∧
        diskEnergy η d v χ = -u ∧
        (∃ q₀ ∈ closure smoothDiskJets,
          (q₀.1 : Plane → ℝ) =ᵐ[diskVolume] (fun z => χ z - 1) ∧
          (q₀.2 : Plane → Plane) =ᵐ[diskVolume] gradient χ ∧
          diskJetEnergy η d v q₀ = -u ∧
          ∀ q ∈ closure smoothDiskJets,
            -u ≤ diskJetEnergy η d v q ∧ (diskJetEnergy η d v q = -u → q = q₀)) ∧
        (∀ z : Plane, ‖z‖ < 1 → Δ χ z + pairPotential η d v z * χ z = 0) ∧
        (∫ z, pairPotential η d v z * χ z) = u ∧
        (∀ z : Plane, d ≤ ‖z‖ → ‖z‖ ≤ 1 → χ z = Γ ‖z‖) ∧
        (∀ z : Plane, ‖z‖ ≤ d → Γ d ≤ χ z ∧ χ z ≤ (1 + C * v) * Γ d) ∧
        ∀ z : Plane, ‖z‖ ≤ 1 → ‖z‖ * ‖gradient χ z‖ ≤ C * u * χ z

end KPZ
