module

public import KPZ.Defs.PathFunctionals
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-!
# Measurability in time, adaptedness and moments of path functionals

Background facts; none is a statement of the paper. They rest on Section 8.1
("use jointly measurable versions throughout") and Section 8.2
(`E[ξ(f_X) ξ(f_{X'})] = ∫_I w^l(X_r - X'_r) dr`; "The kernels are ... independent on
disjoint time intervals"). `JointTime` needs only the joint measurability
of the noise, the others `IsWhiteNoise`: the laws of paths are deterministic.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.Foundations

/-- **Joint measurability in the end time.** For a jointly measurable
`ξ` (no assumption on its law, so that it applies to the noise of a strip of times) and a start `s`:
`(t, X, ω) ↦ 𝒲_{[s,t]}(X)`, `(t, x, y, ω) ↦ Π^{[s,t]}_{s,t}(x, y)` (`t > s`) and
`(t, h, ω) ↦ flow s t h ω` (`t ≥ s`) are measurable.

Section 8.1 ("use jointly measurable versions throughout"). Needed to integrate in time. -/
def JointTime.Stmt : Prop :=
  ∀ (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞), 0 < d → 0 ≤ v → ENNReal.ofReal d ≤ l →
    ∀ (Ω : Type) [MeasurableSpace Ω] (ξ : NoiseSpace l → Ω → ℝ),
    Measurable (Function.uncurry ξ) → ∀ s : ℝ,
    Measurable (fun p : (ℝ × Path) × Ω => weight η d v ξ (Set.Icc s p.1.1) p.1.2 p.2) ∧
    Measurable (fun p : (Set.Ioi s × Plane × Plane) × Ω =>
      transitionKernel η d v ξ (Set.Icc s p.1.1) s p.1.1 p.1.2.1 p.1.2.2 p.2) ∧
    Measurable (fun p : (Set.Ici s × Height) × Ω => flow η d v ξ s p.1.1 p.1.2 p.2)

/-- **Path functionals with the noise active on `[0, t]` are functions of the noise in
`[0, t]`.** For a white noise, a finite measure `Λ` on `n`-tuples of paths and a bounded
measurable test `G(r, X)`, and `t ≥ 0`:
1. `A_t(G_t) = testAt t Λ (G t)` agrees almost surely with a variable measurable for the noise in
   `[0, t] × 𝕋_l`;
2. `(r, ω) ↦ A_r(G_r)` on `[0, t] × Ω` agrees almost everywhere with a function measurable for
   the Borel sets of `ℝ` times the noise in `[0, t] × 𝕋_l`.

Not in the paper (Section 8.2, "independent on disjoint time intervals", for kernels at
fixed points). `massAt` (`n = 1`), `pairAt` (`n = 2`, `Λ = μ ⊗ μ'`, `G_r(X) = w^l(X_0(r) -
X_1(r))`), `crossAt` (`n + 1` paths) and, by 2, the killing `E_t` are of this form.
"determined by the noise on `J`" means measurability up to null sets (joint
measurability of `ξ` does not give exact measurability). -/
def AdaptedPathFunctionals.Stmt : Prop :=
  ∀ (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞), 0 < d → 0 ≤ v → ENNReal.ofReal d ≤ l →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace l → Ω → ℝ), IsWhiteNoise l ξ P →
  ∀ (n : ℕ) (Λ : Measure (Fin n → Path)) [IsFiniteMeasure Λ]
    (G : ℝ → (Fin n → Path) → ℝ), Measurable (Function.uncurry G) →
    (∃ C : ℝ, ∀ r X, |G r X| ≤ C) → ∀ t : ℝ, 0 ≤ t →
    (∃ φ : Ω → ℝ, Measurable[noiseSigma ξ (Set.Icc 0 t ×ˢ Set.univ)] φ ∧
      (fun ω => testAt η d v ξ t Λ (G t) ω) =ᵐ[P] φ) ∧
    ∃ ψ : ℝ × Ω → ℝ,
      Measurable[(inferInstance : MeasurableSpace ℝ).prod
        (noiseSigma ξ (Set.Icc 0 t ×ˢ Set.univ))] ψ ∧
      (fun p : ℝ × Ω => testAt η d v ξ p.1 Λ (G p.1) p.2) =ᵐ[(volume.restrict (Set.Icc 0 t)).prod P] ψ

/-- **Moments of path functionals, of their increments in time, and inverse moments of masses.** For
`0 < d ≤ l`, `v ≥ 0`, `n`, `1 ≤ p < ∞` and `T ≥ 0` there is `C` such that for every white noise and
`0 ≤ s ≤ t ≤ T`:
1. for a finite measure `Λ` on `n`-tuples of paths and a measurable `G` with `|G| ≤ 1`,
   `‖A_t(G)‖_{L^p} ≤ C Λ(1)` and `‖A_t(G) - A_s(G)‖_{L^p} ≤ C √(t-s) Λ(1)`, `A_t = testAt t Λ`;
2. for a probability law `μ` on paths, almost surely `M_t > 0`, and
   `‖M_t‖_{L^p}, ‖M_t⁻¹‖_{L^p} ≤ C`, `‖M_t - M_s‖_{L^p} ≤ C √(t-s)`, `M_t = massAt t μ`.

`C` does not depend on `Λ`, `μ`, `G`, `s`, `t`, the noise or the probability space (it is
`exp(c(n, p) w(0) T)` up to a factor). -/
def PathFunctionalMoments.Stmt : Prop :=
  ∀ (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞), 0 < d → 0 ≤ v → ENNReal.ofReal d ≤ l →
  ∀ (n : ℕ) (p T : ℝ), 1 ≤ p → 0 ≤ T → ∃ C : ℝ,
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace l → Ω → ℝ), IsWhiteNoise l ξ P →
  ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T →
    (∀ (Λ : Measure (Fin n → Path)) [IsFiniteMeasure Λ] (G : (Fin n → Path) → ℝ), Measurable G →
      (∀ X, |G X| ≤ 1) →
      eLpNorm (testAt η d v ξ t Λ G) (ENNReal.ofReal p) P ≤ ENNReal.ofReal C * Λ Set.univ ∧
      eLpNorm (fun ω => testAt η d v ξ t Λ G ω - testAt η d v ξ s Λ G ω) (ENNReal.ofReal p) P ≤
        ENNReal.ofReal (C * Real.sqrt (t - s)) * Λ Set.univ) ∧
    ∀ μ : Measure Path, IsProbabilityMeasure μ →
      (∀ᵐ ω ∂P, 0 < massAt η d v ξ t μ ω) ∧
      eLpNorm (massAt η d v ξ t μ) (ENNReal.ofReal p) P ≤ ENNReal.ofReal C ∧
      eLpNorm (fun ω => (massAt η d v ξ t μ ω)⁻¹) (ENNReal.ofReal p) P ≤ ENNReal.ofReal C ∧
      eLpNorm (fun ω => massAt η d v ξ t μ ω - massAt η d v ξ s μ ω) (ENNReal.ofReal p) P ≤
        ENNReal.ofReal (C * Real.sqrt (t - s))

end KPZ.Foundations
