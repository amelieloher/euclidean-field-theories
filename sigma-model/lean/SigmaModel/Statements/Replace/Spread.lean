module

public import SigmaModel.Defs.Replace.Energy
public import Mathlib.Analysis.Calculus.Gradient.Basic

/-!
# b.cpt.dirichlet-pgrowth, u.cpt.replace/compare, b.cpt.discrete-sobolev,
# u.cpt.replace/caccioppoli, u.cpt.replace/spread (P2:L1278–1379)
The minimizer is unconstrained in the ambient space. All coefficients of the
spread recursion are uniform in the penalty strength.
-/

@[expose] public section

open SigmaModel.Compact SigmaModel.Replace
open MeasureTheory
open scoped ContDiff
open scoped Matrix

namespace SigmaModel

noncomputable section

/-- Weighted segment convexity and growth, P2:L1282–1290. The constants are
uniform over the smooth transition profile and across the quadratic core. -/
def CompactReplaceGrowth.Stmt : Prop :=
  ∀ c : ℝ, 0 < c → ∃ a B : ℝ, 0 < a ∧ 0 < B ∧
    ∀ d : Tests, d.Valid →
    let g := gradient (Xi d c)
    ContDiff ℝ 2 (Xi d c) ∧
    (∀ v, a * W (lambda d) ‖v‖ ≤ Xi d c v ∧ Xi d c v ≤ B * W (lambda d) ‖v‖) ∧
    ∀ v w h : Amb 3,
      let A := scale (lambda d) (‖v‖ + ‖w‖)
      let T := ∫ t in (0 : ℝ)..1, fderiv ℝ g ((1-t) • v + t • w) h
      a * A * ‖h‖ ^ 2 ≤ inner ℝ h T ∧ ‖T‖ ≤ B * A * ‖h‖

/-- P2:L1302–1305. Existence and Euler equations on the actual finite affine
space, including the case of an empty Dirichlet region. -/
def CompactReplaceMinimum.Stmt : Prop :=
  ∀ c C rate : ℝ, 0 < c → 0 < C → 0 < rate →
    ∀ R : ℕ, 3 ≤ R → ∀ [NeZero R], ∀ d : Tests, d.Valid →
    ∀ Kbar : Matrix (Site R R) (Site R R) ℝ, IsQuadratic c C rate Kbar →
    ∀ q : Site R R → Amb 3, ∀ A : Finset (Site R R),
    ∃ v : Site R R → Amb 3, (∀ x ∉ A, v x = q x) ∧
      (∀ w, (∀ x ∉ A, w x = q x) → objective d c Kbar v ≤ objective d c Kbar w) ∧
      (∀ z : Site R R → Amb 3, (∀ x ∉ A, z x = 0) →
        fderiv ℝ (objective d c Kbar) v z = 0)

/-- P2:L1292–1318. Local quartic force is used only at sites in the
Dirichlet region. The tolerance in the comparison is uniform before L. -/
def CompactReplaceCompare.Stmt : Prop :=
  ∀ c C rate : ℝ, 0 < c → 0 < C → 0 < rate →
    ∃ B : ℝ, 0 < B ∧
    ∀ CL cr agr : ℝ, 0 < CL → 0 < cr → 0 < agr →
    ∃ τ₀ u₀ : ℝ, 0 < τ₀ ∧ 0 < u₀ ∧ u₀ ≤ 1 ∧
    ∀ ε : ℝ, 0 < ε → ∀ R : ℕ, ∀ [NeZero R], ∀ P : Problem R,
      P.Quadratic c C rate ε → P.Regular CL cr agr → P.Local →
      P.d.τ ≤ τ₀ → P.u ≤ u₀ → P.Stationary →
    ∀ l : ℝ, 64 ≤ l → l ≤ 1 / P.u →
      ∀ v : Site R R → Amb 3,
      (∀ y ∉ ball P.x (radius (l/2)), v y = ambient P.q y) →
      (∀ z : Site R R → Amb 3, (∀ y ∉ ball P.x (radius (l/2)), z y = 0) →
        fderiv ℝ (objective P.d c P.Kbar) v z = 0) →
      energy (lambda P.d) (ambient P.q - v) Finset.univ ≤
        B * scale (lambda P.d) P.u * l ^ 2 * P.u ^ 2 *
          (ε ^ 2 / l + (l * P.u) ^ (5 / 3 : ℝ))

/-- P2:L1351–1358. Counting norm inequality on the plane, with an explicit
finite support. The power on the derivative is a real power. -/
def CompactDiscreteSobolev.Stmt : Prop :=
  ∃ B : ℝ, 0 < B ∧ ∀ k : ℕ, 2 ≤ k →
    ∀ φ : Site 0 0 → Amb 3, Function.HasFiniteSupport φ →
      (∑' x, ‖φ x‖ ^ (2*k)) ^ (1/2 : ℝ) ≤
        B * k * (∑' x, ‖φ x‖ ^ (2*k-2)) ^ (1/2 : ℝ) *
          (∑' e : Bond 0, ‖φ e.tip - φ e.1‖ ^ 2) ^ (1/2 : ℝ)

/-- P2:L1320–1350. The cutoff of the weighted gradient is controlled in
counting H¹. The exterior part of the commutator uses the unchanged q. -/
def CompactReplaceCaccioppoli.Stmt : Prop :=
  ∀ c C rate : ℝ, 0 < c → 0 < C → 0 < rate →
    ∃ B η : ℝ, 0 < B ∧ 0 < η ∧
    ∀ ε : ℝ, 0 < ε → ∀ R : ℕ, ∀ [NeZero R], ∀ P : Problem R,
      P.Quadratic c C rate ε → P.Local → P.u ≤ 1 →
    ∀ l : ℝ, 64 ≤ l → l ≤ 1/P.u →
    ∀ v : Site R R → Amb 3,
      (∀ y ∉ ball P.x (radius (l/2)), v y = ambient P.q y) →
      (∀ z : Site R R → Amb 3, (∀ y ∉ ball P.x (radius (l/2)), z y = 0) →
        fderiv ℝ (objective P.d c P.Kbar) v z = 0) →
    ∀ i : Fin 2,
      let φ := localizedGradient (lambda P.d) l P.x v i
      (∑ x, ‖φ x‖^2) ≤ E (lambda P.d) v P.x l ∧
      (∑ e : Bond R, ‖diff φ e‖^2) ≤
        B * l⁻¹^2 * E (lambda P.d) v P.x l + B*P.u^2*Real.exp (-η*l)

/-- P2:L1320–1359. Difference only the homogeneous equation. The local
higher integrability form follows by applying the plane Sobolev inequality
to the cutoff of the weighted gradients. -/
def CompactReplaceHigherIntegrability.Stmt : Prop :=
  ∀ c C rate : ℝ, 0 < c → 0 < C → 0 < rate →
    ∀ k : ℕ, 2 ≤ k → ∃ B η : ℝ, 0 < B ∧ 0 < η ∧
    ∀ ε : ℝ, 0 < ε → ∀ R : ℕ, ∀ [NeZero R], ∀ P : Problem R,
      P.Quadratic c C rate ε → P.Local → P.u ≤ 1 →
    ∀ l : ℝ, 64 ≤ l → l ≤ 1/P.u →
    ∀ v : Site R R → Amb 3,
      (∀ y ∉ ball P.x (radius (l/2)), v y = ambient P.q y) →
      (∀ z : Site R R → Amb 3, (∀ y ∉ ball P.x (radius (l/2)), z y = 0) →
        fderiv ℝ (objective P.d c P.Kbar) v z = 0) →
      ∀ m : ℝ, 16 ≤ m → m ≤ l →
        E (lambda P.d) v P.x (l/m) ≤
          B * m ^ (-2+2/(k:ℝ)) *
            (E (lambda P.d) v P.x l + l ^ 2 * P.u ^ 2 * Real.exp (-η*l))

/-- P2:L1361–1369, transfer from the minimum. This isolates the scaling
and makes the constants of the geometric iteration explicit. -/
def CompactReplaceRecursion.Stmt : Prop :=
  ∀ c C rate : ℝ, 0 < c → 0 < C → 0 < rate →
    ∀ k : ℕ, 2 ≤ k → ∃ B η : ℝ, 0 < B ∧ 0 < η ∧
    ∀ CL cr agr : ℝ, 0 < CL → 0 < cr → 0 < agr →
    ∃ τ₀ u₀ : ℝ, 0 < τ₀ ∧ 0 < u₀ ∧ u₀ ≤ 1 ∧
    ∀ ε : ℝ, 0 < ε → ∀ R : ℕ, ∀ [NeZero R], ∀ P : Problem R,
      P.Quadratic c C rate ε → P.Regular CL cr agr → P.Local →
      P.d.τ ≤ τ₀ → P.u ≤ u₀ → P.Stationary →
    ∀ l m : ℝ, 64 ≤ l → l ≤ 1/P.u → 16 ≤ m → m ≤ l →
      P.F (l/m) / (l/m*P.u)^2 ≤
        B * m ^ (2/(k:ℝ)) * (P.F l / (l*P.u)^2) +
        B * m^2 * (ε^2/l + (l*P.u)^(5/3:ℝ) + Real.exp (-η*l))

/-- Reusable Steps 1–3, also needed in P2:L1679–1681. The exponent is
fixed before the iteration parameters and the sparse threshold. -/
def CompactReplacementSpread.Stmt : Prop :=
  ∀ c C rate : ℝ, 0 < c → 0 < C → 0 < rate →
    ∀ α : ℝ, 0 < α → α < 1 →
    ∃ (k m l₀ : ℕ) (ε : ℝ), 2 ≤ k ∧ 16 ≤ m ∧ 64 ≤ l₀ ∧ 0 < ε ∧
    ∀ CL cr agr : ℝ, 0 < CL → 0 < cr → 0 < agr →
    ∃ τ₀ u₀ : ℝ, 0 < τ₀ ∧ 0 < u₀ ∧ u₀ ≤ 1 ∧
    ∀ R : ℕ, ∀ [NeZero R], ∀ P : Problem R,
      P.Quadratic c C rate ε → P.Regular CL cr agr → P.Local →
      P.d.τ ≤ τ₀ → P.u ≤ u₀ → P.Stationary →
      P.u ^ α < P.F (8/P.u)

end
end SigmaModel
