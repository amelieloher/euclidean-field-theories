module

public import SigmaModel.Defs.Pred.Matrix

/-!
# b.clk-weighted-inverse, b.clk-massive-green
P2:L2405–2431. Symmetric-part inverse estimate and massive Green norms.
-/

@[expose] public section

open SigmaModel.Pred SigmaModel.Compact
open scoped Matrix

namespace SigmaModel

/-- Plane resolvents at every nonnegative spectral shift. The constants are
fixed before L and t, including when t is large. P2:L2409, and the
inverse-root resolvent integral. Prove via Bg.SymmetricCombesThomas on
finite sections and the same compactness argument as Bg.LatticeCombesThomas. -/
def CutPlaneShiftedInverse.Stmt : Prop :=
  ∀ c B rate : ℝ, 0 < c → 0 < B → 0 < rate →
    ∃ a C : ℝ, 0 < a ∧ a < rate ∧ 0 < C ∧
    ∀ (L : ℕ), 2 ≤ L → ∀ A : Lattice → Lattice → ℝ,
      PlanePrecision L c B rate A →
      ∀ t : ℝ, 0 ≤ t →
        ∃ G : Lattice → Lattice → ℝ, IsPlaneInverse (A + t • kerOne) G ∧
          (∀ x y, G x y = G y x) ∧
          (∀ x y, |G x y| ≤ C / (c / (L : ℝ)^2 + t) *
            Real.exp (-a * stepNorm (x-y) / L)) ∧
          ∀ G' : Lattice → Lattice → ℝ, IsPlaneInverse (A + t • kerOne) G' →
            (∃ m : ℝ, ∀ x y, |G' x y| ≤ m) → G' = G

/-- Constants depend only on the mass coefficient, row and second moment bounds
and input rate. The spectral gap is c/L². The bound holds for every height
of truncation and on the whole plane (P2:L2409–2418). -/
def CutWeightedInverse.Stmt : Prop :=
  ∀ c B rate : ℝ, 0 < c → 0 < B → 0 < rate →
    ∃ a C : ℝ, 0 < a ∧ a < rate ∧ 0 < C ∧
    ∀ (L : ℕ), 2 ≤ L → ∀ A : Lattice → Lattice → ℝ,
      PlanePrecision L c B rate A →
      (∃ G : Lattice → Lattice → ℝ, IsPlaneInverse A G ∧
        (∀ x y, G x y = G y x) ∧
        (∀ x y, |G x y| ≤ C * (L : ℝ)^2 * Real.exp (-a * stepNorm (x - y) / L)) ∧
        (∀ R : ℕ, (∀ x y z, A (x + R • z) (y + R • z) = A x y) →
          ∀ x y z, G (x + R • z) (y + R • z) = G x y) ∧
        ∀ G' : Lattice → Lattice → ℝ, IsPlaneInverse A G' →
          (∃ m : ℝ, ∀ x y, |G' x y| ≤ m) → G' = G) ∧
      ∀ (u f : Lattice → ℝ) (g : Edge → ℝ), Solves A u f g →
        ∀ z H a' f₂ fSup g₂ gSup, 0 ≤ H → 0 ≤ a' → a' ≤ a →
          0 ≤ f₂ → 0 ≤ fSup → 0 ≤ g₂ → 0 ≤ gSup →
          let χ := weight L a' z H
          WeightedData id χ f f₂ fSup → WeightedData Prod.fst χ g g₂ gSup →
          let M := L * f₂ + g₂
          Summable (fun x => (χ x * u x)^2) ∧
          Summable (fun e : Edge => (χ e.1 * grad u e)^2) ∧
          Real.sqrt (∑' x, (χ x * u x)^2) / L +
            Real.sqrt (∑' e : Edge, (χ e.1 * grad u e)^2) ≤ C * M

/-- First part of `CutMassiveGreenPointwise`: the heat kernel of the homogeneous reference form.
One shift of the contour by `s` in each coordinate; `Re k(p+iq) ≥ k(p) - C|q|²` since `k` is even.
The Green function is the integral of `exp(-t/L²) p t`, split at `t = L²`. P2:L2423. -/
def CutHeatKernel.Stmt : Prop :=
  ∀ c B rate : ℝ, 0 < c → 0 < B → 0 < rate →
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
    ∀ κ : Lattice → ℝ, PlaneForm c B rate (convKer κ) →
      ∃ p : ℝ → Lattice → ℝ, (∀ x, p 0 x = if x = 0 then 1 else 0) ∧
        (∀ t, 0 ≤ t → ∀ x, p t (-x) = p t x) ∧
        (∀ t, 0 ≤ t → ∀ x, HasDerivWithinAt (fun t => p t x)
          (-∑' y, κ y * p t (x - y)) (Set.Ici 0) t) ∧
        ∀ t s : ℝ, 0 ≤ t → 0 ≤ s → s ≤ δ → ∀ ds : List (Fin 2), ds.length ≤ 2 → ∀ x,
          |latticeDiff ds (p t) x| ≤ C / (1 + t) * ((Real.sqrt (1 + t))⁻¹ + s) ^ ds.length *
            Real.exp (-s * stepNorm x + C * t * s ^ 2)

/-- The Fourier shift and dyadic summation by parts in P2:L2423.
The output is a bound on the actual column and its differences, summing
shell bounds after the shift (the smooth shell cutoffs need not be analytic).
Constants depend only on the reference ellipticity and exponential entry bound.
The bottom shell is comparable to 1/L. -/
def CutMassiveGreenPointwise.Stmt : Prop :=
  ∀ c B rate : ℝ, 0 < c → 0 < B → 0 < rate →
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧
    ∀ (L : ℕ), 2 ≤ L → ∀ κ : Lattice → ℝ,
      PlaneForm c B rate (convKer κ) →
      ∃ G : Lattice → ℝ, IsPlaneInverse
        (convKer κ + (((L : ℝ)^2)⁻¹) • kerOne) (convKer G) ∧
        ∀ (ds : List (Fin 2)), ds.length ≤ 2 → ∀ x,
          |latticeDiff ds G x| ≤ C * Real.exp (-a * stepNorm x / L) *
            ∑ k ∈ Finset.range (Nat.log 2 L + 1),
              let r := ((2 : ℝ)^k)⁻¹
              r ^ ds.length / (1 + r * stepNorm x)^4

/-- Uniform over all convolution kernels in the indicated elliptic and
exponentially bounded class, and all L ≥ 2. P2:L2423–2427.
The norms count all directions (and both directions of each second difference). -/
def CutMassiveGreen.Stmt : Prop :=
  ∀ c B rate : ℝ, 0 < c → 0 < B → 0 < rate →
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧
    ∀ (L : ℕ), 2 ≤ L → ∀ κ : Lattice → ℝ,
      PlaneForm c B rate (convKer κ) →
      ∃ G : Lattice → ℝ, IsPlaneInverse
        (convKer κ + (((L : ℝ)^2)⁻¹) • kerOne) (convKer G) ∧
        (∀ ds : List (Fin 2), ds.length ≤ 2 →
          Summable (fun x => Real.exp (a * stepNorm x / L) *
            |latticeDiff ds G x|)) ∧
        (∀ ds : List (Fin 2), ds.length ≤ 1 →
          Summable (fun x => (Real.exp (a * stepNorm x / L) * latticeDiff ds G x)^2)) ∧
        Real.sqrt (∑' x, (Real.exp (a * stepNorm x / L) * G x)^2) ≤ C * L ∧
        (∀ j, (∑' x, Real.exp (a * stepNorm x / L) * |latticeDiff [j] G x|) ≤ C * L) ∧
        (∀ j, (∑' x, (Real.exp (a * stepNorm x / L) * latticeDiff [j] G x)^2) ≤
          C * Real.log (2 * L)) ∧
        ∀ j k, (∑' x, Real.exp (a * stepNorm x / L) * |latticeDiff [j,k] G x|) ≤
          C * Real.log (2 * L)

end SigmaModel
