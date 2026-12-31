module

public import SigmaModel.Defs.Obs.Law

/-!
# The law of one observation (paper, L762-L776, L2172)

d.obs.law and u.s45.selector. The derivative bounds of the selector are `Bg.SelectorFlatDeriv`.
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff

namespace SigmaModel

/-- **The observation of an abstract grid is Definition 4.1 on the ordinary grid** (d.obs.law,
L762-L772), as typed in `obsStep`. The equality holds at every output, without a condition on `f`.
-/
def OrdinaryStep.Stmt : Prop :=
  ∀ (n : ℕ) (φ : ℝ → ℝ) (L M : ℕ) [NeZero L] [NeZero M] (b : ℝ)
    (f : Config (Site (L * M) (L * M)) n → ℝ) (V : Config (Site M M) n), 0 < n → 0 < b →
      0 < ∑ k : Fin L × Fin L, rawWeight φ L k →
      Integrable f (productUnif (Site (L * M) (L * M)) n) →
      (ordinaryGrid φ L).observe (Periods.square (L * M) (L * M)) (Periods.square M M) b f V =
        obsStep φ L M b f V

/-- **The normalising factor** (u.s45.selector, L773-L775): `z_d(b)` does not depend on the unit
vector and is of order `b^{-d/2}` for `b ≥ 1`, `d = n - 1`. Polar integration; `Bg.SphereGraphChart`
with one site. -/
def Normaliser.Stmt : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (b : ℝ) (e : Sph n), 1 ≤ b →
    let z := ∫ v : Sph n, Real.exp (-b * ‖(v : Amb n) - e‖ ^ 2 / 2) ∂sphUnif n
    c * b ^ (-((n : ℝ) - 1) / 2) ≤ z ∧ z ≤ C * b ^ (-((n : ℝ) - 1) / 2) ∧
      ∀ e' : Sph n, ∫ v : Sph n, Real.exp (-b * ‖(v : Amb n) - e'‖ ^ 2 / 2) ∂sphUnif n = z

/-- **The averaged density of one block is smooth and positive, and is a probability density**
(u.s45.selector, L773). Smoothness is joint in the spins of the block and the output, in ambient
coordinates; the selector vanishes near mean zero. -/
def BlockKernel.Stmt : Prop :=
  ∀ (n : ℕ) (g : StepGrid) (A : ℕ → ℝ) (b : ℝ), 2 ≤ n → g.IsRegular A → 0 < b →
    ContDiff ℝ ∞ (fun p : (g.block → Amb n) × Amb n =>
      g.blockKernel b (fun k => if h : k ∈ g.block then p.1 ⟨k, h⟩ else 0) p.2) ∧
    ∀ s : Lattice → Sph n, (∀ v : Sph n, 0 < g.blockKernel b (fun k => (s k : Amb n)) v) ∧
      ∫ v : Sph n, g.blockKernel b (fun k => (s k : Amb n)) v ∂sphUnif n = 1

/-- **An observation keeps the total mass** (L2172, used for the volume scalar and in Section 16),
and its output is continuous, for real or complex integrable inputs; a nonnegative input which is
not almost everywhere zero has a positive output. -/
def ObserveMass.Stmt : Prop :=
  ∀ (n : ℕ) (g : StepGrid) (A : ℕ → ℝ) (b : ℝ), 2 ≤ n → g.IsRegular A → 0 < b →
    ∀ (G G' : Type) [AddCommGroup G] [AddCommGroup G'] [Fintype G] [Fintype G'] (T : Periods G)
      (T' : Periods G'), Periods.IsCoarse g T T' →
      (∀ f : Config G n → ℂ, Integrable f (productUnif G n) →
        Continuous (g.observe T T' b f) ∧
          ∫ V, g.observe T T' b f V ∂productUnif G' n = ∫ q, f q ∂productUnif G n) ∧
      ∀ f : Config G n → ℝ, Integrable f (productUnif G n) → (∀ q, 0 ≤ f q) →
        0 < ∫ q, f q ∂productUnif G n → ∀ V, 0 < g.observe T T' b f V

end SigmaModel
