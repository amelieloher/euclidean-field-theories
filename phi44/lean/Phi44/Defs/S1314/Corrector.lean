module

public import Phi44.Defs.S1314.Symbol

/-!
# The Helffer–Sjöstrand operator `ℋ` on vector fields of a torus, `𝖯_R`, the corrector `𝖭_R` (paper, lines 5080–5138)

Line 5002: "On the tuned torus we use the operator `ℋ = −𝓛 + H''` of Section 13 on vector fields at level `−1`." Line 5048:
"`𝖯_R := R^{-2}(ℋ + R^{-2})^{-1}`, `𝖭_R := 𝖯_R1`, `‖u‖_R² := ‖u‖² + R²⟨u, ℋu⟩`."

A vector field of the spins is a function `u : TorusField L → TorusSite L → ℂ` (line 3839; complex, as in Section 12). Encoding:

* `gibbsHessian L mass g φ = H''(φ) = −Δ + diag(mass + 3gφ(x)²)`, the Hessian of `gibbsEnergy L mass g`
  (`Phi44.Defs.S7.FirstEnergy`), written out.
* `HVecDomain μ u Gu`: every component `u(·)(y)` has the square-integrable weak gradient `Gu y` (`Phi44.IsWeakGrad`) and
  `φ(y)u(φ)(y) ∈ L²`, so that both terms of the form below are finite. This is the form domain of `ℋ`.
* `hForm μ mass g u Gu v Gv = ⟨u, ℋv⟩ = ∑_y ⟨∂u(y), ∂v(y)⟩ + 𝔼[∑_{x,y} conj(u(x)) H''(x,y) v(y)]`: `−𝓛` acts on each component
  (`⟨F, −𝓛G⟩ = ⟨∂F, ∂G⟩`), and `H''` is the multiplication by the Hessian.
* `IsHResolvent μ mass g R u' u Gu`: `u = 𝖯_R u' = R^{-2}(ℋ + R^{-2})^{-1}u'`, by the defining relation of the resolvent of the
  operator of a closed form: `R > 0`, the datum `u'` is square-integrable (`𝖯_R` acts on `L²`, line 5128; without
  this the relation also holds for some forcings outside `L²`), `u` is in the form domain and
  `⟨v, ℋu⟩ + R^{-2}⟨v, u⟩ = R^{-2}⟨v, u'⟩` for every `v` in it. No choice: statements quantify over `u` with this predicate;
  existence and uniqueness (Lax–Milgram, `ℋ ≥ 0`) are the background statement `Phi44.HResolventExistsUnique.Stmt`.
* `IsCorrector μ mass g R u Gu`: `u = 𝖭_R = 𝖯_R 1`, with `1` the constant vector field.
* `rNormSq μ mass g R u Gu = ‖u‖_R² = ‖u‖² + R² Re⟨u, ℋu⟩`.
* Line 5057: `siteSetDist U U' = d(U, U')`, the Euclidean distance (`torusDist`) of two sets of sites (`0` if one is
  empty, where the bound of Lemma 14.2 (i) is trivial); `gradSqSites h = |∇h|² = ∑_{x∼y}|h(x) − h(y)|²`, summed over the bonds
  `{x, x + e_k}`; `normSqSites h = |h|²`.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal ComplexConjugate Matrix

namespace Phi44

variable (L : ℕ) [NeZero L]

/-- The Hessian `H''(φ) = −Δ + diag(mass + 3gφ(x)²)` of the torus energy `gibbsEnergy L mass g` (line 4501). -/
def gibbsHessian (mass g : ℝ) (φ : TorusField L) : Matrix (TorusSite L) (TorusSite L) ℝ :=
  -laplacian L + Matrix.diagonal fun x => mass + 3 * g * φ x ^ 2

variable {L}

/-- The vector field `u` is in the form domain of `ℋ`, with the weak gradients `Gu y` of its components. -/
def HVecDomain (μ : Measure (TorusField L)) (u : TorusField L → TorusSite L → ℂ)
    (Gu : TorusSite L → TorusField L → TorusSite L → ℂ) : Prop :=
  ∀ y, IsWeakGrad μ (fun φ => u φ y) (Gu y) ∧ MemLp (fun φ => (φ y : ℂ) * u φ y) 2 μ

/-- The form `⟨u, ℋv⟩ = ∑_y ⟨∂u(y), ∂v(y)⟩ + 𝔼[∑_{x,y} conj(u(x)) H''(x,y) v(y)]` of `ℋ = −𝓛 + H''` (lines 4502, 5082). -/
def hForm (μ : Measure (TorusField L)) (mass g : ℝ) (u : TorusField L → TorusSite L → ℂ)
    (Gu : TorusSite L → TorusField L → TorusSite L → ℂ) (v : TorusField L → TorusSite L → ℂ)
    (Gv : TorusSite L → TorusField L → TorusSite L → ℂ) : ℂ :=
  (∑ y, l2InnerField μ (Gu y) (Gv y)) +
    ∫ φ, ∑ x, ∑ y, conj (u φ x) * (gibbsHessian L mass g φ x y : ℂ) * v φ y ∂μ

/-- `u = 𝖯_R u' = R^{-2}(ℋ + R^{-2})^{-1}u'` with the weak gradients `Gu` (line 5128): `R > 0`, every component of `u'` is in
`L²(μ)`, `u` is in the form domain and `⟨v, ℋu⟩ + R^{-2}⟨v, u⟩ = R^{-2}⟨v, u'⟩` for every `v` in the form domain. -/
def IsHResolvent (μ : Measure (TorusField L)) (mass g R : ℝ) (u' u : TorusField L → TorusSite L → ℂ)
    (Gu : TorusSite L → TorusField L → TorusSite L → ℂ) : Prop :=
  0 < R ∧ (∀ y, MemLp (fun φ => u' φ y) 2 μ) ∧ HVecDomain μ u Gu ∧ ∀ v Gv, HVecDomain μ v Gv →
    hForm μ mass g v Gv u Gu + ((R ^ 2)⁻¹ : ℝ) * l2InnerField μ v u = ((R ^ 2)⁻¹ : ℝ) * l2InnerField μ v u'

/-- `u = 𝖭_R = 𝖯_R 1`, the corrector (line 5128). -/
def IsCorrector (μ : Measure (TorusField L)) (mass g R : ℝ) (u : TorusField L → TorusSite L → ℂ)
    (Gu : TorusSite L → TorusField L → TorusSite L → ℂ) : Prop :=
  IsHResolvent μ mass g R (fun _ _ => 1) u Gu

/-- `‖u‖_R² = ‖u‖² + R² Re⟨u, ℋu⟩` (line 5128). -/
def rNormSq (μ : Measure (TorusField L)) (mass g R : ℝ) (u : TorusField L → TorusSite L → ℂ)
    (Gu : TorusSite L → TorusField L → TorusSite L → ℂ) : ℝ :=
  (sqNormField μ u).toReal + R ^ 2 * (hForm μ mass g u Gu u Gu).re

/-- The Euclidean distance `d(U, U')` of two sets of sites of the torus (line 5137); `0` if one of them is empty. -/
def siteSetDist (U U' : Finset (TorusSite L)) : ℝ :=
  if h : (U ×ˢ U').Nonempty then (U ×ˢ U').inf' h fun xy => torusDist xy.1 xy.2 else 0

/-- `|∇h|² = ∑_{x∼y} |h(x) − h(y)|²` over the bonds `{x, x + e_k}` of the torus (line 5137). -/
def gradSqSites (h : TorusSite L → ℝ) : ℝ := ∑ x, ∑ k : Fin 4, (h (x + unitSite k) - h x) ^ 2

/-- `|h|² = ∑_x h(x)²`, the `ℓ²` norm squared of a function on the torus (line 5137). -/
def normSqSites (h : TorusSite L → ℝ) : ℝ := ∑ x, h x ^ 2

end Phi44
