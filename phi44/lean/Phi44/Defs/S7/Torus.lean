module

public import Phi44.Defs.Lattice
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Geometry and operators on the discrete torus (paper, Section 7.1)

The torus `Λ_m` at level `m` of the torus of side `L` has side `L/ℓ_m` (paper line 588). A level is given here by its side
`N`; the torus is `TorusSite N = (ℤ/Nℤ)⁴` (`Phi44.Defs.Lattice`). In the paper `L/ℓ_M` is even and `b` is odd, so every
side `N = L/ℓ_m` is even; conversely every even `N` is the side at level `m` of the torus of side `ℓ_m N` with `M = m`. The
statements therefore quantify over even sides.

* `cdist`, `torusDist`, `torusDist1`, `torusDistInf`: the circular distance of one coordinate, and the Euclidean `|x - y|`,
  graph `|x - y|_1` (line 588) and sup `|x - y|_∞` (line 280) distances on the torus: the minima over the lifts to `ℤ⁴`.
* `unitSite k = e_k`, `laplacian N = Δ` with `∇_kφ(x) = φ(x + e_k) - φ(x)`, `-Δ = ∇*∇` (line 79), `smoothing N = B = 1 + Δ/64`
  (line 592), `omegaSymbol` the symbol `ω` of `-Δ` (line 592).
* `scaleSite s y = s y`: the site `s y` of the torus of side `s N` (line 280: `T` averages over `|y - b x|_∞ < b/2`).
* `FormLE A B`: `A ≤ B` as quadratic forms, the order in which the paper compares symmetric matrices.
-/

@[expose] public section

open scoped Matrix

namespace Phi44

variable {N : ℕ}

/-- The circular distance `min(|a - b|, N - |a - b|)` of two residues mod `N`. -/
def cdist (a c : ZMod N) : ℕ := min (a - c).val (c - a).val

/-- The Euclidean distance `|x - y|` on the torus of side `N` (paper line 588): the least Euclidean distance of two lifts. -/
noncomputable def torusDist (x y : TorusSite N) : ℝ := Real.sqrt (∑ k, ((cdist (x k) (y k) : ℕ) : ℝ) ^ 2)

/-- The graph distance `|x - y|_1` on the torus (paper line 588). -/
def torusDist1 (x y : TorusSite N) : ℕ := ∑ k, cdist (x k) (y k)

/-- The sup distance `|x - y|_∞` on the torus (paper line 280). -/
def torusDistInf (x y : TorusSite N) : ℕ := Finset.univ.sup fun k => cdist (x k) (y k)

/-- The unit vector `e_k` of the torus. -/
def unitSite (k : Fin 4) : TorusSite N := Pi.single k 1

/-- The site `s y` of the torus of side `s N`, for a site `y` of the torus of side `N` (paper line 280: `b x`). -/
def scaleSite (s : ℕ) (y : TorusSite N) : TorusSite (s * N) := fun k => (((y k).val * s : ℕ) : ZMod (s * N))

variable (N) [NeZero N]

/-- The discrete Laplacian `Δ` on the torus of side `N`: `(Δf)(x) = ∑_k (f(x + e_k) + f(x - e_k) - 2 f(x))`, so that
`-Δ = ∇*∇` with `∇_k f(x) = f(x + e_k) - f(x)` (paper line 79). If `N ≤ 2` the two neighbours of a coordinate may
coincide; the entries then add up, as for the operator. -/
def laplacian : Matrix (TorusSite N) (TorusSite N) ℝ :=
  Matrix.of fun x y =>
    (∑ k, ((if y = x + unitSite k then (1 : ℝ) else 0) + (if y = x - unitSite k then 1 else 0))) -
      if y = x then 8 else 0

/-- The smoothing `B = 1 + Δ/64` (paper line 592). -/
noncomputable def smoothing : Matrix (TorusSite N) (TorusSite N) ℝ := 1 + (64 : ℝ)⁻¹ • laplacian N

/-- The gradient `∇_k φ(x) = φ(x + e_k) - φ(x)` (paper line 79). -/
def torusGrad (φ : TorusField N) (x : TorusSite N) (k : Fin 4) : ℝ := φ (x + unitSite k) - φ x

variable {N}

/-- The symbol `ω(p) = ∑_k 2(1 - cos p_k)` of `-Δ` (paper line 592). -/
noncomputable def omegaSymbol (p : Fin 4 → ℝ) : ℝ := ∑ k, 2 * (1 - Real.cos (p k))

/-- `A ≤ B` as quadratic forms: `⟨f, A f⟩ ≤ ⟨f, B f⟩` for every field `f`. For symmetric matrices this is the Loewner order,
the order in which the paper compares matrices (e.g. `c(-Δ + t) ≤ C_m⁻¹`, line 618). -/
def FormLE {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℝ) : Prop := ∀ f : ι → ℝ, f ⬝ᵥ (A *ᵥ f) ≤ f ⬝ᵥ (B *ᵥ f)

/-- A matrix on the torus is a convolution if it commutes with the translations. -/
def IsConvolution (S : Matrix (TorusSite N) (TorusSite N) ℝ) : Prop := ∀ a x y, S (x + a) (y + a) = S x y

/-- Sanity check of `laplacian`: it acts as `(Δf)(x) = ∑_k (f(x + e_k) + f(x - e_k) - 2 f(x))`. -/
theorem laplacian_mulVec_apply (f : TorusField N) (x : TorusSite N) :
    (laplacian N *ᵥ f) x = ∑ k, (f (x + unitSite k) + f (x - unitSite k) - 2 * f x) := by
  simp only [laplacian, Matrix.mulVec, dotProduct, Matrix.of_apply, sub_mul, add_mul, Finset.sum_sub_distrib,
    Finset.sum_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm (s := Finset.univ) (t := (Finset.univ : Finset (Fin 4))),
    Finset.sum_comm (s := Finset.univ) (t := (Finset.univ : Finset (Fin 4)))]
  simp [Finset.sum_ite_eq', Finset.sum_const]
  ring

end Phi44
