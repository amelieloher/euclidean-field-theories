module

public import SigmaModel.Defs.Spins
public import Mathlib.Analysis.Complex.Exponential

/-!
# b.sphere.moments

u.s1415.positivity and u.s1213.positive use coordinate parity and nonnegativity
(L5527, L6190, L6512). t.mass.graph/limit uses the complex free transform with an
imaginary first source (L6401–6406, L6493–6497). u.s1719.corr-positive uses
positive sums over pairings for symmetric traceless tensors (L7811).
-/

@[expose] public section

open MeasureTheory

namespace SigmaModel.Bg

noncomputable section

/-- The radial moment factor (prod_{j<k}(n+2j)). -/
def sphereMomentDenom (n k : ℕ) : ℝ :=
  ∏ j ∈ Finset.range k, ((n : ℝ) + 2 * (j : ℝ))

/-- Odd coordinate products vanish in odd degree. In even degree each pairing contributes
one when matched coordinates coincide. Repeated coordinates give the factor
((1/2)_k/(n/2)_k) for a single coordinate to power (2k).
All coordinate products are continuous on a compact sphere, hence integrable.
The hypothesis (n>0) is supplied by L198, and ensures mass one in degree zero. -/
def SphereMoments.Stmt : Prop :=
  ∀ (n : ℕ), 0 < n →
    (∀ (k : ℕ) (i : Fin (2 * k + 1) → Fin n),
      (∫ q : Sph n, ∏ j, (q : Amb n) (i j) ∂sphUnif n) = 0) ∧
    ∀ (k : ℕ) (i : Fin (2 * k) → Fin n),
      let pairings := (Finset.univ : Finset (Fin (2 * k) ≃ Fin (2 * k))).filter
        (fun σ : Fin (2 * k) ≃ Fin (2 * k) =>
          ∀ j, σ (σ j) = j ∧ σ j ≠ j ∧ i (σ j) = i j)
      (∫ q : Sph n, ∏ j, (q : Amb n) (i j) ∂sphUnif n) =
        (pairings.card : ℝ) / sphereMomentDenom n k

/-- Single-coordinate moment in L6493, with the rising-factorial ratio written
as a product of odd integers divided by the radial factor. For (k=0)
the ratio is one. The coordinate itself supplies nonempty dimension. -/
def SphereAxisMoments.Stmt : Prop :=
  ∀ (n : ℕ) (i : Fin n) (k : ℕ),
    (∫ q : Sph n, ((q : Amb n) i) ^ (2 * k) ∂sphUnif n) =
      (∏ j ∈ Finset.range k, (2 * (j : ℝ) + 1)) / sphereMomentDenom n k

/-- Independent sign flips kill any monomial with an odd multiplicity, even in even
total degree. With all multiplicities even its integral is nonnegative (L6190). -/
def SphereMonomialSigns.Stmt : Prop :=
  ∀ (n : ℕ) (a : Fin n → ℕ),
    let f := fun q : Sph n => ∏ i, (q : Amb n) i ^ a i
    Integrable f (sphUnif n) ∧
    ((∃ i, Odd (a i)) → (∫ q, f q ∂sphUnif n) = 0) ∧
    0 ≤ ∫ q, f q ∂sphUnif n

/-- Complex bilinear source, with its ordinary absolutely convergent series. Replacing
(z_0) by (i z_0) gives the signed quadratic form in L6403 and L6493.
The strictly positive dimension comes from L198. -/
def SphereFreeTransform.Stmt : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ z : Fin n → ℂ,
    let f := fun q : Sph n => Complex.exp (∑ i, z i * ((q : Amb n) i : ℂ))
    let c := fun k : ℕ =>
      (∑ i, z i ^ 2) ^ k / ((2 : ℂ) ^ k * (k.factorial : ℂ) * (sphereMomentDenom n k : ℂ))
    Integrable f (sphUnif n) ∧ Summable c ∧
      (∫ q, f q ∂sphUnif n) = ∑' k, c k

end

end SigmaModel.Bg
