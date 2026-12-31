module

public import SigmaModel.Defs.Stiff.Input
public import SigmaModel.Defs.Euclid.Parameters
public import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# p.grad.regular: coordinates of the coarse field and the Gaussian terms
P2:L2607–2623, L2708–2737. Two charts of the coarse field occur: ambient coordinates at an
arbitrary field, and the pole chart, in which the powers of b are counted.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ContDiff ENNReal

namespace SigmaModel.Stiff

open SigmaModel.Compact SigmaModel.Pred

noncomputable section

variable {g : Grid} {d : ℕ}

/-- A field of vectors from its real coordinates. -/
def coordField {X : Type} {n : ℕ} (θ : X × Fin n → ℝ) : X → Amb n :=
  fun x => WithLp.toLp 2 (fun k => θ (x, k))

def fieldCoord {X : Type} {n : ℕ} (V : Config X n) : X × Fin n → ℝ :=
  fun c => (V c.1 : Amb n) c.2

/-- The potential family in the ambient coordinates of the coarse field. -/
def ConditionalData.ambientFamily (D : ConditionalData g d) (V : Config g.Y (d+1))
    (E : Frame d g.X) (N : Option ℕ) (θ : g.Y × Fin (d+1) → ℝ)
    (z : EuclidCoords g.X d) : ℝ :=
  normalizedExtension (fun V' => D.family V E N V' z) (coordField θ)

/-- Labels and unit directions of a mixed list of coordinates, for `conditionalJet`. -/
def mixedLabels {g : Grid} {d : ℕ} (J : List (g.Y × Fin (d+1)))
    (C : List (EuclidCoord g.X d)) : List ((g.X ⊕ g.Y) × (Amb d × Amb (d+1))) :=
  J.map (fun k => (.inr k.1, (0, EuclideanSpace.single k.2 1))) ++
    C.map (fun c => (.inl c.1, (EuclideanSpace.single c.2 1, 0)))

/-- The constant field at the pole of `driftChart` and its frame. -/
def poleSpin (d : ℕ) : Sph (d+1) := ⟨EuclideanSpace.single 0 1, by simp⟩

def poleFrame (d : ℕ) (X : Type) : Frame d X :=
  fun _ u => WithLp.toLp 2 (Fin.cons 0 fun k => u k)

/-- The regular potential with the coarse field in the pole chart. P2:L2708–2712. -/
def ConditionalData.poleW (D : ConditionalData g d) (v : g.Y → Amb d)
    (z : EuclidCoords g.X d) : ℝ :=
  normalizedExtension
    (fun V' => D.family (fun _ => poleSpin d) (poleFrame d g.X) none V' z)
    (fun Y => driftChart (v Y))

/-- The part 𝓑 of `poleW` without the logarithms of the area, P2:L2708. -/
def ConditionalData.poleCore (D : ConditionalData g d) (v : g.Y → Amb d)
    (z : EuclidCoords g.X d) : ℝ :=
  D.poleW v z -
    (∑ x, Real.log (1 - ‖cutCoord D.trunc D.tests.τ (euclidSite z x)‖^2)) / (2*D.b)

/-- Homogeneous part of degree j in all variables. -/
def ConditionalData.coreTerm (D : ConditionalData g d) (j : ℕ) (v : g.Y → Amb d)
    (z : EuclidCoords g.X d) : ℝ :=
  iteratedFDeriv ℝ j (fun r : ℝ => D.poleCore (r • v) (r • z)) 0 (fun _ => 1) /
    (j.factorial : ℝ)

/-- S₂ and S₄ of P2:L2712–2714; the terms 𝓓₂, 𝓓₄ of the area are explicit. -/
def ConditionalData.actionTerms (D : ConditionalData g d) (v : g.Y → Amb d)
    (z : EuclidCoords g.X d) : ℝ × ℝ :=
  (D.coreTerm 4 v z - (∑ x, ‖euclidSite z x‖^2)/2,
    D.coreTerm 6 v z - (∑ x, ‖euclidSite z x‖^4)/4)

/-- Second order expansion in t of -log E exp(-t S₂ - t² S₄) for the Gaussian with
covariance C. P2:L2731–2735. -/
def gaussianTerms {ι : Type} [Fintype ι] [DecidableEq ι] (C : Matrix ι ι ℝ)
    (S : (ι → ℝ) → ℝ × ℝ) : ℝ × ℝ :=
  let μ := Bg.gaussianCoords 0 C
  let a := ∫ z, (S z).1 ∂μ
  (a, (∫ z, (S z).2 ∂μ) - (∫ z, ((S z).1 - a)^2 ∂μ)/2)

/-- The covariance (K+QᵀQ)⁻¹ on every component. -/
def ConditionalData.covariance (D : ConditionalData g d) :
    Matrix (EuclidCoord g.X d) (EuclidCoord g.X d) ℝ :=
  fun x y => if x.2 = y.2 then g.C D.φ D.incoming.K x.1 y.1 else 0

/-- The matrices (K+QᵀQ) and I-QP on every component. -/
def ConditionalData.stiffness (D : ConditionalData g d) :
    Matrix (EuclidCoord g.X d) (EuclidCoord g.X d) ℝ :=
  fun x y => if x.2 = y.2 then g.A D.φ D.incoming.K x.1 y.1 else 0

def ConditionalData.schurMatrix (D : ConditionalData g d) :
    Matrix (g.Y × Fin d) (g.Y × Fin d) ℝ :=
  fun x y => if x.2 = y.2 then GridSchur g D.φ D.incoming.K x.1 y.1 else 0

/-- The scaled potential S_g of P2:L2710, with g = b^(-1/2), in real coordinates. -/
def ConditionalData.scaledW (D : ConditionalData g d) (θ : g.Y × Fin d → ℝ)
    (y : EuclidCoords g.X d) : ℝ :=
  let s := (Real.sqrt D.b)⁻¹
  D.b * (D.poleW (s • coordField θ) (s • y) - D.poleW 0 0)

/-- Sum of the absolute values of the coefficients. -/
def coefficientSum {σ : Type} (P : MvPolynomial σ ℝ) : ℝ :=
  ∑ m ∈ P.support, |P.coeff m|

/-- A mixed derivative of a polynomial in parameters and coordinates, at parameter zero. -/
def polynomialJet {κ ι : Type} (P : MvPolynomial (κ ⊕ ι) ℝ) (J : List κ) (C : List ι) :
    MvPolynomial ι ℝ :=
  MvPolynomial.aeval (Sum.elim (fun _ => 0) MvPolynomial.X)
    ((J.map Sum.inl ++ C.map Sum.inr).foldr (fun i R => MvPolynomial.pderiv i R) P)

end
end SigmaModel.Stiff
