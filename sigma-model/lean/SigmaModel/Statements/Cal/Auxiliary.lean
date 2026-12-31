module

public import SigmaModel.Statements.Cal.Sampling
public import SigmaModel.Statements.Entropy.Harmonic
public import SigmaModel.Defs.Euclid.Basic

/-!
# u.cal.fill-extension, b.harmonic-trace, u.cal.average
P2:L4596–4602,L5048–5058,L5139–5149. The box extension is also used by
the terminal gap argument at P2:L6209.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal RealInnerProductSpace

namespace SigmaModel

noncomputable section

abbrev Cal.Rect (m : ℕ) (a : Fin m → ℕ) := (i : Fin m) → Fin (a i+1)

def Cal.rectBoundary {m : ℕ} (a : Fin m → ℕ) : Finset (Cal.Rect m a) :=
  Finset.univ.filter fun x => ∃ i, (x i).val = 0 ∨ (x i).val = a i

def Cal.rectDist {m : ℕ} {a : Fin m → ℕ} (x y : Cal.Rect m a) : ℕ :=
  ∑ i, (((x i).val-(y i).val)+((y i).val-(x i).val))

/-- Sphere-valued filling for a two- or three-dimensional box.
The dimension restriction is essential at n=3. P2:L4596–4602,L6209. -/
def CalFillExtension.Stmt : Prop :=
  ∀ n m : ℕ, 3 ≤ n → (m = 2 ∨ m = 3) → m < n →
    ∀ D : ℝ, 0 < D → ∃ C : ℝ, 0 < C ∧ ∃ K₀ : ℕ, 2 ≤ K₀ ∧
    ∀ K ≥ K₀, ∀ a : Fin m → ℕ, (∀ i, K ≤ a i ∧ a i ≤ 12*K) →
    ∀ v : Config (Cal.rectBoundary a) n,
      (∀ x y : Cal.rectBoundary a, Cal.rectDist x.val y.val = 1 →
        ‖(v x : Amb n) - (v y : Amb n)‖ ≤ D/K) →
    ∃ q : Config (Cal.Rect m a) n,
      (∀ x : Cal.rectBoundary a, q x.val = v x) ∧
      ∀ x y, ‖(q x : Amb n)-(q y : Amb n)‖ ≤ C/K*Cal.rectDist x y

/-- Continuous filling with a jointly Borel dependence on boundary spins.
Coordinates are rescaled to the unit box. In dimension three this supplies
the time path and its speed in P2:L6209–6211; the choice is made before
sampling the endpoint configurations. P2:L4596–4602. -/
def CalFillContinuous.Stmt : Prop :=
  ∀ n m : ℕ, 3 ≤ n → (m = 2 ∨ m = 3) → m < n →
    ∀ D : ℝ, 0 < D → ∃ C : ℝ, 0 < C ∧ ∃ K₀ : ℕ, 2 ≤ K₀ ∧
    ∀ K ≥ K₀, ∀ a : Fin m → ℕ, (∀ i, K ≤ a i ∧ a i ≤ 12*K) →
    ∃ F : Config (Cal.rectBoundary a) n × (Fin m → ℝ) → Sph n,
      Measurable F ∧
      ∀ v : Config (Cal.rectBoundary a) n,
        (∀ x y : Cal.rectBoundary a, Cal.rectDist x.val y.val = 1 →
          ‖(v x : Amb n) - (v y : Amb n)‖ ≤ D/K) →
      (∀ x : Cal.rectBoundary a, F (v,fun i => ((x.val i).val : ℝ)/a i) = v x) ∧
      ∀ x y : Fin m → ℝ, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 →
        ‖(F (v,x) : Amb n)-(F (v,y) : Amb n)‖ ≤ C*‖x-y‖

/-- Fischer decomposition in the normalized homogeneous P1 harmonic basis.
The bound is on linear forms on the entire tensor subspace.
P2:L5139–5149. -/
def CalHarmonicTrace.Stmt : Prop :=
  ∀ n d : ℕ, 3 ≤ n →
    ∀ (P : ∀ l, Bg.SpinTensor n l →L[ℝ] Bg.SpinTensor n l) (c : ℕ → ℝ),
    (∀ l, Bg.IsSpinHarmonic (P l) (c l)) →
    ∃ C : ℝ, 0 < C ∧
    ∀ f : MvPolynomial (Fin n) ℝ, f.IsHomogeneous d →
    ∃ B : ∀ s : Fin (d/2+1), Bg.SpinTensor n (d-2*s.val) →L[ℝ] ℝ,
      (∀ s, ‖B s‖ ≤ C*rotorCoeffNorm f) ∧
      ∀ z : Amb n, MvPolynomial.eval (fun i => z i) f =
        ∑ s : Fin (d/2+1), ‖z‖^(2*s.val) *
          B s (Bg.spinHarmonic (P (d-2*s.val)) (c (d-2*s.val)) z)

/-- Weighted covariance summation and interpolation with sitewise moments.
The vectors already have their conditional means subtracted.
P2:L5048–5058,L5120–5124. -/
def CalWeightedAverage.Stmt : Prop :=
  ∀ c : ℝ, 0 < c → ∃ C : ℝ, 0 < C ∧
    ∀ R : ℕ, 3 ≤ R → ∀ [NeZero R], ∀ n : ℕ,
    ∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ],
    ∀ p : ℝ≥0, 2 ≤ p → ∀ (B M : ℝ), 0 ≤ B → 0 ≤ M →
    ∀ (Z : Ω → Site R R → Amb n),
      (∀ x, MemLp (fun ω => Z ω x) (2*p : ℝ≥0∞) μ ∧
        euclidLp μ (2*p) (fun ω => Z ω x) ≤ M) →
      (∀ x y, |∫ ω, inner ℝ (Z ω x) (Z ω y) ∂μ| ≤
        B*Real.exp (-c*siteDist x y)) →
    ∀ π : Site R R → ℝ, (∀ x, 0 ≤ π x) → (∑ x, π x) = 1 →
      let f := fun ω => ∑ x, π x • Z ω x
      let a := (1 : ℝ)/((p : ℝ)-1)
      MemLp f (p : ℝ≥0∞) μ ∧ euclidLp μ p f ≤
        (Real.sqrt (C*B*∑ x, π x^2))^a * M^(1-a)

end
end SigmaModel
