module

public import SigmaModel.Statements.Cal.Bonds
public import SigmaModel.Statements.Cal.Posterior
public import SigmaModel.Defs.Spin.Harmonic

/-!
# l.cal.cancel and its recurrences, P2:L4867–4972
The test functions are actual bounded equivariant tensors on supported
configurations. Propagation is through the actual reverse transition and
either one designated child, arithmetic averaging or bump averaging.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace SigmaModel

open Compact Stiff Cal

noncomputable section

abbrev Cal.TensorTests (s : Schedule) (l : ℕ) :=
  ∀ i : Fin (s.J+1), s.LevelSite true i → Level s true i → Tensor s.n l

/-- none follows one child; some false uses A; some true uses Q. -/
def Cal.TestPropagation {s : Schedule} {hs : s.Valid} {D : Chain s hs}
    (r : Rules) (E : Reference D true) (mode : Option Bool)
    (child : ∀ i : Fin s.J, s.LevelSite true i.succ → s.LevelSite true i.castSucc)
    (l : ℕ) (i₀ i₁ : Fin (s.J+1)) (F : TensorTests s l) : Prop :=
  (mode = none → ∀ i y, (s.grid hs true i).index (child i y) = y) ∧
  (mode.isSome = true → ∀ i, i₀ ≤ i → i ≤ i₁ → ∀ x a V,
    V ∈ levelSupport D r.t true i →
      F i (x+a) (fun z => V (z-a)) = F i x V) ∧
  ∀ i : Fin s.J, i₀ ≤ i.castSucc → i.succ ≤ i₁ →
    ∀ y V, V ∈ levelSupport D r.t true i.succ →
    let f := fun x => ∫ q, F i.castSucc x q ∂E.reverse.steps i V
    F i.succ y V =
      match mode with
      | none => f (child i y)
      | some false => average s hs true i.castSucc i.succ f y
      | some true => bumpAverage s hs true r.φ i.castSucc i.succ f y

def Cal.TestBounds {s : Schedule} {hs : s.Valid} (D : Chain s hs) (r : Rules)
    (l : ℕ) (i₀ i₁ : Fin (s.J+1)) (B C c : ℝ) (P : ℕ) (F : TensorTests s l) : Prop :=
  ∀ i : Fin (s.J+1), i₀ ≤ i → i ≤ i₁ → letI := s.levelNeZero hs true i
    ∀ x, Measurable (F i x) ∧
    (∀ V ∈ levelSupport D r.t true i,
      ‖F i x V‖ ≤ B ∧ F i x V ∈ symTraceless s.n l ∧
      ∀ g : Amb s.n ≃ₗᵢ[ℝ] Amb s.n, F i x (rotConfig g V) = Bg.tensorRot g (F i x V)) ∧
    ∀ V V', V ∈ levelSupport D r.t true i → V' ∈ levelSupport D r.t true i →
      ∀ radius : ℕ, Set.EqOn V V' (Compact.neighbourhood {x} radius) →
      ‖F i x V - F i x V'‖ ≤ C*(D.b i₀.val)^P*Real.exp (-c*radius)

/-- The deterministic two-way recurrence (P2:L4963–4971).
Index zero is the starting level; h-1 is the first smoothed test.
Constants depend on the rank through K, and the other coefficient is small. -/
def CalCancelRecur.Stmt : Prop :=
  ∀ K : ℝ, 0 ≤ K →
    ∃ δ₀ C : ℝ, 0 < δ₀ ∧ 0 < C ∧
    ∀ δ : ℝ, 0 ≤ δ → δ ≤ δ₀ → ∀ h : ℕ, 0 < h →
    ∀ (a c : ℕ → ℝ),
      (∀ i < h, 0 ≤ a i ∧ 0 ≤ c i) →
      (∀ i, i+1 < h → a i ≤ a (i+1)/2 + K*c (i+1)) →
      (∀ i, i+1 < h → c (i+1) ≤ c i + δ*(a (i+1)+c (i+1))) →
      ∀ i < h, (3/4 : ℝ)^i*(a i+c i) ≤
        C * (c 0 + (3/4 : ℝ)^(h-1)*a (h-1))

/-- Good configurations in a patch for the cancellation smoothing.
Only internal bonds are tested; all other spins are unrestricted. -/
def Cal.cancelGood {s : Schedule} (i : Fin (s.J+1)) (x : s.LevelSite true i)
    (m : ℕ) (ε : ℝ) (V : Level s true i) : Prop :=
  ∀ e : Bond (s.sideAt true i), e.1 ∈ Compact.ball x m → e.tip ∈ Compact.ball x m →
    chord V e ≤ 3*ε

/-- Analytic output of the localization and derivative-contraction steps.
The sequences are the derivative and alignment bounds of the smoothed
tests along the selected line or averaged descendants of the root.
P2:L4889–4961. The base exponent a₀ is chosen before the lag multiplier,
localization accuracy and patch radius. -/
def CalCancelAnalytic.Stmt : Prop :=
  ForLargeRules fun r =>
    ∃ H₀ : ℝ, 1 ≤ H₀ ∧
    ∀ (l : ℕ) (B C c : ℝ) (P : ℕ), 0 < B → 0 < C → 0 < c →
    ∃ a₀ K : ℝ, 0 < a₀ ∧ 0 < K ∧
    ∀ (M D₁ : ℝ), 0 < M → 0 < D₁ →
    ∃ (m₁ b₀ C₁ : ℝ), 0 < m₁ ∧ 1 ≤ b₀ ∧ 0 < C₁ ∧
    ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs), H₀ ≤ s.H →
    ∀ E : Reference D true, E.Valid r →
    ∀ (i₀ i₁ : Fin (s.J+1)), i₀ < i₁ →
    let b := D.b i₀.val
    let h := i₁.val-i₀.val
    b₀ ≤ b → h ≤ ⌈D₁*logScale b + logScale b^2⌉₊ →
    ∀ (mode : Option Bool)
      (child : ∀ i : Fin s.J, s.LevelSite true i.succ → s.LevelSite true i.castSucc)
      (F : TensorTests s l), TestPropagation r E mode child l i₀ i₁ F →
    TestBounds D r l i₀ i₁ B C c P F →
    (∀ y e, F i₁ y (fun _ => e) = 0) →
    ∀ y : s.LevelSite true i₁,
      ∃ (a c' : ℕ → ℝ),
        (∀ j < h, 0 ≤ a j ∧ 0 ≤ c' j) ∧
        c' 0 ≤ C₁*h*b^(-M) ∧ a (h-1) ≤ C₁*b^a₀ ∧
        (∀ j, j+1 < h → a j ≤ a (j+1)/2 + K*c' (j+1)) ∧
        (∀ j, j+1 < h → c' (j+1) ≤ c' j +
          C₁*(1+logScale b)^m₁*b^(-(1/2 : ℝ))*(a (j+1)+c' (j+1))) ∧
        ∀ V ∈ levelSupport D r.t true i₁,
          cancelGood i₁ y ⌈m₁*logScale b⌉₊ (b^(-(1/4 : ℝ))) V →
          ‖F i₁ y V‖ ≤
            c' 0 + C₁*(1+logScale b)*b^(-(1/4 : ℝ))*a 0 + C₁*h*b^(-M)

/-- The full cancellation estimate, P2:L4878–4884.
The short lag uses ceil(D log b), the long lag ceil(log²(2+b)).
All moment constants at the starting level are fixed before the accuracy. -/
def CalCancel.Stmt : Prop :=
  ForLargeRules fun r =>
    ∃ H₀ : ℝ, 1 ≤ H₀ ∧
    ∀ (Cp : ℝ≥0 → ℝ), (∀ p ≥ 1, 0 < Cp p) →
    ∀ (p : ℝ≥0), 1 ≤ p → ∀ (N : ℝ), 0 < N →
    ∀ (l : ℕ) (B C c : ℝ) (P : ℕ), 0 < B → 0 < C → 0 < c →
    ∃ Dmin : ℝ, 0 < Dmin ∧ ∀ Dlag ≥ Dmin,
    ∃ b₀ C₁ : ℝ, 1 ≤ b₀ ∧ 0 < C₁ ∧
    ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs), H₀ ≤ s.H →
    ∀ E : Reference D true, E.Valid r →
    ∀ (i₀ i₁ : Fin (s.J+1)), i₀ < i₁ →
    let b := D.b i₀.val
    b₀ ≤ b →
    (i₁.val-i₀.val = ⌈Dlag*Real.log b⌉₊ ∨ i₁.val-i₀.val = longLag b) →
    ∀ (mode : Option Bool)
      (child : ∀ i : Fin s.J, s.LevelSite true i.succ → s.LevelSite true i.castSucc)
      (F : TensorTests s l), TestPropagation r E mode child l i₀ i₁ F →
    TestBounds D r l i₀ i₁ B C c P F →
    (∀ y e, F i₁ y (fun _ => e) = 0) →
    ∀ ν : Measure (Level s true i₁), Supported ν (levelSupport D r.t true i₁) →
    let μ := E.restart i₁ ν
    (∀ q : ℝ≥0, 1 ≤ q → bondLp true i₁ hs μ q ≤ Cp q * spinNoise (D.b i₁.val)) →
    fieldLpLe μ p (fun z y => F i₁ y (z.v i₁)) (C₁*b^(-N))

end
end SigmaModel
