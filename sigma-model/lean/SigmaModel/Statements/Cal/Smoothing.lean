module

public import SigmaModel.Statements.Cal.Cancel
public import SigmaModel.Statements.Cal.Pinned
public import SigmaModel.Statements.Compact.Geometry

/-!
# u.cal.cancel-local, u.cal.cancel-contract, P2:L4889–4961
The smoothing is a literal pinned residual average at the first step,
then an unpinned residual average of the cutoff remainder. Retractions,
alignment coefficients and derivative bounds are explicit witnesses.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal ContDiff RealInnerProductSpace
open Classical

namespace SigmaModel

open Compact Stiff Cal

noncomputable section

variable {s : Schedule} {hs : s.Valid} {D : Chain s hs}

structure Cal.SmoothTests (s : Schedule) (l : ℕ) where
  retraction : ∀ i : Fin (s.J+1), s.LevelSite true i → s.LevelSite true i → s.LevelSite true i
  f : TensorTests s l
  coeff : ∀ i : Fin (s.J+1), s.LevelSite true i → ℝ

def Cal.SmoothTests.remainder {l : ℕ} (S : SmoothTests s l) (i : Fin (s.J+1))
    (x : s.LevelSite true i) (V : Level s true i) : Tensor s.n l :=
  S.f i x V - S.coeff i x • harmonic l (V x : Amb s.n)

def Cal.SmoothTests.cutoff {l : ℕ} (S : SmoothTests s l) (hs : s.Valid)
    (χ : PassProfile 1 2) (i : Fin (s.J+1)) (x : s.LevelSite true i)
    (m : ℕ) (ε : ℝ) (V : Level s true i) : Tensor s.n l :=
  letI := s.levelNeZero hs true i
  S.coeff i x • harmonic l (V x : Amb s.n) +
    (∏ e ∈ (Finset.univ.filter fun e : Bond (s.sideAt true i) =>
      e.1 ∈ Compact.ball x m ∧ e.tip ∈ Compact.ball x m),
      χ.f (chord V e / ε)) • S.remainder i x V

/-- One directional norm on the whole tensor, including relative rotations.
P2:L4932–4956. There is no sum over tensor coordinates in this bound. -/
def Cal.SmoothTests.derivativeLe {l : ℕ} (S : SmoothTests s l) (hs : s.Valid)
    (i : Fin (s.J+1)) (x : s.LevelSite true i) (m : ℕ) (ε a : ℝ) : Prop :=
  letI := s.levelNeZero hs true i
  ∀ V, cancelGood i x m ε V →
    ∀ w : s.LevelSite true i → Amb s.n,
      (∀ z, inner ℝ (V z : Amb s.n) (w z) = 0 ∧ ‖w z‖ ≤ 1 + siteDist z x) →
      ‖fderiv ℝ (normalizedExtension (S.remainder i x)) (Bg.ambientConfig V) w‖ ≤ a

def Cal.SmoothTests.Geometry {l : ℕ} (S : SmoothTests s l)
    (i₀ i₁ : Fin (s.J+1)) (m : ℕ) : Prop :=
  ∀ i, i₀ ≤ i → i ≤ i₁ → ∀ x z,
    S.retraction i x z ∈ Compact.ball x m ∧
    (z ∈ Compact.ball x m → S.retraction i x z = z) ∧
    ∀ z', siteDist z z' = 1 → siteDist (S.retraction i x z) (S.retraction i x z') ≤ 1

def Cal.SmoothTests.Recursive {l : ℕ} (S : SmoothTests s l)
    (D : Chain s hs) (r : Rules) (χ : PassProfile 1 2)
    (mode : Option Bool) (child : ∀ i : Fin s.J, s.LevelSite true i.succ →
      s.LevelSite true i.castSucc)
    (i₀ i₁ : Fin (s.J+1)) (m : ℕ) (ε : ℝ) (F : TensorTests s l) : Prop :=
  ∀ i : Fin s.J, i₀ ≤ i.castSucc → i.succ ≤ i₁ →
    ∀ y V, cancelGood i.succ y m ε V →
    let V' := V ∘ S.retraction i.succ y
    let B := Compact.ball y (m/2)
    let μ := if i.castSucc = i₀ then
        pinned D r i B V' (fun x => (D.laws true).centres i V' x.val)
      else residual D r i V'
    let f := fun x => ∫ q,
      if i.castSucc = i₀ then
        if cancelGood i.castSucc x m (ε/3) q then
          F i.castSucc x (q ∘ S.retraction i.castSucc x)
        else 0
      else S.cutoff hs χ i.castSucc x m ε q ∂μ
    S.f i.succ y V =
      match mode with
      | none => f (child i y)
      | some false => average s hs true i.castSucc i.succ f y
      | some true => bumpAverage s hs true r.φ i.castSucc i.succ f y

def Cal.SmoothTests.Regular {l : ℕ} (S : SmoothTests s l) (hs : s.Valid)
    (mode : Option Bool) (i₀ i₁ : Fin (s.J+1)) (m : ℕ) (ε B : ℝ) : Prop :=
  ∀ i, i₀ < i → i ≤ i₁ → letI := s.levelNeZero hs true i
    ∀ x, Measurable (S.f i x) ∧ (∀ V, ‖S.f i x V‖ ≤ B) ∧
    (∀ V V', Set.EqOn V V' (Compact.ball x m) → S.f i x V = S.f i x V') ∧
    (∀ e : Sph s.n, S.f i x (fun _ => e) = S.coeff i x • harmonic l (e : Amb s.n)) ∧
    (mode.isSome = true → ∀ y, S.coeff i x = S.coeff i y) ∧
    (∀ V, cancelGood i x m ε V → ∀ g : Amb s.n ≃ₗᵢ[ℝ] Amb s.n,
      S.f i x (rotConfig g V) = Bg.tensorRot g (S.f i x V)) ∧
    (∃ U : Set (s.LevelSite true i → Amb s.n), IsOpen U ∧
      (∀ V, cancelGood i x m ε V → Bg.ambientConfig V ∈ U) ∧
      ContDiffOn ℝ 1 (normalizedExtension (S.f i x)) U)

/-- Localized smooth approximants with terminal derivative exponent independent
of lag and accuracy. P2:L4889–4928. The recursively defined maps use the
actual residual integrals and cutoff; the support and weak walls are guarded. -/
def CalCancelSmoothing.Stmt : Prop :=
  ForLargeRules fun r =>
    ∃ H₀ : ℝ, 1 ≤ H₀ ∧
    ∀ (l : ℕ) (B C c : ℝ) (P : ℕ), 0 < B → 0 < C → 0 < c →
    ∀ χ : PassProfile 1 2, ∃ a₀ : ℝ, 0 < a₀ ∧
    ∀ M Dlag : ℝ, 0 < M → 0 < Dlag →
    ∃ Dpatch C₁ b₀ : ℝ, 0 < Dpatch ∧ 0 < C₁ ∧ 1 ≤ b₀ ∧
    ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs), H₀ ≤ s.H →
    ∀ E : Reference D true, E.Valid r →
    ∀ (i₀ i₁ : Fin (s.J+1)), i₀ < i₁ →
    let b := D.b i₀.val
    let m := ⌈Dpatch*logScale b⌉₊
    let ε := b^(-(1/4 : ℝ))
    b₀ ≤ b → i₁.val-i₀.val ≤ ⌈Dlag*logScale b+logScale b^2⌉₊ →
    ∀ (mode : Option Bool)
      (child : ∀ i : Fin s.J, s.LevelSite true i.succ → s.LevelSite true i.castSucc)
      (F : TensorTests s l), TestPropagation r E mode child l i₀ i₁ F →
    TestBounds D r l i₀ i₁ B C c P F →
    ∃ S : SmoothTests s l,
      S.Geometry i₀ i₁ m ∧ S.Recursive D r χ mode child i₀ i₁ m ε F ∧
      S.Regular hs mode i₀ i₁ m ε B ∧
      (∀ i : Fin s.J, i.castSucc = i₀ → ∀ x,
        S.derivativeLe hs i.succ x m ε (C₁*b^a₀)) ∧
      ∀ i, i₀ < i → i ≤ i₁ → ∀ x V, V ∈ levelSupport D r.t true i →
        cancelGood i x m ε V →
        ‖S.f i x V-F i x V‖ ≤ C₁*(i.val-i₀.val : ℕ)*b^(-M)

/-- The rank-independent contraction of relative velocities and the small
common-rotation error. P2:L4930–4961. L is fixed before l and the error is
absorbed by increasing the stiffness threshold at fixed patch multiplier. -/
def CalCancelContraction.Stmt : Prop :=
  ForLargeRules fun r =>
    ∃ H₀ : ℝ, 1 ≤ H₀ ∧
    ∀ (l : ℕ) (B : ℝ), 0 < B → ∀ χ : PassProfile 1 2,
    ∃ K : ℝ, 0 < K ∧ ∀ Dpatch Dlag : ℝ, 0 < Dpatch → 0 < Dlag →
    ∃ C P b₀ : ℝ, 0 < C ∧ 0 < P ∧ 1 ≤ b₀ ∧
    ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs), H₀ ≤ s.H →
    ∀ E : Reference D true, E.Valid r →
    ∀ (i₀ i₁ : Fin (s.J+1)), i₀ < i₁ →
    let b := D.b i₀.val
    let m := ⌈Dpatch*logScale b⌉₊
    let ε := b^(-(1/4 : ℝ))
    b₀ ≤ b → i₁.val-i₀.val ≤ ⌈Dlag*logScale b+logScale b^2⌉₊ →
    ∀ (mode : Option Bool)
      (child : ∀ i : Fin s.J, s.LevelSite true i.succ → s.LevelSite true i.castSucc)
      (F : TensorTests s l), TestPropagation r E mode child l i₀ i₁ F →
    ∀ S : SmoothTests s l,
      S.Geometry i₀ i₁ m → S.Recursive D r χ mode child i₀ i₁ m ε F →
      S.Regular hs mode i₀ i₁ m ε B →
    ∀ i : Fin s.J, i₀ < i.castSucc → i.succ ≤ i₁ →
    ∀ y : s.LevelSite true i.succ,
    let A := if mode = none then {child i y} else (s.grid hs true i).block y
    ∀ a c₀ : ℝ, 0 ≤ a → 0 ≤ c₀ →
      (∀ x ∈ A, S.derivativeLe hs i.castSucc x m ε a ∧ |S.coeff i.castSucc x| ≤ c₀) →
      S.derivativeLe hs i.succ y m ε (a/2+K*c₀) ∧
      ∀ x ∈ A, |S.coeff i.succ y-S.coeff i.castSucc x| ≤
        C*(1+m)^P*b^(-(1/2 : ℝ))*(a+c₀)

/-- A remainder vanishing at alignment is small on the patch by radial
contraction. P2:L4934–4938. -/
def CalCancelRemainder.Stmt : Prop :=
  ∀ (s : Schedule) (hs : s.Valid) (l : ℕ) (S : SmoothTests s l)
    (i : Fin (s.J+1)) (x : s.LevelSite true i) (m : ℕ) (ε a : ℝ),
    0 < ε → 0 ≤ a → 100*m*ε ≤ 1 → 4*m < s.sideAt true i →
    (∀ e : Sph s.n, S.remainder i x (fun _ => e) = 0) →
    (∀ V V', Set.EqOn V V' (Compact.ball x m) →
      S.remainder i x V = S.remainder i x V') →
    (letI := s.levelNeZero hs true i
     ∃ U : Set (s.LevelSite true i → Amb s.n), IsOpen U ∧
       (∀ V, cancelGood i x m ε V → Bg.ambientConfig V ∈ U) ∧
       ContDiffOn ℝ 1 (normalizedExtension (S.remainder i x)) U) →
    S.derivativeLe hs i x m ε a →
    ∀ V, cancelGood i x m ε V → ‖S.remainder i x V‖ ≤ 12*m*ε*a

end
end SigmaModel

