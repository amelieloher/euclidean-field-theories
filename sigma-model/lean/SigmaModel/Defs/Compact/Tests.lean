module

public import SigmaModel.Defs.Compact.Grid
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# x.cpt.penalty, x.cpt.noise, x.cpt.terminal (P2:L891–909, L1095–1103, L1463–1480)

Literal penalties and cutoff factors. The wall is represented by its smooth
exponential factor with zero extension at the outer cap.
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff

namespace SigmaModel.Compact

noncomputable section

def p : ℝ := 5 / 2

/-- Smooth decreasing pass profile, equal to one before a and zero from b. -/
structure PassProfile (a b : ℝ) where
  f : ℝ → ℝ
  smooth : ContDiff ℝ ∞ f
  anti : Antitone f
  one : ∀ t ≤ a, f t = 1
  zero : ∀ t ≥ b, f t = 0
  bounds : ∀ t, 0 ≤ f t ∧ f t ≤ 1

def growth (ψ : ℝ → ℝ) (u : ℝ) : ℝ :=
  Real.exp ((1 / 4) * ∫ v in (0 : ℝ)..u, ψ v / v)

def penalty (ψ : ℝ → ℝ) (s t : ℝ) : ℝ :=
  ∫ v in (0 : ℝ)..t ^ 2 / 2, growth ψ (v / s) - 1

/-- Fixed local parameters, chosen in the order P2:L984–986. `Tests.Valid` does not contain the
relation between `rcut`, `ε` and `T` of P2:L903; users assume it as `MoveTruncation`
(`Statements/Moves/Rules.lean`) or `Hist.CutoffGuards`, and `CompactTruncationChoice` shows that it
can be met. -/
structure Tests where
  penProfile : PassProfile 1 2
  h : ℝ
  kpen : ℝ
  ζ : ℝ
  τ : ℝ
  ν₀ : ℝ
  T : ℝ
  rate : ℝ
  σ : ℝ
  rcut : ℕ
  ε : ℝ
  mesh : ℕ
  δ : ℝ
  chordCut : PassProfile ε (2 * ε)
  cut : PassProfile 1 2
  noiseCut : PassProfile ν₀ (2 * ν₀)
  wall : ℝ → ℝ

def Tests.Valid (d : Tests) : Prop :=
  0 < d.h ∧ 0 < d.kpen ∧ 0 < d.ζ ∧ d.ζ ≤ 1 ∧
  0 < d.τ ∧ d.τ < 1 ∧ 0 < d.ν₀ ∧ 0 < d.T ∧ 0 < d.rate ∧ d.rate < 1 ∧
  0 < d.σ ∧ 0 < d.ε ∧ 0 < d.mesh ∧ 0 < d.δ ∧
  ContDiffOn ℝ ∞ d.wall (Set.Iio (2 * d.σ ^ 2)) ∧
  MonotoneOn d.wall (Set.Iio (2 * d.σ ^ 2)) ∧
  ConvexOn ℝ (Set.Iio (2 * d.σ ^ 2)) d.wall ∧
  (∀ u ≤ d.σ ^ 2 / 2, d.wall u = 0) ∧
  (∃ a < 2 * d.σ ^ 2, ∃ c₁ c₂ : ℝ, ∀ u ∈ Set.Ioo a (2 * d.σ ^ 2),
    d.wall u = (2 * d.σ ^ 2 - u)⁻¹ + c₁ * u + c₂)

def Tests.B (d : Tests) (s t : ℝ) : ℝ :=
  penalty (fun v => 1 - d.penProfile.f v) s t

def chord {n R : ℕ} (q : Config (Site R R) n) (e : Bond R) : ℝ :=
  ‖(q e.1 : Amb n) - (q e.tip : Amb n)‖

def chart {n R : ℕ} (τ : ℝ) : Set (Config (Site R R) n) :=
  {q | ∀ e, chord q e < τ}

def Tests.V {n R : ℕ} [NeZero R] (d : Tests) (q : Config (Site R R) n) : ℝ :=
  d.ζ * ∑ e : Bond R, d.B d.δ (chord q e)

def weightedEnergy {n R : ℕ} [NeZero R] (rate : ℝ)
    (q : Config (Site R R) n) (x : Site R R) : ℝ :=
  ∑ e : Bond R, Real.exp (-rate * bondDistance x e) * chord q e ^ p

def Ecut {n R : ℕ} [NeZero R] (rate : ℝ) (q : Config (Site R R) n) : ℝ :=
  ⨆ x, weightedEnergy rate q x

def Tests.Ezero {n R : ℕ} [NeZero R] (d : Tests)
    (q : Config (Site R R) n) (x : Site R R) : ℝ :=
  ∑ e : Bond R, if bondDistance x e ≤ d.rcut then
    Real.exp (-d.rate * bondDistance x e) * chord q e ^ p *
      (1 - d.chordCut.f (chord q e)) else 0

def Tests.χ {n R : ℕ} [NeZero R] (d : Tests)
    (q : Config (Site R R) n) (x : Site R R) : ℝ :=
  d.cut.f (d.Ezero q x / d.T)

def Tests.ξ (d : Tests) (r : ℝ) : ℝ :=
  if r ^ 2 / 2 < 2 * d.σ ^ 2 then Real.exp (-d.wall (r ^ 2 / 2)) else 0

def hat {n : ℕ} (v : Amb n) : Amb n := ‖v‖⁻¹ • v

def Grid.mean {n : ℕ} (g : Grid) (φ : ℝ → ℝ) (q : Config g.X n) (Y : g.Y) :
    Amb n := ∑ x : g.X, g.Q φ Y x • (q x : Amb n)

def Grid.noiseChord {n : ℕ} (g : Grid) (φ : ℝ → ℝ)
    (q : Config g.X n) (V : Config g.Y n) (Y : g.Y) : ℝ :=
  ‖(V Y : Amb n) - hat (g.mean φ q Y)‖

def Grid.Wzero {n : ℕ} (g : Grid) (φ : ℝ → ℝ)
    (q : Config g.X n) (V : Config g.Y n) : ℝ :=
  ∑ Y : g.Y, (g.noiseChord φ q V Y) ^ 2 / 2

def Grid.Nzero {n : ℕ} (g : Grid) (φ : ℝ → ℝ) (d : Tests)
    (q : Config g.X n) (V : Config g.Y n) : ℝ :=
  d.ζ * ∑ Y : g.Y, d.B (d.h * d.δ) (g.noiseChord φ q V Y)

def Grid.noiseWeight {n : ℕ} (g : Grid) (φ : ℝ → ℝ) (d : Tests) (b : ℝ)
    (q : Config g.X n) (V : Config g.Y n) : ℝ :=
  Real.exp (-b * (g.Wzero φ q V + g.Nzero φ d q V)) *
    ∏ Y : g.Y, d.noiseCut.f (g.noiseChord φ q V Y)

def Grid.noiseLaw {n : ℕ} (g : Grid) (φ : ℝ → ℝ) (d : Tests) (b : ℝ)
    (q : Config g.X n) : Measure (Config g.Y n) :=
  normalize ((productUnif g.Y n).withDensity
    fun V => ENNReal.ofReal (g.noiseWeight φ d b q V))

def residualChord {X : Type*} {n : ℕ} (q S : Config X n) (x : X) : ℝ :=
  ‖(q x : Amb n) - (S x : Amb n)‖

def Tests.Dres {X : Type*} [Fintype X] {n : ℕ} (d : Tests) (q S : Config X n) : ℝ :=
  d.ζ * ∑ x, d.B (d.kpen * d.δ) (residualChord q S x)

def terminalStart (mesh R y : ℕ) : ℕ :=
  mesh * y + if y = 0 then 0 else R % mesh

def terminalAxis (mesh R : ℕ) : Finset ℕ :=
  (Finset.range (R / mesh)).image (terminalStart mesh R)

def terminalVertices (mesh R : ℕ) : Finset (Site R R) :=
  ((terminalAxis mesh R) ×ˢ (terminalAxis mesh R)).image
    fun z => ((z.1 : ZMod R), (z.2 : ZMod R))

def terminalPass {R n : ℕ} (mesh : ℕ) (a₁ a₂ : ℝ) (cut : PassProfile 1 2)
    (q : Config (Site R R) n) (e : Bond R) : ℝ :=
  let y := if e.2 = 0 then e.1.2.val else e.1.1.val
  cut.f (mesh * chord q e / if y ∈ terminalAxis mesh R then a₁ else a₂)

abbrev InitialLabel (R : ℕ) := Bond R ⊕ Site R R

def Tests.initialPass {R n : ℕ} [NeZero R] (d : Tests) (b : ℝ)
    (q : Config (Site R R) n) : InitialLabel R → ℝ
  | .inl e => Real.exp (-b * d.ζ * d.B d.δ (chord q e))
  | .inr x => d.χ q x

def initialPatch {R : ℕ} [NeZero R] (d : Tests) : InitialLabel R → Finset (Site R R)
  | .inl e => {e.1, e.tip}
  | .inr x => ball x (d.rcut + 1)

end
end SigmaModel.Compact
