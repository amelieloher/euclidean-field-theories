module

public import SigmaModel.Statements.Bg.Oper.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# b.spec

u.model.semigroup and x.s1719.diffusion use the form resolvent, strong continuity and the
generator (L217–L226, L458–L462). b.sphere-heat identifies the free or Gibbs form semigroup
by the weak resolvent. b.one-step uses the right derivative at zero on the generator domain.
b.hodge uses the same calculus on the joint exterior-derivative and adjoint graph (L228–L241).
b.wave uses the bounded cosine and sine multipliers of the nonnegative form (L5975).
x.s1719.wave uses the first-order group of the closed gradient (L7400–L7407).
u.s1415.pairingid uses the multiplier limit at zero off the kernel (L6277–L6281, L6377).
p.range.heat/i and l.point.early use dissipation and the split-time derivative
(L7448–L7485, L7730–L7778). u.s1719.corr-limit uses Duhamel and contraction
(L7458–L7463, L7768–L7774). e.point.global uses the unit-energy dual norm (L7503–L7512).
l.point.heat uses both heat multipliers (L7709–L7722). t.point/iii uses monotonicity
of the autocorrelation (L7856–L7869). e.field.strong uses the shifted inverse
(L8155–L8163), and u.s1719.fdd the weak time derivative (L8170–L8207).

Apply to closed graphs obtained by closure of the gradient or the joint form derivative.
Single-valuedness follows from closability and density from the smooth local core
(L224, L246, L7400). Constants in the heat and energy bounds are universal.
A duality argument gives the projection/resolvent and continuous-calculus
part. The bounded Borel extension is applied to the bounded resolvent.
-/

@[expose] public section

open Filter MeasureTheory RCLike
open scoped InnerProductSpace Topology Interval NNReal

namespace SigmaModel.Bg

universe u v w


/-- Bounded measurable scalar multipliers on the nonnegative spectrum. -/
def Spectrum.IsSymbol (m : ℝ≥0 → ℂ) : Prop :=
  Measurable m ∧ ∃ C : ℝ, ∀ r, ‖m r‖ ≤ C

/-- Graph of the nonnegative generator of the form. -/
def Spectrum.IsGenerator {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (G : Submodule ℂ (WithLp 2 (E × F))) (f h : E) : Prop :=
  ∃ d : F, WithLp.toLp 2 (f, d) ∈ G ∧ GraphAdjoint G d h

/-- The heat symbol with nonnegative time. -/
noncomputable def Spectrum.heatSymbol (t : ℝ) (r : ℝ≥0) : ℂ :=
  Real.exp (-max t 0 * (r : ℝ))

/-- The form-resolvent symbol; tested for positive shift parameter. -/
noncomputable def Spectrum.resolventSymbol (s : ℝ) (r : ℝ≥0) : ℂ :=
  (1 + s * (r : ℝ))⁻¹

/-- The bounded Borel calculus, specified only on its bounded measurable inputs. -/
structure Spectrum.IsCalculus {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (P : (ℝ≥0 → ℂ) → (E →L[ℂ] E)) : Prop where
  one : P (fun _ => 1) = 1
  add : ∀ m n, Spectrum.IsSymbol m → Spectrum.IsSymbol n → P (fun r => m r + n r) = P m + P n
  smul : ∀ c : ℂ, ∀ m, Spectrum.IsSymbol m → P (fun r => c * m r) = c • P m
  mul : ∀ m n, Spectrum.IsSymbol m → Spectrum.IsSymbol n → P (fun r => m r * n r) = P m * P n
  star : ∀ m, Spectrum.IsSymbol m → P (fun r => star (m r)) = (P m).adjoint
  positive : ∀ m, Spectrum.IsSymbol m → (∀ r, 0 ≤ (m r).re ∧ (m r).im = 0) → (P m).IsPositive
  norm_le : ∀ m, Spectrum.IsSymbol m → ∀ C : ℝ, 0 ≤ C → (∀ r, ‖m r‖ ≤ C) → ‖P m‖ ≤ C
  strong_limit : ∀ (m : ℕ → ℝ≥0 → ℂ) (a : ℝ≥0 → ℂ) (C : ℝ),
    (∀ j, Spectrum.IsSymbol (m j)) → Spectrum.IsSymbol a → (∀ j r, ‖m j r‖ ≤ C) →
    (∀ r, Tendsto (fun j => m j r) atTop (𝓝 (a r))) →
    ∀ f, Tendsto (fun j => P (m j) f) atTop (𝓝 (P a f))

open Spectrum

/-- Closed, single-valued form graph with dense domain (L219–L224, L7400). -/
structure Spectrum.IsClosedGraph {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (G : Submodule ℂ (WithLp 2 (E × F))) : Prop where
  closed : IsClosed (G : Set (WithLp 2 (E × F)))
  single_valued : ∀ d : F, WithLp.toLp 2 ((0 : E), d) ∈ G → d = 0
  dense_domain : Dense {f : E | ∃ d : F, WithLp.toLp 2 (f, d) ∈ G}

/-- Common hypothesis for the form calculus results. The positive-shift symbol gives the first
component of the unique solution of the weak equation (L219–L224, L8155–L8163). -/
structure Spectrum.IsFormCalculus {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (G : Submodule ℂ (WithLp 2 (E × F)))
    (P : (ℝ≥0 → ℂ) → E →L[ℂ] E) : Prop where
  graph : IsClosedGraph G
  calculus : IsCalculus P
  resolvent : ∀ s : ℝ, 0 < s → ∀ f : E, ∃! u : WithLp 2 (E × F),
    SolvesGraphForm G s f u ∧ u.fst = P (resolventSymbol s) f

/-- Bounded heat operator associated to a supplied calculus. -/
noncomputable def Spectrum.heat {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (P : (ℝ≥0 → ℂ) → E →L[ℂ] E) (t : ℝ) : E →L[ℂ] E :=
  P (heatSymbol t)

/-- The unit interval carrying the bounded-resolvent spectrum. -/
abbrev Spectrum.ResolventInterval := Set.Icc (0 : ℝ) 1

/-- The zero endpoint of the bounded-resolvent spectrum. -/
def Spectrum.intervalZero : ResolventInterval := ⟨0, le_rfl, zero_le_one⟩

/-- Scalar spectral measures for an injective positive contraction, named by their continuous
integrals. The atom at zero vanishes, and the mass is the squared vector norm. -/
structure Spectrum.IsResolventMeasure {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (R : E →L[ℂ] E) (f : E)
    (ν : Measure ResolventInterval) : Prop where
  mass : ν Set.univ = ENNReal.ofReal (‖f‖ ^ 2)
  zero_atom : ν {intervalZero} = 0
  integral_continuous : ∀ h : ℝ → ℝ, ContinuousOn h (Set.Icc 0 1) →
    (∫ x, h x.val ∂ν) = re ⟪f, cfc h R f⟫_ℂ

/-- The unit resolvent is an injective positive contraction (L219–L224). -/
def SpectrumGraphResolvent.Stmt : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (F : Type v) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (G : Submodule ℂ (WithLp 2 (E × F))),
    IsClosedGraph G →
    ∃ R : E →L[ℂ] E, R.IsPositive ∧ ‖R‖ ≤ 1 ∧ Function.Injective R ∧
      ∀ f : E, ∃! u : WithLp 2 (E × F), SolvesGraphForm G 1 f u ∧ u.fst = R f

/-- Scalar measures from the bounded resolvent for u.model.semigroup (L219–L226). -/
def SpectrumResolventMeasure.Stmt : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (R : E →L[ℂ] E), R.IsPositive → ‖R‖ ≤ 1 → Function.Injective R →
    ∀ f : E, ∃! ν : Measure ResolventInterval, IsResolventMeasure R f ν

/-- Continuous approximations used to extend the calculus in b.spec (L219–L226).
The uniform bound is the supplied bound C of the symbol. -/
def SpectrumBoundedApproximation.Stmt : Prop :=
  ∀ (ν : Measure ResolventInterval) [IsFiniteMeasure ν]
    (m : ResolventInterval → ℂ) (C : ℝ), Measurable m → 0 ≤ C →
    (∀ x, ‖m x‖ ≤ C) →
    ∃ a : ℕ → C(ResolventInterval, ℂ), (∀ j x, ‖a j x‖ ≤ C) ∧
      Tendsto (fun j => ∫ x, ‖a j x - m x‖ ^ 2 ∂ν) atTop (𝓝 0)

/-- Polarised scalar integration used by the form calculus (L217–L226). -/
def SpectrumResolventPairing.Stmt : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (R : E →L[ℂ] E) (ν : E → Measure ResolventInterval),
    R.IsPositive → ‖R‖ ≤ 1 → (∀ f, IsResolventMeasure R f (ν f)) →
    ∃ B : (ResolventInterval → ℂ) → E → E → ℂ,
      ∀ m : ResolventInterval → ℂ, Measurable m → (∃ C : ℝ, ∀ x, ‖m x‖ ≤ C) →
      (∀ f, B m f f = ∫ x, m x ∂ν f) ∧
      (∀ f g k, B m (f + g) k = B m f k + B m g k ∧
        B m f (g + k) = B m f g + B m f k) ∧
      (∀ (a : ℂ) (f g : E), B m (a • f) g = star a * B m f g ∧
        B m f (a • g) = a * B m f g) ∧
      ∀ f g, ‖B m f g‖ ≤ ‖f‖ * Real.sqrt (∫ x, ‖m x‖ ^ 2 ∂ν g)

/-- Existence of the form-normalised Borel calculus for b.hodge, b.sphere-heat,
u.model.semigroup and e.field.strong (L219–L241, L8155–L8163). -/
def SpectrumCalculus.Stmt : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (F : Type v) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (G : Submodule ℂ (WithLp 2 (E × F))),
    IsClosedGraph G → ∃ P : (ℝ≥0 → ℂ) → E →L[ℂ] E, Spectrum.IsFormCalculus G P

/-- The resolvent at one determines the calculus on bounded symbols (L219–L226). -/
def SpectrumUniqueness.Stmt : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (F : Type v) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (G : Submodule ℂ (WithLp 2 (E × F)))
    (P : (ℝ≥0 → ℂ) → E →L[ℂ] E), Spectrum.IsFormCalculus G P →
    ∀ Q, IsCalculus Q → Q (resolventSymbol 1) = P (resolventSymbol 1) →
      ∀ m, IsSymbol m → Q m = P m

/-- A closed real subspace which is invariant under the pair of unit resolvents is invariant under every
bounded real multiplier. `K` is the graph of a unitary or antiunitary symmetry, or of the closed
gradient `D` between functions and one-forms: this gives `D m(L) = m(H) D` (L4741, L6059, L7468),
translation invariance (L7712) and real solutions for real data (L6377). -/
def SpectrumIntertwining.Stmt : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (E' : Type v) [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [CompleteSpace E']
    (P : (ℝ≥0 → ℂ) → E →L[ℂ] E) (P' : (ℝ≥0 → ℂ) → E' →L[ℂ] E'),
    IsCalculus P → IsCalculus P' →
    ∀ K : Submodule ℝ (WithLp 2 (E × E')), IsClosed (K : Set (WithLp 2 (E × E'))) →
    (∀ x y, WithLp.toLp 2 (x, y) ∈ K →
      WithLp.toLp 2 (P (resolventSymbol 1) x, P' (resolventSymbol 1) y) ∈ K) →
    ∀ m : ℝ≥0 → ℝ, Measurable m → (∃ C : ℝ, ∀ r, |m r| ≤ C) →
      ∀ x y, WithLp.toLp 2 (x, y) ∈ K →
        WithLp.toLp 2 (P (fun r => (m r : ℂ)) x, P' (fun r => (m r : ℂ)) y) ∈ K

/-- The calculus of an average of multipliers is the average of the calculus. For p.scr.decrease, where the
filter is an average of cosine waves (L6051–L6059), and p.range.heat/ii (L7486–L7491). -/
def SpectrumAverage.Stmt : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (P : (ℝ≥0 → ℂ) → E →L[ℂ] E), IsCalculus P →
    ∀ (S : Type w) [MeasurableSpace S] (ρ : Measure S) [SigmaFinite ρ] (m : S → ℝ≥0 → ℂ) (B : S → ℝ),
      Measurable (Function.uncurry m) → Integrable B ρ → (∀ s r, ‖m s r‖ ≤ B s) →
      IsSymbol (fun r => ∫ s, m s r ∂ρ) ∧
      ∀ f : E, Integrable (fun s => P (m s) f) ρ ∧
        P (fun r => ∫ s, m s r ∂ρ) f = ∫ s, P (m s) f ∂ρ

/-- Agreement with Mathlib's continuous calculus of the resolvent (L219–L226). -/
def SpectrumCfc.Stmt : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (F : Type v) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (G : Submodule ℂ (WithLp 2 (E × F)))
    (P : (ℝ≥0 → ℂ) → E →L[ℂ] E), Spectrum.IsFormCalculus G P →
    ∀ h : ℝ → ℝ, ContinuousOn h (Set.Icc 0 1) →
      P (fun r => (h ((1 + (r : ℝ))⁻¹) : ℂ)) = cfc h (P (resolventSymbol 1))

/-- The zero multiplier for u.s1415.pairingid (L6277–L6281, L6377). -/
def SpectrumKernelProjection.Stmt : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (F : Type v) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (G : Submodule ℂ (WithLp 2 (E × F)))
    (P : (ℝ≥0 → ℂ) → E →L[ℂ] E), Spectrum.IsFormCalculus G P →
    ∀ f : E,
      let v := P (fun r => if r = 0 then 1 else 0) f
      WithLp.toLp 2 (v, (0 : F)) ∈ G ∧
      ∀ w : E, WithLp.toLp 2 (w, (0 : F)) ∈ G → ⟪f - v, w⟫_ℂ = 0

/-- The unit-energy test norm for e.point.global (L7503–L7512). -/
def SpectrumDualNorm.Stmt : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (F : Type v) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (G : Submodule ℂ (WithLp 2 (E × F)))
    (P : (ℝ≥0 → ℂ) → E →L[ℂ] E), Spectrum.IsFormCalculus G P →
    ∀ (s : ℝ) (f : E), 0 < s →
      IsGreatest {a : ℝ | ∃ u ∈ G, ‖u.fst‖ ^ 2 + s * ‖u.snd‖ ^ 2 ≤ 1 ∧
        a = ‖⟪f, u.fst⟫_ℂ‖} ‖P (fun r => ((1 + s * (r : ℝ)).sqrt⁻¹ : ℝ)) f‖

/-- The form-norm bound on multipliers used by l.point.heat (L7709–L7722). -/
def SpectrumBessel.Stmt : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (F : Type v) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (G : Submodule ℂ (WithLp 2 (E × F)))
    (P : (ℝ≥0 → ℂ) → E →L[ℂ] E), Spectrum.IsFormCalculus G P →
    ∀ (f : E) (d : F), WithLp.toLp 2 (f, d) ∈ G →
      ∀ m, IsSymbol m → (∀ r, ‖m r‖ ^ 2 ≤ (r : ℝ)) → ‖P m f‖ ^ 2 ≤ ‖d‖ ^ 2

/-- The strongly continuous positive contraction semigroup for u.model.semigroup,
x.s1719.diffusion and t.point/iii (L217–L226, L458–L462, L7856–L7869). -/
def SpectrumHeatSemigroup.Stmt : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (F : Type v) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (G : Submodule ℂ (WithLp 2 (E × F)))
    (P : (ℝ≥0 → ℂ) → E →L[ℂ] E), Spectrum.IsFormCalculus G P →
    let H := heat P
    (∀ f, Continuous (fun t : ℝ => H t f)) ∧
    (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → H (s + t) = H s * H t) ∧
    (∀ t : ℝ, (H t).IsPositive ∧ ‖H t‖ ≤ 1) ∧
    (∀ f : E, Antitone (fun t : ℝ => re ⟪f, H t f⟫_ℂ))

/-- The right derivative on the generator domain for b.one-step and u.s1719.fdd
(L219–L226, L8170–L8207). -/
def SpectrumInitialDerivative.Stmt : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (F : Type v) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (G : Submodule ℂ (WithLp 2 (E × F)))
    (P : (ℝ≥0 → ℂ) → E →L[ℂ] E), Spectrum.IsFormCalculus G P →
    let H := heat P
    ∀ (f h : E), IsGenerator G f h →
      HasDerivWithinAt (fun t : ℝ => H t f) (-h) (Set.Ici 0) 0

/-- The universal smoothing bound for l.point.heat and p.range.heat/i
(L7448–L7485, L7709–L7722). -/
def SpectrumSmoothing.Stmt : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (F : Type v) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (G : Submodule ℂ (WithLp 2 (E × F)))
    (P : (ℝ≥0 → ℂ) → E →L[ℂ] E), Spectrum.IsFormCalculus G P →
    let H := heat P
    ∀ (t : ℝ) (f : E), 0 < t → ∃ d : F,
      WithLp.toLp 2 (H t f, d) ∈ G ∧
      t * ‖d‖ ^ 2 ≤ ‖f‖ ^ 2 ∧
      ‖d‖ ^ 2 = re ⟪f, P (fun r => (r : ℂ) * heatSymbol (2 * t) r) f⟫_ℂ ∧
      let h := P (fun r => (r : ℂ) * heatSymbol t r) f
      IsGenerator G (H t f) h ∧ HasDerivAt (fun s : ℝ => H s f) (-h) t

/-- Integrated dissipation for p.range.heat/i, with universal factor 1/2
(L7448–L7468). -/
def SpectrumEnergyIntegral.Stmt : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (F : Type v) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (G : Submodule ℂ (WithLp 2 (E × F)))
    (P : (ℝ≥0 → ℂ) → E →L[ℂ] E), Spectrum.IsFormCalculus G P →
    ∀ f : E,
      let energy := fun t : ℝ => re ⟪f, P (fun r => (r : ℂ) * heatSymbol (2 * t) r) f⟫_ℂ
      IntegrableOn energy (Set.Ioi 0) ∧ ∫ t in Set.Ioi 0, energy t ≤ ‖f‖ ^ 2 / 2

/-- The split-time gradient formula for l.point.early (L7730–L7778). -/
def SpectrumCorrelationDerivative.Stmt : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (F : Type v) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (G : Submodule ℂ (WithLp 2 (E × F)))
    (P : (ℝ≥0 → ℂ) → E →L[ℂ] E), Spectrum.IsFormCalculus G P →
    let H := heat P
    ∀ (t : ℝ) (f g : E) (df dg : F), 0 < t →
      WithLp.toLp 2 (H (t / 2) f, df) ∈ G → WithLp.toLp 2 (H (t / 2) g, dg) ∈ G →
      HasDerivAt (fun s : ℝ => ⟪f, H s g⟫_ℂ) (-⟪df, dg⟫_ℂ) t

/-- The inhomogeneous heat identity for u.s1719.corr-limit (L7458–L7463, L7768–L7774). -/
def SpectrumDuhamel.Stmt : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (F : Type v) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (G : Submodule ℂ (WithLp 2 (E × F)))
    (P : (ℝ≥0 → ℂ) → E →L[ℂ] E), Spectrum.IsFormCalculus G P →
    let H := heat P
    ∀ (t : ℝ) (u g : ℝ → E), 0 < t →
      ContinuousOn u (Set.Icc 0 t) → ContinuousOn g (Set.Icc 0 t) →
      (∀ s ∈ Set.Ioo 0 t, ∃ h : E, IsGenerator G (u s) h ∧
        HasDerivAt u (g s - h) s) →
      IntervalIntegrable (fun s => H (t - s) (g s)) MeasureTheory.volume 0 t ∧
      u t = H t (u 0) + ∫ s in 0..t, H (t - s) (g s)

/-- Closed self-adjoint block graph for the first-order wave at L7400–L7407. -/
def SpectrumWaveGraph.Stmt : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (F : Type v) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (G : Submodule ℂ (WithLp 2 (E × F))), IsClosedGraph G →
    let V := WithLp 2 (E × F)
    ∃ K : Submodule ℂ (WithLp 2 (V × V)), IsClosedGraph K ∧
      (∀ f z : E, ∀ a d : F,
        WithLp.toLp 2 (WithLp.toLp 2 (f, a), WithLp.toLp 2 (z, d)) ∈ K ↔
          WithLp.toLp 2 (f, d) ∈ G ∧ GraphAdjoint G a z) ∧
      ∀ f g : V, WithLp.toLp 2 (f, g) ∈ K ↔ GraphAdjoint K f g

/-- Bounded commuting regularisations of a self-adjoint graph (L7402–L7407). -/
def SpectrumWaveRegularization.Stmt : Prop :=
  ∀ (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (K : Submodule ℂ (WithLp 2 (V × V))), IsClosedGraph K →
    (∀ f g : V, WithLp.toLp 2 (f, g) ∈ K ↔ GraphAdjoint K f g) →
    ∃ B : ℕ → V →L[ℂ] V, (∀ j, IsSelfAdjoint (B j)) ∧ (∀ j k, Commute (B j) (B k)) ∧
      ∀ f g : V, WithLp.toLp 2 (f, g) ∈ K → Tendsto (fun j => B j f) atTop (𝓝 g)

/-- The bounded exponential group estimate used for the wave approximation (L7402–L7407).
The factor in the difference bound is the elapsed absolute time. -/
def SpectrumBoundedWave.Stmt : Prop :=
  ∀ (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (A B : V →L[ℂ] V), IsSelfAdjoint A → IsSelfAdjoint B → Commute A B →
    let U := fun (t : ℝ) (D : V →L[ℂ] V) =>
      NormedSpace.exp ((Complex.I * (t : ℂ)) • D)
    (∀ t, Isometry (U t A)) ∧
    (∀ s t, U (s + t) A = U s A * U t A) ∧
    (∀ t f, HasDerivAt (fun s => U s A f) (Complex.I • U t A (A f)) t) ∧
    ∀ t f, ‖U t A f - U t B f‖ ≤ |t| * ‖A f - B f‖

/-- Strong limit of the bounded groups and the derivative on the wave domain (L7402–L7407). -/
def SpectrumWaveApproximation.Stmt : Prop :=
  ∀ (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (K : Submodule ℂ (WithLp 2 (V × V))), IsClosedGraph K →
    ∀ (B : ℕ → V →L[ℂ] V), (∀ j, IsSelfAdjoint (B j)) →
      (∀ j k, Commute (B j) (B k)) →
      (∀ f g : V, WithLp.toLp 2 (f, g) ∈ K → Tendsto (fun j => B j f) atTop (𝓝 g)) →
      ∃ W : ℝ → V →L[ℂ] V,
        W 0 = 1 ∧ (∀ s t, W (s + t) = W s * W t) ∧ (∀ t, Isometry (W t)) ∧
        (∀ f, Continuous (fun t => W t f)) ∧
        ∀ f g : V, WithLp.toLp 2 (f, g) ∈ K →
          ∀ t, HasDerivAt (fun s => W s f) (Complex.I • W t g) t

/-- The first-order group used by x.s1719.wave (L7400–L7407). The form calculus
supplies the bounded wave multipliers used by b.wave (L5975). -/
def SpectrumWaveGroup.Stmt : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (F : Type v) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (G : Submodule ℂ (WithLp 2 (E × F))),
    IsClosedGraph G →
    ∃ W : ℝ → WithLp 2 (E × F) →L[ℂ] WithLp 2 (E × F),
      W 0 = 1 ∧ (∀ s t, W (s + t) = W s * W t) ∧ (∀ t, Isometry (W t)) ∧
      (∀ v, Continuous (fun t => W t v)) ∧
      (∀ (f z : E) (a d : F), WithLp.toLp 2 (f, d) ∈ G → GraphAdjoint G a z →
        ∀ t, HasDerivAt (fun s => W s (WithLp.toLp 2 (f, a)))
          (Complex.I • W t (WithLp.toLp 2 (z, d))) t)

end SigmaModel.Bg
