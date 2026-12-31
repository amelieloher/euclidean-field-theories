module

public import SigmaModel.Defs.FormCalc.Laws

/-!
# b.form-complex

The closed forms `d_w`, `δ_w` in every degree, on a finite product of spheres with a smooth positive
density (paper, L228–L241, L369–L379, L5735). Users: b.form-core, b.hodge, every lemma of
Sections 12–14 and the label calculus of Section 17.

`d_w d_w = 0` on smooth forms is proved in `Defs/FormCalc/Basic.lean` (`Smooth.val_d`,
`Smooth.ext_d`). All laws below are finite measures on a compact space, so smooth forms are square
integrable. `∑_b` over tangent vectors is a sum over the Parseval frames `Π_{q_x} e_i`; the
curvature terms of the frame vanish against tangential alternating arrays.
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff InnerProductSpace

namespace SigmaModel.Bg

open FormCalc

/-- Classes of fields: a square integrable field of forms has the class `cls ν W`, pairings are the
component pairings with the factor `1/p!`, and every class has a Borel representative which is a
form at every point. -/
def FieldClass.Stmt : Prop :=
  ∀ (𝕜 : Type) [RCLike 𝕜] (ι : Type) [Fintype ι] (n p : ℕ) (ν : Measure (Config ι n)),
    (∀ W : Config ι n → Idx ι n p → 𝕜, MemLp (fun q => arr (W q)) 2 ν →
      (∀ᵐ q ∂ν, arr (W q) ∈ fibre 𝕜 q p) → IsClass (cls ν W) W) ∧
    (∀ (V V' : FormSp 𝕜 ν p) (W W' : Config ι n → Idx ι n p → 𝕜), IsClass V W → IsClass V' W' →
      Integrable (fun q => ∑ I, (starRingEnd 𝕜) (W q I) * W' q I) ν ∧
      ⟪V, V'⟫_𝕜 = ((p.factorial : ℝ)⁻¹ : ℝ) * ∫ q, ∑ I, (starRingEnd 𝕜) (W q I) * W' q I ∂ν) ∧
    ∀ V : FormSp 𝕜 ν p, ∃ W : Config ι n → Idx ι n p → 𝕜, Measurable W ∧
      (∀ q, arr (W q) ∈ fibre 𝕜 q p) ∧ IsClass V W

/-- Restrictions of smooth ambient forms are forms at every point, are continuous, and give elements
of the graph. The components of `d_w a` are those of the ambient form `a.d w`, so the assertions on
them are instances of the first one. -/
def SmoothFormClass.Stmt : Prop :=
  ∀ (𝕜 : Type) [RCLike 𝕜] (ι : Type) [Fintype ι] (n p : ℕ) (a : Smooth 𝕜 ι n p) (w : ι → ℝ),
    (∀ q, arr (a.val q) ∈ fibre 𝕜 q p) ∧ Continuous a.val ∧
    ∀ (ν : Measure (Config ι n)) [IsFiniteMeasure ν],
      IsClass (cls ν a.val) a.val ∧ IsClass (cls ν (a.ext w)) (a.ext w) ∧
      WithLp.toLp 2 (cls ν a.val, cls ν (a.ext w)) ∈ extGraph 𝕜 ν w p

/-- A smooth ambient array which is a form at every configuration is the restriction of a smooth
ambient form: antisymmetrise the coordinate forms `dq_{I_0} ∧ … ∧ dq_{I_{p-1}}`. -/
def SmoothFormOfArray.Stmt : Prop :=
  ∀ (𝕜 : Type) [RCLike 𝕜] (ι : Type) [Fintype ι] (n p : ℕ) (C : Idx ι n p → (ι → Amb n) → 𝕜),
    (∀ I, ContDiff ℝ ∞ (C I)) →
    (∀ q : Config ι n, arr (fun I => C I (ambient q)) ∈ fibre 𝕜 q p) →
    ∃ a : Smooth 𝕜 ι n p, ∀ q I, a.val q I = C I (ambient q)

/-- `δ_w` on smooth forms for the density `e^{-U}`, by integration by parts at each site
(`Bg.RotationIBP`; `Π_q e_i = ∑_j q_j (q_j e_i - q_i e_j)` writes the frame by rotations). The
result is again a smooth form by `SmoothFormOfArray`. -/
def SmoothFormCodiff.Stmt : Prop :=
  ∀ (𝕜 : Type) [RCLike 𝕜] (ι : Type) [Fintype ι] (n p : ℕ) (U : (ι → Amb n) → ℝ),
    ContDiff ℝ ∞ U → ∀ (w : ι → ℝ) (a : Smooth 𝕜 ι n (p + 1)),
      (∃ b : Smooth 𝕜 ι n p, b.val = a.codiff U w) ∧
      Bg.GraphAdjoint (extGraph 𝕜 (expLaw U) w p) (cls (expLaw U) a.val)
        (cls (expLaw U) (a.codiff U w))

/-- Smooth forms are dense in the square integrable forms, for every finite measure. Polynomials are
dense in `L²` (`Bg.PolyDense`), and the pointwise projection to forms has polynomial coefficients.
-/
def SmoothFormDense.Stmt : Prop :=
  ∀ (𝕜 : Type) [RCLike 𝕜] (ι : Type) [Fintype ι] (n p : ℕ) (ν : Measure (Config ι n))
    [IsFiniteMeasure ν], Dense {V : FormSp 𝕜 ν p | ∃ a : Smooth 𝕜 ι n p, V = cls ν a.val}

/-- The exterior derivative of the restriction depends only on the restriction. By
`SmoothFormCodiff` the class of `a.ext w` is determined by that of `a.val`, and both sides are
continuous. A direct proof for degree one is `dval_congr` in the survey file s1213/Forms.lean. -/
def SmoothFormRestrict.Stmt : Prop :=
  ∀ (𝕜 : Type) [RCLike 𝕜] (ι : Type) [Fintype ι] (n p : ℕ) (w : ι → ℝ) (a b : Smooth 𝕜 ι n p),
    a.val = b.val → a.ext w = b.ext w

/-- `d_w` and `δ_w` are closed, densely defined operators. Single-valuedness is the density of the
smooth forms in the domain of the adjoint. -/
def ExtGraphClosed.Stmt : Prop :=
  ∀ (𝕜 : Type) [RCLike 𝕜] (ι : Type) [Fintype ι] (n p : ℕ) (U : (ι → Amb n) → ℝ),
    ContDiff ℝ ∞ U → ∀ w : ι → ℝ,
      (∀ T : FormSp 𝕜 (expLaw U) (p + 1),
        WithLp.toLp 2 ((0 : FormSp 𝕜 (expLaw U) p), T) ∈ extGraph 𝕜 (expLaw U) w p → T = 0) ∧
      Dense {V : FormSp 𝕜 (expLaw U) p | ∃ T, WithLp.toLp 2 (V, T) ∈ extGraph 𝕜 (expLaw U) w p} ∧
      Dense {T : FormSp 𝕜 (expLaw U) (p + 1) | ∃ V, GraphAdjoint (extGraph 𝕜 (expLaw U) w p) T V}

/-- `d_w d_w = 0` and `δ_w δ_w = 0` for the closed operators. -/
def ExtGraphComplex.Stmt : Prop :=
  ∀ (𝕜 : Type) [RCLike 𝕜] (ι : Type) [Fintype ι] (n p : ℕ) (ν : Measure (Config ι n))
    [IsFiniteMeasure ν] (w : ι → ℝ),
    (∀ V T, WithLp.toLp 2 (V, T) ∈ extGraph 𝕜 ν w p →
      WithLp.toLp 2 (T, 0) ∈ extGraph 𝕜 ν w (p + 1)) ∧
    ∀ T V, GraphAdjoint (extGraph 𝕜 ν w (p + 1)) T V → GraphAdjoint (extGraph 𝕜 ν w p) V 0

/-- Nonzero speeds are a change of the labels: with `C V = (∏_k w_{x_k}) V` one has `d_w C = C d`,
and `δ_w = C⁻¹ δ C`. This is `U^w_x = U_x / w_x` of L5735. -/
def ExtGraphSpeeds.Stmt : Prop :=
  ∀ (𝕜 : Type) [RCLike 𝕜] (ι : Type) [Fintype ι] (n p : ℕ) (ν : Measure (Config ι n))
    [IsFiniteMeasure ν] (w : ι → ℝ), (∀ x, w x ≠ 0) →
    ∀ (V V' : FormSp 𝕜 ν p) (T T' : FormSp 𝕜 ν (p + 1)),
      IsLabelMul (fun l => ∏ k, w (l k)) V V' → IsLabelMul (fun l => ∏ k, w (l k)) T T' →
      (WithLp.toLp 2 (V, T) ∈ extGraph 𝕜 ν (fun _ => 1) p ↔
        WithLp.toLp 2 (V', T') ∈ extGraph 𝕜 ν w p) ∧
      (GraphAdjoint (extGraph 𝕜 ν w p) T V ↔ GraphAdjoint (extGraph 𝕜 ν (fun _ => 1) p) T' V')

/-- Real and imaginary parts: the complex graph, its adjoint and the minimal pair are the
complexifications of the real ones. Used to pass from the real relations of the main statements to
the complex calculus of `Bg.Spectrum`, and for complex cutoffs (L5416–L5474). -/
def FormComplexify.Stmt : Prop :=
  ∀ (ι : Type) [Fintype ι] (n p : ℕ) (ν : Measure (Config ι n)) [IsFiniteMeasure ν],
    ∃ C : ∀ p, FormSp ℝ ν p × FormSp ℝ ν p → FormSp ℂ ν p, (∀ p, Function.Bijective (C p)) ∧
      (∀ p V, ∀ᵐ q ∂ν, ∀ I, (C p V : Config ι n → Arr ℂ ι n p) q I =
        ((V.1 : Config ι n → Arr ℝ ι n p) q I : ℂ) +
          Complex.I * ((V.2 : Config ι n → Arr ℝ ι n p) q I : ℂ)) ∧
      (∀ p V, ‖C p V‖ ^ 2 = ‖V.1‖ ^ 2 + ‖V.2‖ ^ 2) ∧
      ∀ (w : ι → ℝ) (V : FormSp ℝ ν p × FormSp ℝ ν p) (T : FormSp ℝ ν (p + 1) × FormSp ℝ ν (p + 1)),
        (WithLp.toLp 2 (C p V, C (p + 1) T) ∈ extGraph ℂ ν w p ↔
          WithLp.toLp 2 (V.1, T.1) ∈ extGraph ℝ ν w p ∧
          WithLp.toLp 2 (V.2, T.2) ∈ extGraph ℝ ν w p) ∧
        (GraphAdjoint (extGraph ℂ ν w p) (C (p + 1) T) (C p V) ↔
          GraphAdjoint (extGraph ℝ ν w p) T.1 V.1 ∧ GraphAdjoint (extGraph ℝ ν w p) T.2 V.2) ∧
        minPair (extGraph ℂ ν w p) (C p V) = WithLp.toLp 2
          (C p ((minPair (extGraph ℝ ν w p) V.1).fst, (minPair (extGraph ℝ ν w p) V.2).fst),
            C (p + 1) ((minPair (extGraph ℝ ν w p) V.1).snd, (minPair (extGraph ℝ ν w p) V.2).snd))

end SigmaModel.Bg
