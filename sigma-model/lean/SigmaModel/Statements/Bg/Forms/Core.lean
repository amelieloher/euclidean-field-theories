module

public import SigmaModel.Defs.FormCalc.Labels
public import SigmaModel.Statements.Bg.Sphere.RotationGroup

/-!
# b.form-core

Smooth forms are dense in `Dom d_w ∩ Dom δ_w` for the graph norm of both operators, in every degree
and for all site speeds (one density lemma; paper, L228–L238, L4827–L4834, L5735).
Users: b.hodge, u.s1213.mixed, e.cost.ims, l.mob.score.

The proof averages over independent rotations of the sites. The average commutes with every `d_x`
and with every `δ_x` for the product area. The density `e^{-U}` changes `δ_w` by the bounded map
`V ↦ ∑_b w_b (∂_b U) V_b`. No elliptic regularity occurs.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ContDiff InnerProductSpace Topology Matrix.Norms.Elementwise

namespace SigmaModel.Bg

open FormCalc

/-- Rotations act on forms by isometries which commute with `d_w` and `δ_w` for the product area.
On a smooth ambient form the action is Mathlib's pullback by a constant linear map. -/
def FormPullback.Stmt : Prop :=
  ∀ (𝕜 : Type) [RCLike 𝕜] (ι : Type) [Fintype ι] (n : ℕ)
    (g : ι → Matrix.specialOrthogonalGroup (Fin n) ℝ) (act : Config ι n → Config ι n),
    (∀ q x, (act q x : Amb n) = Matrix.toEuclideanLin (g x).1 (q x : Amb n)) →
    let ν := expLaw (n := n) (fun _ : ι → Amb n => 0)
    ∃ L : ∀ p, FormSp 𝕜 ν p ≃ₗᵢ[𝕜] FormSp 𝕜 ν p,
      (∀ p V, (L p V : Config ι n → Arr 𝕜 ι n p) =ᵐ[ν]
        fun q => pullArr (fun x => (g x).1) ((V : Config ι n → Arr 𝕜 ι n p) (act q))) ∧
      ∀ (p : ℕ) (w : ι → ℝ) (V : FormSp 𝕜 ν p) (T : FormSp 𝕜 ν (p + 1)),
        (WithLp.toLp 2 (V, T) ∈ extGraph 𝕜 ν w p →
          WithLp.toLp 2 (L p V, L (p + 1) T) ∈ extGraph 𝕜 ν w p) ∧
        (GraphAdjoint (extGraph 𝕜 ν w p) T V →
          GraphAdjoint (extGraph 𝕜 ν w p) (L (p + 1) T) (L p V))

/-- The average of a square integrable form against a smooth function on the rotation group is a
smooth form. For the local section of `Bg.RotationGroupSection`, `S(q) e = q`, change variables by
`h = g S(q)`: then `g q = h e`, the kernel is evaluated at `h S(q)⁻¹`, and the pullback by `S(q)⁻¹`
is a smooth finite-dimensional factor. The integrand is integrable for every
`q`, because `g ↦ g q` maps Haar measure to the uniform measure. -/
def FormAverageSmooth.Stmt : Prop :=
  ∀ (𝕜 : Type) [RCLike 𝕜] (ι : Type) [Fintype ι] (n p : ℕ), 2 ≤ n →
    let G := Matrix.specialOrthogonalGroup (Fin n) ℝ
    letI : MeasurableSpace G := borel G
    ∀ (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
      (act : (ι → G) → Config ι n → Config ι n),
      (∀ g q x, (act g q x : Amb n) = Matrix.toEuclideanLin (g x).1 (q x : Amb n)) →
      ∀ ρ : Matrix (Fin n) (Fin n) ℝ → ℝ, ContDiff ℝ ∞ ρ →
      let ν := expLaw (n := n) (fun _ : ι → Amb n => 0)
      ∀ V : FormSp 𝕜 ν p,
        let v := fun (q : Config ι n) (g : ι → G) => ((∏ x, ρ (g x).1 : ℝ) : 𝕜) •
          pullArr (fun x => (g x).1) ((V : Config ι n → Arr 𝕜 ι n p) (act g q))
        (∀ q, Integrable (v q) (Measure.pi fun _ : ι => μ)) ∧
        ∃ a : Smooth 𝕜 ι n p, ∀ q, arr (a.val q) = ∫ g, v q g ∂Measure.pi (fun _ : ι => μ)

/-- Smoothing operators in the law `e^{-U}`: they map to smooth forms, converge strongly to the
identity, commute with every `d_w`, and commute with every `δ_w` up to an error which tends to zero.
They are averages with the cutoffs of `Bg.RotationGroup` of support `1/k`. -/
def FormSmoothing.Stmt : Prop :=
  ∀ (𝕜 : Type) [RCLike 𝕜] (ι : Type) [Fintype ι] (n : ℕ), 2 ≤ n →
    ∀ U : (ι → Amb n) → ℝ, ContDiff ℝ ∞ U → let ν := expLaw U
    ∃ M : ∀ p, ℕ → FormSp 𝕜 ν p →L[𝕜] FormSp 𝕜 ν p,
      (∀ p k V, ∃ a : Smooth 𝕜 ι n p, M p k V = cls ν a.val) ∧
      (∀ p V, Tendsto (fun k => M p k V) atTop (𝓝 V)) ∧
      ∀ (p : ℕ) (w : ι → ℝ) (V : FormSp 𝕜 ν p) (T : FormSp 𝕜 ν (p + 1)),
        (WithLp.toLp 2 (V, T) ∈ extGraph 𝕜 ν w p →
          ∀ k, WithLp.toLp 2 (M p k V, M (p + 1) k T) ∈ extGraph 𝕜 ν w p) ∧
        (GraphAdjoint (extGraph 𝕜 ν w p) T V → ∃ f : ℕ → FormSp 𝕜 ν p,
          (∀ k, GraphAdjoint (extGraph 𝕜 ν w p) (M (p + 1) k T) (f k)) ∧
          Tendsto f atTop (𝓝 V))

/-- b.form-core: smooth forms are a joint core of `d_w` and `δ_w` in every positive degree. -/
def FormCore.Stmt : Prop :=
  ∀ (𝕜 : Type) [RCLike 𝕜] (ι : Type) [Fintype ι] (n p : ℕ), 2 ≤ n →
    ∀ U : (ι → Amb n) → ℝ, ContDiff ℝ ∞ U → let ν := expLaw U
    ∀ (w : ι → ℝ) (V : FormSp 𝕜 ν (p + 1)) (f : FormSp 𝕜 ν p) (T : FormSp 𝕜 ν (p + 1 + 1)),
      GraphAdjoint (extGraph 𝕜 ν w p) V f →
      WithLp.toLp 2 (V, T) ∈ extGraph 𝕜 ν w (p + 1) →
      ∀ ε > 0, ∃ a : Smooth 𝕜 ι n (p + 1), ‖V - cls ν a.val‖ < ε ∧
        ‖f - cls ν (a.codiff U w)‖ < ε ∧ ‖T - cls ν (a.ext w)‖ < ε

/-- Smooth forms are a core of `δ_w d_w`; in degree zero this is the generator `ℒ` (L217–L226). -/
def GeneratorCore.Stmt : Prop :=
  ∀ (𝕜 : Type) [RCLike 𝕜] (ι : Type) [Fintype ι] (n p : ℕ), 2 ≤ n →
    ∀ U : (ι → Amb n) → ℝ, ContDiff ℝ ∞ U → let ν := expLaw U
    ∀ (w : ι → ℝ) (V h : FormSp 𝕜 ν p) (T : FormSp 𝕜 ν (p + 1)),
      WithLp.toLp 2 (V, T) ∈ extGraph 𝕜 ν w p → GraphAdjoint (extGraph 𝕜 ν w p) T h →
      ∀ ε > 0, ∃ a : Smooth 𝕜 ι n p, ‖V - cls ν a.val‖ < ε ∧ ‖T - cls ν (a.ext w)‖ < ε ∧
        ‖h - cls ν ((a.d w).codiff U w)‖ < ε

end SigmaModel.Bg
