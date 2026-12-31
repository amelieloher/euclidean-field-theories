module

public import SigmaModel.Defs.FormCalc.Labels

/-!
# u.s1213.mixed, and the localisation lemma behind e.cost.ims and e.scr.ims

For the density `e^{-U}` on a finite product of spheres the energy `‖d_w V‖² + ‖δ_w V‖²` is a sum of
the energies of the single sites and of bounded blocks `w_x w_y ∂_x ∂_y U` between two sites
(paper, L4829, L5456–L5467; Bochner without the curvature term). For the Gibbs laws the
blocks are `-β` times the identity on every bond, so they have range one. A cutoff of the site
labels commutes with the diagonal part, and its error is a sum over the blocks (L4827–L4834,
L5735–L5748). Users: b.hodge, e.cost.ims, l.mob.score, e.scr.ims, l.scr.score, p.range.heat/i.

Everything holds for real and complex forms, in every positive degree, and for a density with an
additional weight `J`. The domain is the natural one, `Dom d_w ∩ Dom δ_w`.
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff InnerProductSpace

namespace SigmaModel.Bg

open FormCalc

/-- The mixed terms on smooth forms at two different sites. For the product area `δ_x` and `d_y`
anticommute; with the density, `δ_x d_y + d_y δ_x = ∑_{i,j} (∂_{yj} ∂_{xi} U) e*_{yj} ∧ ι_{xi}`. -/
def MixedSmooth.Stmt : Prop :=
  ∀ (𝕜 : Type) [RCLike 𝕜] (ι : Type) [Fintype ι] (n p : ℕ) (U : (ι → Amb n) → ℝ),
    ContDiff ℝ ∞ U → ∀ (a : Smooth 𝕜 ι n (p + 1)) (x y : ι), x ≠ y →
      let ν := expLaw U
      ⟪cls ν (a.ext (siteSpeed x)), cls ν (a.ext (siteSpeed y))⟫_𝕜 +
        ⟪cls ν (a.codiff U (siteSpeed y)), cls ν (a.codiff U (siteSpeed x))⟫_𝕜 =
      hessBlock U (cls ν a.val) y x

open Classical in
/-- u.s1213.mixed: a form in the joint domain is in the domain of every `d_x` and `δ_x`, the mixed
terms are the blocks, and the energy is the diagonal part plus the blocks. The passage from smooth
forms is `Bg.FormCore`: the blocks are bounded, so the diagonal energies of a joint approximation
are Cauchy. -/
def SiteSplit.Stmt : Prop :=
  ∀ (𝕜 : Type) [RCLike 𝕜] (ι : Type) [Fintype ι] (n p : ℕ), 2 ≤ n →
    ∀ U : (ι → Amb n) → ℝ, ContDiff ℝ ∞ U → ∀ w : ι → ℝ, (∀ x, w x ≠ 0) →
    let ν := expLaw U
    ∀ (V : FormSp 𝕜 ν (p + 1)) (f : FormSp 𝕜 ν p) (T : FormSp 𝕜 ν (p + 1 + 1)),
      GraphAdjoint (extGraph 𝕜 ν w p) V f → WithLp.toLp 2 (V, T) ∈ extGraph 𝕜 ν w (p + 1) →
      ∃ (fs : ι → FormSp 𝕜 ν p) (Ts : ι → FormSp 𝕜 ν (p + 1 + 1)),
        (∀ x, GraphAdjoint (extGraph 𝕜 ν (siteSpeed x) p) V (fs x) ∧
          WithLp.toLp 2 (V, Ts x) ∈ extGraph 𝕜 ν (siteSpeed x) (p + 1)) ∧
        f = ∑ x, (w x : 𝕜) • fs x ∧ T = ∑ x, (w x : 𝕜) • Ts x ∧
        (∀ x y, x ≠ y → ⟪Ts x, Ts y⟫_𝕜 + ⟪fs y, fs x⟫_𝕜 = hessBlock U V y x) ∧
        ‖f‖ ^ 2 + ‖T‖ ^ 2 = ∑ x, w x ^ 2 * (‖fs x‖ ^ 2 + ‖Ts x‖ ^ 2) +
          ∑ x, ∑ y, if x = y then 0 else w x * w y * RCLike.re (hessBlock U V x y)

/-- A symmetric real function of the site labels preserves the domains of `d_x` and `δ_x`, and
commutes with them up to the change of one label. In `d_x(Φ V)` a component with a label `x` is that
of `d_x V` times the value of `Φ` after one label `x` is removed. -/
def SiteCutoff.Stmt : Prop :=
  ∀ (𝕜 : Type) [RCLike 𝕜] (ι : Type) [Fintype ι] (n p : ℕ) (ν : Measure (Config ι n))
    [IsFiniteMeasure ν] (x : ι) (Φ : (Fin (p + 1) → ι) → ℝ),
    (∀ (σ : Equiv.Perm (Fin (p + 1))) (l : Fin (p + 1) → ι), Φ (l ∘ σ) = Φ l) →
    ∀ (V V' : FormSp 𝕜 ν (p + 1)) (f f' : FormSp 𝕜 ν p), IsLabelMul Φ V V' →
      IsLabelMul (fun l => Φ (Fin.cons x l)) f f' →
      (GraphAdjoint (extGraph 𝕜 ν (siteSpeed x) p) V f →
        GraphAdjoint (extGraph 𝕜 ν (siteSpeed x) p) V' f') ∧
      (WithLp.toLp 2 (f, V) ∈ extGraph 𝕜 ν (siteSpeed x) p →
        WithLp.toLp 2 (f', V') ∈ extGraph 𝕜 ν (siteSpeed x) p)

open Classical in
/-- The localisation lemma for an arbitrary smooth density: `Φ²` moved to one side of the energy.
The error has the factor `½ (Φ_{xz} - Φ_{yz})²` on the block between `x` and `y`, over ordered
pairs.
-/
def Localisation.Stmt : Prop :=
  ∀ (𝕜 : Type) [RCLike 𝕜] (ι : Type) [Fintype ι] (n p : ℕ), 2 ≤ n →
    ∀ U : (ι → Amb n) → ℝ, ContDiff ℝ ∞ U → ∀ w : ι → ℝ, (∀ x, w x ≠ 0) →
    ∀ Φ : (Fin (p + 1) → ι) → ℝ,
      (∀ (σ : Equiv.Perm (Fin (p + 1))) (l : Fin (p + 1) → ι), Φ (l ∘ σ) = Φ l) →
    let ν := expLaw U
    ∀ (V V₁ V₂ : FormSp 𝕜 ν (p + 1)) (f : FormSp 𝕜 ν p) (T : FormSp 𝕜 ν (p + 1 + 1)),
      GraphAdjoint (extGraph 𝕜 ν w p) V f → WithLp.toLp 2 (V, T) ∈ extGraph 𝕜 ν w (p + 1) →
      IsLabelMul Φ V V₁ → IsLabelMul (fun l => Φ l ^ 2) V V₂ →
      ∃ (f₁ f₂ : FormSp 𝕜 ν p) (T₁ T₂ : FormSp 𝕜 ν (p + 1 + 1)),
        GraphAdjoint (extGraph 𝕜 ν w p) V₁ f₁ ∧
        WithLp.toLp 2 (V₁, T₁) ∈ extGraph 𝕜 ν w (p + 1) ∧
        GraphAdjoint (extGraph 𝕜 ν w p) V₂ f₂ ∧
        WithLp.toLp 2 (V₂, T₂) ∈ extGraph 𝕜 ν w (p + 1) ∧
        RCLike.re ⟪f₂, f⟫_𝕜 + RCLike.re ⟪T₂, T⟫_𝕜 = ‖f₁‖ ^ 2 + ‖T₁‖ ^ 2 +
          (p + 1 : ℕ) / 2 * ∑ x, ∑ y, (if x = y then 0 else w x * w y) *
            ∫ q, ∑ i : Fin n, ∑ j : Fin n, ∑ I : Idx ι n p, cutoffDiff Φ x y (labels I) ^ 2 *
              fderiv ℝ (fderiv ℝ U) (ambient q) (frame q (x, i)) (frame q (y, j)) *
              RCLike.re ((starRingEnd 𝕜)
                ((V : Config ι n → Arr 𝕜 ι n (p + 1)) q (Fin.cons (x, i) I)) *
                (V : Config ι n → Arr 𝕜 ι n (p + 1)) q (Fin.cons (y, j) I)) ∂ν

/-- Form (L) of the localisation lemma, for the energy of a pair potential with an additional weight
`e^{-K}` on the spins of a set `P`, where the cutoff is constant on `P` in every label. The error is
that of the bonds. With `w_x = s_x/√β` it is `½ ∑_{x∼y} (Φ_{xz}-Φ_{yz})² s_x s_y ∫ V_{xz}·V_{yz}`
over ordered pairs of neighbours. -/
def LocalisationPair.Stmt : Prop :=
  ∀ (𝕜 : Type) [RCLike 𝕜] (ι : Type) [Fintype ι] (n p : ℕ), 2 ≤ n →
    ∀ (β : ℝ) (c : ι → ι → ℝ) (g : ι → Amb n) (K : (ι → Amb n) → ℝ) (P : Set ι),
      (∀ x y, c x y = c y x) → ContDiff ℝ ∞ K → (∀ u v, Set.EqOn u v P → K u = K v) →
    ∀ w : ι → ℝ, (∀ x, w x ≠ 0) → ∀ Φ : (Fin (p + 1) → ι) → ℝ,
      (∀ (σ : Equiv.Perm (Fin (p + 1))) (l : Fin (p + 1) → ι), Φ (l ∘ σ) = Φ l) →
      (∀ x ∈ P, ∀ y ∈ P, ∀ l : Fin p → ι, cutoffDiff Φ x y l = 0) →
    let ν := expLaw (fun u => pairPotential β c g u + K u)
    ∀ (V V₁ V₂ : FormSp 𝕜 ν (p + 1)) (f : FormSp 𝕜 ν p) (T : FormSp 𝕜 ν (p + 1 + 1)),
      GraphAdjoint (extGraph 𝕜 ν w p) V f → WithLp.toLp 2 (V, T) ∈ extGraph 𝕜 ν w (p + 1) →
      IsLabelMul Φ V V₁ → IsLabelMul (fun l => Φ l ^ 2) V V₂ →
      ∃ (f₁ f₂ : FormSp 𝕜 ν p) (T₁ T₂ : FormSp 𝕜 ν (p + 1 + 1)),
        GraphAdjoint (extGraph 𝕜 ν w p) V₁ f₁ ∧
        WithLp.toLp 2 (V₁, T₁) ∈ extGraph 𝕜 ν w (p + 1) ∧
        GraphAdjoint (extGraph 𝕜 ν w p) V₂ f₂ ∧
        WithLp.toLp 2 (V₂, T₂) ∈ extGraph 𝕜 ν w (p + 1) ∧
        RCLike.re ⟪f₂, f⟫_𝕜 + RCLike.re ⟪T₂, T⟫_𝕜 =
          ‖f₁‖ ^ 2 + ‖T₁‖ ^ 2 - cutoffError β c w Φ V

end SigmaModel.Bg
