module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import SigmaModel.Defs.FormCalc.Basic
public import SigmaModel.Statements.Bg.Oper.Basic

/-!
# b.hodge, x.s1415.speeds, x.s1415.pairenergy: minimal pairs, the Hodge graph, label energies

(Paper, L228–L241, L369–L379, L4725–L4749, L5735–L5740.)

* `minPair G U` is the orthogonal projection of `(U, 0)` onto a closed graph `G` of an operator `D`.
  Its components are `u = (1 + D*D)⁻¹ U` and `D u`. With `T = D u` one has `U = u + D* T`. So
  for `D = d_w` this is the pair `(Y, T)` of the minimum of `‖U - δ_w T‖² + ‖T‖²`, and
  `‖minPair G U‖² = ⟨U, (1 + D*D)⁻¹ U⟩` is the minimum. The penalty is in the speeds: the cost
  (e.cost) with penalty `β/h²` has speeds `h/√β` (L5735).
* `hodgeGraph 𝕜 ν w p` is the graph of `V ↦ (δ_w V, d_w V)` on `(p+1)`-forms. Its form is that of
  `ℋ_w = d_w δ_w + δ_w d_w`, on the domain `Dom δ_w ∩ Dom d_w` (e.hodge).
* `sitePair ν V x y` is the pairing of the components of `V` with label `x` with those with label
  `y`, and `siteEnergy ν V x` the part of `‖V‖²` with first label `x`.
-/

@[expose] public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel.FormCalc

section Abstract

variable {𝕜 : Type*} [RCLike 𝕜] {E E' F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup E'] [InnerProductSpace 𝕜 E']
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- The projection of `(U, 0)` onto a closed graph: the pair `(Y, T)` with `T = D Y` and
`U = Y + D* T`. -/
noncomputable def minPair (G : Submodule 𝕜 (WithLp 2 (E × F))) [G.HasOrthogonalProjection] (U : E) :
    WithLp 2 (E × F) :=
  G.starProjection (WithLp.toLp 2 (U, 0))

variable (𝕜) in
/-- The graph of `v ↦ (D₀* v, D₁ v)` for two operators `D₀ : E' → E` and `D₁ : E → F`. -/
def jointGraph (G₀ : Submodule 𝕜 (WithLp 2 (E' × E))) (G₁ : Submodule 𝕜 (WithLp 2 (E × F))) :
    Submodule 𝕜 (WithLp 2 (E × WithLp 2 (E' × F))) where
  carrier := {P | Bg.GraphAdjoint G₀ P.fst P.snd.fst ∧ WithLp.toLp 2 (P.fst, P.snd.snd) ∈ G₁}
  zero_mem' := ⟨fun w _ => by simp, G₁.zero_mem⟩
  add_mem' := by
    rintro P Q ⟨h1, h2⟩ ⟨h1', h2'⟩
    refine ⟨fun w hw => ?_, ?_⟩
    · simp only [WithLp.add_fst, WithLp.add_snd, inner_add_left, h1 w hw, h1' w hw]
    · exact G₁.add_mem h2 h2'
  smul_mem' := by
    rintro c P ⟨h1, h2⟩
    refine ⟨fun w hw => ?_, ?_⟩
    · simp only [WithLp.smul_fst, WithLp.smul_snd, inner_smul_left, h1 w hw]
    · exact G₁.smul_mem c h2

theorem isClosed_jointGraph (G₀ : Submodule 𝕜 (WithLp 2 (E' × E)))
    (G₁ : Submodule 𝕜 (WithLp 2 (E × F))) (h : IsClosed (G₁ : Set (WithLp 2 (E × F)))) :
    IsClosed (jointGraph 𝕜 G₀ G₁ : Set (WithLp 2 (E × WithLp 2 (E' × F)))) := by
  have h1 : IsClosed {P : WithLp 2 (E × WithLp 2 (E' × F)) |
      ∀ w ∈ G₀, ⟪P.snd.fst, w.fst⟫_𝕜 = ⟪P.fst, w.snd⟫_𝕜} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun w => isClosed_iInter fun _ => isClosed_eq (by fun_prop) (by fun_prop)
  have h2 : IsClosed {P : WithLp 2 (E × WithLp 2 (E' × F)) |
      WithLp.toLp 2 (P.fst, P.snd.snd) ∈ G₁} := h.preimage (by fun_prop)
  exact h1.inter h2

end Abstract

variable {ι : Type*} [Fintype ι] {n : ℕ}

/-- Pairs of a `p`-form and a `(p+2)`-form: the values of `(δ_w, d_w)` on `(p+1)`-forms. -/
abbrev PairSp (𝕜 : Type*) [RCLike 𝕜] (ν : Measure (Config ι n)) (p : ℕ) : Type _ :=
  WithLp 2 (FormSp 𝕜 ν p × FormSp 𝕜 ν (p + 1 + 1))

/-- The graph of `V ↦ (δ_w V, d_w V)` on forms of degree `p + 1`. -/
noncomputable def hodgeGraph (𝕜 : Type*) [RCLike 𝕜] (ν : Measure (Config ι n)) (w : ι → ℝ) (p : ℕ) :
    Submodule 𝕜 (WithLp 2 (FormSp 𝕜 ν (p + 1) × PairSp 𝕜 ν p)) :=
  jointGraph 𝕜 (extGraph 𝕜 ν w p) (extGraph 𝕜 ν w (p + 1))

instance (𝕜 : Type*) [RCLike 𝕜] (ν : Measure (Config ι n)) (w : ι → ℝ) (p : ℕ) :
    CompleteSpace (hodgeGraph 𝕜 ν w p) :=
  (isClosed_jointGraph _ _ (Submodule.isClosed_topologicalClosure _)).completeSpace_coe

variable {𝕜 : Type*} [RCLike 𝕜] {ν : Measure (Config ι n)} {p : ℕ}

/-- The site labels of a component. -/
def labels (I : Idx ι n p) : Fin p → ι := fun k => (I k).1

/-- `V' = Φ V` for a real function `Φ` of the site labels. -/
def IsLabelMul (Φ : (Fin p → ι) → ℝ) (V V' : FormSp 𝕜 ν p) : Prop :=
  ∀ᵐ q ∂ν, ∀ I : Idx ι n p,
    (V' : Config ι n → Arr 𝕜 ι n p) q I = (Φ (labels I) : 𝕜) * (V : Config ι n → Arr 𝕜 ι n p) q I

/-- Pairing of the components with first label `x` with those with first label `y` and the same
remaining labels, in the normalisation `∑_x sitePair ν V x x = ‖V‖²`. In components it is
`∫ V_x·V_y` in degree one and `∫ ½ ∑_z V_xz·V_yz` in degree two. -/
noncomputable def sitePair (V : FormSp 𝕜 ν (p + 1)) (x y : ι) : 𝕜 :=
  ∫ q, ∑ i : Fin n, ∑ I : Idx ι n p, (starRingEnd 𝕜)
    ((V : Config ι n → Arr 𝕜 ι n (p + 1)) q (Fin.cons (x, i) I)) *
      (V : Config ι n → Arr 𝕜 ι n (p + 1)) q (Fin.cons (y, i) I) ∂ν

/-- The part of `‖V‖²` with first label `x`. -/
noncomputable def siteEnergy (V : FormSp 𝕜 ν (p + 1)) (x : ι) : ℝ :=
  ∫ q, ∑ i : Fin n, ∑ I : Idx ι n p,
    ‖(V : Config ι n → Arr 𝕜 ι n (p + 1)) q (Fin.cons (x, i) I)‖ ^ 2 ∂ν

end SigmaModel.FormCalc
