module

public import SigmaModel.Defs.FormCalc.Laws
public import SigmaModel.Defs.Gradient

/-!
# x.s1719.wave, e.mass.pairing

(Paper, L6272–L6276, L7400–L7412.)

* `partialGraph μ S` is the closed operator `F ↦ 1_S DF` on functions of all spins, for a set `S` of
  sites and any law, the plane included. For a finite region `I` it is the operator `D_I` applied
  conditionally, with the squared norms averaged over the exterior spins; for `S = Iᶜ` it is the
  exterior part `d_{Iᶜ}`. So no conditional operator is needed for the waves.
* `IsWaveGroup G W`: `W u = e^{iuT}` for `T = (0, D*; D, 0)`, `D` the operator with graph `G`. The
  wave of the paper has `𝒯 = β^{-1/2} T`, so `e^{iu𝒯} = W (u/√β)`. The one-form component is kept on
  the whole space of one-forms, as in the paper.
* `massPairing ν z g f` is `ℛ_z(g, f)` of (e.mass.pairing), in the form of L6277: `⟨g, f -
  z(ℒ+z)⁻¹f⟩` for `z > 0` and the covariance for `z = 0`. `FormCalc.MassPairing` gives the printed
  formula with the inverse of `ℋ + z` on the closed span of gradients.
-/

@[expose] public section

open MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace SigmaModel.FormCalc

open Classical in
/-- The closure of `F ↦ 1_S DF` from local smooth functions. -/
noncomputable def partialGraph {ι : Type*} [MeasurableSpace ι] {n : ℕ} (μ : Measure (Config ι n))
    (S : Set ι) : Submodule ℂ (WithLp 2 (FunL2 μ × FormL2 μ)) :=
  (Submodule.span ℂ {v : WithLp 2 (FunL2 μ × FormL2 μ) | ∃ F : LocalFun ι n,
    v.fst =ᵐ[μ] F.val ∧ v.snd =ᵐ[μ.prod Measure.count]
      fun z => if z.2 ∈ S then F.grad z.1 z.2 else 0}).topologicalClosure

/-- `W u = exp(i u T)` for the self-adjoint operator `T = (0, D*; D, 0)`, `D` with graph `G`. -/
structure IsWaveGroup {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (G : Submodule ℂ (WithLp 2 (E × F)))
    (W : ℝ → WithLp 2 (E × F) →L[ℂ] WithLp 2 (E × F)) : Prop where
  zero : W 0 = 1
  add : ∀ s t, W (s + t) = W s * W t
  isometry : ∀ t, Isometry (W t)
  continuous : ∀ v, Continuous fun t => W t v
  deriv : ∀ (f z : E) (a d : F), WithLp.toLp 2 (f, d) ∈ G → Bg.GraphAdjoint G a z →
    ∀ t, HasDerivAt (fun s => W s (WithLp.toLp 2 (f, a)))
      (Complex.I • W t (WithLp.toLp 2 (z, d))) t

/-- `ℛ_z(g, f)` for functions on a finite system with a probability law. -/
noncomputable def massPairing {ι : Type*} [Fintype ι] {n : ℕ} (ν : Measure (Config ι n)) (z : ℝ)
    (g f : FormSp ℂ ν 0) : ℂ :=
  if 0 < z then ⟪g, f - (minPair (extGraph ℂ ν (fun _ => (√z)⁻¹) 0) f).fst⟫_ℂ
  else ⟪g, f⟫_ℂ - ⟪g, funCls ν fun _ => (1 : ℂ)⟫_ℂ * ⟪funCls ν fun _ => (1 : ℂ), f⟫_ℂ

end SigmaModel.FormCalc
