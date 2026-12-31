module

public import SigmaModel.Statements.Bg.Forms.Core
import SigmaModel.Proofs.Bg.Forms.Classes.SmoothFormClass
import SigmaModel.Proofs.Bg.Forms.Codifferential.Adjoint
import SigmaModel.Proofs.Bg.Forms.Graph.ExtGraphClosed
import SigmaModel.Proofs.Bg.Forms.Smoothing.Proof

/-!
# Smooth cores for the exterior derivative and generator

Proofs of `Bg.FormCore` and `Bg.GeneratorCore` at L217–L238, L4840,
L5437–L5456 and L5735. Rotation smoothing supplies joint graph approximation
for the form closure in the corrected statement.
-/

public section

open Filter SigmaModel.FormCalc
open scoped Topology

namespace SigmaModel.Bg

private theorem graph_output_eq {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {G : Submodule 𝕜 (WithLp 2 (E × F))}
    (hG : ∀ t : F, WithLp.toLp 2 ((0 : E), t) ∈ G → t = 0)
    {v : E} {t₁ t₂ : F} (ht₁ : WithLp.toLp 2 (v, t₁) ∈ G)
    (ht₂ : WithLp.toLp 2 (v, t₂) ∈ G) : t₁ = t₂ := by
  apply sub_eq_zero.mp
  apply hG
  have hsub := G.sub_mem ht₁ ht₂
  rwa [← WithLp.toLp_sub, Prod.mk_sub_mk, sub_self] at hsub

private theorem adjoint_output_eq {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
    {G : Submodule 𝕜 (WithLp 2 (E × F))}
    (hG : Dense {v : E | ∃ t : F, WithLp.toLp 2 (v, t) ∈ G})
    {t : F} {v₁ v₂ : E} (hv₁ : GraphAdjoint G t v₁) (hv₂ : GraphAdjoint G t v₂) :
    v₁ = v₂ := by
  apply hG.eq_of_inner_left 𝕜
  rintro v ⟨t', ht'⟩
  exact (hv₁ _ ht').trans (hv₂ _ ht').symm

private theorem eventually_norm_sub_lt {E : Type*} [SeminormedAddCommGroup E]
    {v : E} {s : ℕ → E} (hs : Tendsto s atTop (𝓝 v)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ‖v - s k‖ < ε := by
  have h : Tendsto (fun k => ‖v - s k‖) atTop (𝓝 0) := by
    simpa only [sub_self, norm_zero] using (tendsto_const_nhds (x := v).sub hs).norm
  exact h.eventually_lt_const hε

theorem FormCore.proof : FormCore.Stmt := by
  intro 𝕜 _ ι _ n p hn U hU ν w V f T hV hT ε hε
  let := Codifferential.finite_expLaw hU.continuous
  obtain ⟨M, hSmooth, hStrong, hGraphs⟩ := FormSmoothing.proof 𝕜 ι n hn U hU
  obtain ⟨fₖ, hfAdj, hfLim⟩ := (hGraphs p w f V).2 hV
  obtain ⟨k, hVk, hfk, hTk⟩ :=
    ((eventually_norm_sub_lt (hStrong (p + 1) V) hε).and
      ((eventually_norm_sub_lt hfLim hε).and
        (eventually_norm_sub_lt (hStrong (p + 1 + 1) T) hε))).exists
  obtain ⟨a, ha⟩ := hSmooth (p + 1) k V
  have hExt := (hGraphs (p + 1) w V T).1 hT k
  have hAdj := hfAdj k
  rw [ha] at hExt hAdj
  have hExtSmooth := ((SmoothFormClass.proof 𝕜 ι n (p + 1) a w).2.2 ν).2.2
  have hAdjSmooth := (SmoothFormCodiff.proof 𝕜 ι n p U hU w a).2
  have hT_eq := graph_output_eq (ExtGraphClosed.proof 𝕜 ι n (p + 1) U hU w).1
    hExt hExtSmooth
  have hf_eq := adjoint_output_eq (ExtGraphClosed.proof 𝕜 ι n p U hU w).2.1 hAdj hAdjSmooth
  exact ⟨a, ha ▸ hVk, hf_eq ▸ hfk, hT_eq ▸ hTk⟩

theorem GeneratorCore.proof : GeneratorCore.Stmt := by
  intro 𝕜 _ ι _ n p hn U hU ν w V h T hT hAdj ε hε
  let := Codifferential.finite_expLaw hU.continuous
  obtain ⟨M, hSmooth, hStrong, hGraphs⟩ := FormSmoothing.proof 𝕜 ι n hn U hU
  obtain ⟨hₖ, hhAdj, hhLim⟩ := (hGraphs p w h T).2 hAdj
  obtain ⟨k, hVk, hTk, hhk⟩ :=
    ((eventually_norm_sub_lt (hStrong p V) hε).and
      ((eventually_norm_sub_lt (hStrong (p + 1) T) hε).and
        (eventually_norm_sub_lt hhLim hε))).exists
  obtain ⟨a, ha⟩ := hSmooth p k V
  have hExt := (hGraphs p w V T).1 hT k
  rw [ha] at hExt
  have hExtSmooth := ((SmoothFormClass.proof 𝕜 ι n p a w).2.2 ν).2.2
  obtain ⟨hSingle, hDense, _⟩ := ExtGraphClosed.proof 𝕜 ι n p U hU w
  have hT_eq := graph_output_eq hSingle hExt hExtSmooth
  have hAdjk := hhAdj k
  rw [hT_eq] at hAdjk
  have hAdjSmooth := (SmoothFormCodiff.proof 𝕜 ι n p U hU w (a.d w)).2
  rw [a.val_d w] at hAdjSmooth
  have hh_eq := adjoint_output_eq hDense hAdjk hAdjSmooth
  exact ⟨a, ha ▸ hVk, hT_eq ▸ hTk, hh_eq ▸ hhk⟩

end SigmaModel.Bg
