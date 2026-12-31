module

public import SigmaModel.Statements.Bg.Forms.Links
public import SigmaModel.Proofs.Bg.Forms.Penalty.GradientArrays
import SigmaModel.Proofs.Bg.Forms.Penalty.GradientTests
import SigmaModel.Proofs.Bg.Forms.Classes.SmoothFormClass

/-!
# Closed graph identification for `Bg.LinkGradient`

The linear isometric image of the exterior graph in degree zero is the closed gradient
graph from L213–L231.
-/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel.Bg.Penalty

open FormCalc

variable {ι : Type} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  {n : ℕ} {μ : Measure (Config ι n)}

private abbrev ExteriorPair (μ : Measure (Config ι n)) :=
  WithLp 2 (FormSp ℂ μ 0 × FormSp ℂ μ 1)

private abbrev GradientPair (μ : Measure (Config ι n)) :=
  WithLp 2 (FunL2 μ × FormL2 μ)

private noncomputable def graphEmbedding : ExteriorPair μ →ₗᵢ[ℂ] GradientPair μ where
  toFun v := WithLp.toLp 2 (functionIso.symm v.fst, siteEmbedding v.snd)
  map_add' v w := by
    apply WithLp.ofLp_injective
    exact Prod.ext (map_add functionIso.symm v.fst w.fst) (map_add siteEmbedding v.snd w.snd)
  map_smul' c v := by
    apply WithLp.ofLp_injective
    exact Prod.ext (map_smul functionIso.symm c v.fst) (map_smul siteEmbedding c v.snd)
  norm_map' v := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    simp

private def exteriorTests (μ : Measure (Config ι n)) : Set (ExteriorPair μ) :=
  {v | ∃ a : Smooth ℂ ι n 0, IsClass v.fst a.val ∧ IsClass v.snd (a.ext (fun _ => 1))}

private def gradientTests (μ : Measure (Config ι n)) : Set (GradientPair μ) :=
  {v | ∃ F : LocalFun ι n, v.fst =ᵐ[μ] F.val ∧
    v.snd =ᵐ[μ.prod Measure.count] fun z => F.grad z.1 z.2}

private theorem image_tests [IsFiniteMeasure μ] :
    graphEmbedding '' exteriorTests μ = gradientTests μ := by
  ext v
  constructor
  · rintro ⟨w, ⟨a, ha, hda⟩, rfl⟩
    let F := fullLocal a
    refine ⟨F, ?_, ?_⟩
    · change functionIso.symm w.fst =ᵐ[μ] F.val
      have hf := functionIso_ae (functionIso.symm w.fst)
      rw [LinearIsometryEquiv.apply_symm_apply] at hf
      filter_upwards [hf, ha] with q hq hv
      let I : Idx ι n 0 := fun k => k.elim0
      rw [← hq I, hv, smoothScalar_val, ← fullLocal_scalar, extendLocal_val]
    · change siteEmbedding w.snd =ᵐ[μ.prod Measure.count] fun z => F.grad z.1 z.2
      have hd := (Measure.quasiMeasurePreserving_fst (μ := μ)
        (ν := (Measure.count : Measure ι))).ae hda
      filter_upwards [siteEmbedding_ae w.snd, hd] with z hz hdz
      apply PiLp.ext
      intro i
      rw [hz i, hdz, smoothScalar_ext, ← fullLocal_scalar, extendLocal_grad]
  · rintro ⟨F, hf, hd⟩
    let a := localSmooth F
    obtain ⟨ha, hda, _⟩ := (SmoothFormClass.proof ℂ ι n 0 a (fun _ => 1)).2.2 μ
    let w : ExteriorPair μ := WithLp.toLp 2 (cls μ a.val, cls μ (a.ext (fun _ => 1)))
    have hfst : functionIso v.fst = w.fst := by
      apply Subtype.ext
      apply Lp.ext
      filter_upwards [functionIso_ae v.fst, ha, hf] with q hq hqa hqf
      apply PiLp.ext
      intro I
      change (functionIso v.fst : Config ι n → Arr ℂ ι n 0) q I =
        (cls μ a.val : Config ι n → Arr ℂ ι n 0) q I
      rw [hq I, hqf, hqa, smoothScalar_val, localSmooth_scalar, extendLocal_val]
    have hsnd : siteEmbedding w.snd = v.snd := by
      apply Lp.ext
      have he := (Measure.quasiMeasurePreserving_fst (μ := μ)
        (ν := (Measure.count : Measure ι))).ae hda
      filter_upwards [siteEmbedding_ae w.snd, he, hd] with z hz hza hzd
      apply PiLp.ext
      intro i
      change siteEmbedding w.snd z i = v.snd z i
      rw [hz i, hzd, show w.snd.val z.1 = arr (a.ext (fun _ => 1) z.1) from hza,
        smoothScalar_ext, localSmooth_scalar, extendLocal_grad]
    refine ⟨w, ⟨a, ha, hda⟩, WithLp.ofLp_injective 2 (Prod.ext ?_ hsnd)⟩
    exact functionIso.symm_apply_eq.mpr hfst.symm

private theorem graph_map [IsFiniteMeasure μ] :
    (extGraph ℂ μ (fun _ => 1) 0).map (graphEmbedding (μ := μ)).toLinearMap = gradGraph μ := by
  apply SetLike.coe_injective
  change graphEmbedding '' closure (Submodule.span ℂ (exteriorTests μ) : Set (ExteriorPair μ)) =
    closure (Submodule.span ℂ (gradientTests μ) : Set (GradientPair μ))
  rw [← graphEmbedding.isometry.isClosedEmbedding.closure_image_eq]
  change closure (Submodule.map graphEmbedding.toLinearMap
    (Submodule.span ℂ (exteriorTests μ)) : Set (GradientPair μ)) = _
  rw [Submodule.map_span]
  change closure (Submodule.span ℂ (graphEmbedding '' exteriorTests μ) : Set (GradientPair μ)) = _
  rw [image_tests]

theorem gradient_mem_iff [IsFiniteMeasure μ] (F : FunL2 μ) (d : FormL2 μ) :
    WithLp.toLp 2 (F, d) ∈ gradGraph μ ↔
      ∃ T, d = siteEmbedding T ∧
        WithLp.toLp 2 (functionIso F, T) ∈ extGraph ℂ μ (fun _ => 1) 0 := by
  rw [← graph_map]
  constructor
  · rintro ⟨v, hv, he⟩
    have hF : v.fst = functionIso F := functionIso.symm_apply_eq.mp (congrArg WithLp.fst he)
    refine ⟨v.snd, (congrArg WithLp.snd he).symm, ?_⟩
    rw [← hF]
    exact hv
  · rintro ⟨T, rfl, hT⟩
    refine ⟨WithLp.toLp 2 (functionIso F, T), hT, ?_⟩
    apply WithLp.ofLp_injective
    exact Prod.ext (functionIso.symm_apply_apply F) rfl

theorem gradient_adjoint_iff [IsFiniteMeasure μ] (T : FormSp ℂ μ 1) (f : FunL2 μ) :
    GraphAdjoint (gradGraph μ) (siteEmbedding T) f ↔
      GraphAdjoint (extGraph ℂ μ (fun _ => 1) 0) T (functionIso f) := by
  rw [← graph_map]
  constructor
  · intro h v hv
    have he := h (graphEmbedding v) ⟨v, hv, rfl⟩
    change ⟪f, functionIso.symm v.fst⟫_ℂ = ⟪siteEmbedding T, siteEmbedding v.snd⟫_ℂ at he
    rw [← functionIso.inner_map_map f, functionIso.apply_symm_apply,
      siteEmbedding.inner_map_map] at he
    exact he
  · rintro h _ ⟨v, hv, rfl⟩
    change ⟪f, functionIso.symm v.fst⟫_ℂ = ⟪siteEmbedding T, siteEmbedding v.snd⟫_ℂ
    rw [← functionIso.inner_map_map f, functionIso.apply_symm_apply, siteEmbedding.inner_map_map]
    exact h v hv

theorem gradient_resolvent [IsFiniteMeasure μ] (f : FunL2 μ) :
    graphResolvent (gradGraph μ) f =
      functionIso.symm (graphResolvent (extGraph ℂ μ (fun _ => 1) 0) (functionIso f)) := by
  let G := extGraph ℂ μ (fun _ => 1) 0
  have hmem : graphEmbedding (G.starProjection (WithLp.toLp 2 (functionIso f, 0))) ∈
      gradGraph μ := by
    rw [← graph_map]
    exact ⟨_, G.starProjection_apply_mem _, rfl⟩
  have heq : (gradGraph μ).starProjection (WithLp.toLp 2 (f, 0)) =
      graphEmbedding (G.starProjection (WithLp.toLp 2 (functionIso f, 0))) := by
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero hmem
    intro v hv
    have he : G.map graphEmbedding.toLinearMap = gradGraph μ := graph_map (μ := μ)
    obtain ⟨w, hw, rfl⟩ : v ∈ G.map graphEmbedding.toLinearMap := he.symm ▸ hv
    have hi : graphEmbedding (WithLp.toLp 2 (functionIso f, 0)) = WithLp.toLp 2 (f, 0) := by
      apply WithLp.ofLp_injective
      exact Prod.ext (functionIso.symm_apply_apply f) (map_zero siteEmbedding)
    rw [← hi, ← map_sub]
    exact ((graphEmbedding (μ := μ)).inner_map_map _ _).trans
      (G.starProjection_inner_eq_zero _ _ hw)
  exact congrArg WithLp.fst heq

end SigmaModel.Bg.Penalty
