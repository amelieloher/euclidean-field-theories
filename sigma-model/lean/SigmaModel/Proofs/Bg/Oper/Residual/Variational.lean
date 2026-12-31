module

public import SigmaModel.Statements.Bg.Oper.HilbertResidual
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# Variational identities for the Hilbert residual

* `ResidualPenaltyLimit` and `ResidualZeroProjection` give the limit and horizontal projection
  of L369–L378, L4737, and L5353. The zero-penalty cost uses the closure of the adjoint range.
* `ResidualValue` and `ResidualSquares` give the values and square identities of L4730–L4747.
  The bounds and penalty comparison serve L4792–L4796 and L5935–L5969. The dual identity
  also applies to the energy graphs in L5816–L5825, L5895–L5900, and L6272–L6281.
* `ResidualScore` uses the gradient test from L5425–L5428 and L5752–L5761.


-/

public section

open Filter RCLike
open scoped InnerProductSpace Topology

namespace SigmaModel.Bg

open HilbertResidual

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  {G : Submodule 𝕜 (WithLp 2 (E × F))} {μ : ℝ} {U Y Z : E} {T : F}

private theorem trials_nonempty (G : Submodule 𝕜 (WithLp 2 (E × F))) (μ : ℝ) (U : E) :
    {c | ∃ (T : F) (Z : E), GraphAdjoint G T Z ∧ c = ‖U - Z‖ ^ 2 + μ * ‖T‖ ^ 2}.Nonempty :=
  ⟨_, 0, 0, fun w _ => by simp, rfl⟩

private theorem cost_le_trial (hμ : 0 ≤ μ) (h : GraphAdjoint G T Z) :
    cost G μ U ≤ ‖U - Z‖ ^ 2 + μ * ‖T‖ ^ 2 := by
  refine csInf_le ⟨0, ?_⟩ ⟨T, Z, h, rfl⟩
  rintro _ ⟨T', Z', _, rfl⟩
  positivity

theorem ResidualPenaltyLimit.proof : ResidualPenaltyLimit.Stmt := by
  intro 𝕜 _ E _ _ _ F _ _ _ G
  have hmono : ∀ U (μ ν : ℝ), 0 ≤ μ → μ ≤ ν → cost G μ U ≤ cost G ν U := by
    intro U μ ν hμ hμν
    refine le_csInf (trials_nonempty G ν U) ?_
    rintro _ ⟨T, Z, h, rfl⟩
    exact (cost_le_trial hμ h).trans
      (add_le_add_right (mul_le_mul_of_nonneg_right hμν (sq_nonneg ‖T‖)) _)
  refine ⟨hmono, fun U => tendsto_order.mpr ⟨?_, ?_⟩⟩
  · intro a ha
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)] with μ hμ
    exact ha.trans_le (hmono U 0 μ le_rfl (le_of_lt hμ))
  · intro b hb
    obtain ⟨_, ⟨T, Z, h, rfl⟩, htrial⟩ :=
      exists_lt_of_csInf_lt (trials_nonempty G 0 U) hb
    have hcont : Continuous (fun μ : ℝ => ‖U - Z‖ ^ 2 + μ * ‖T‖ ^ 2) :=
      continuous_const.add (continuous_id.mul continuous_const)
    have hnear : ∀ᶠ μ : ℝ in 𝓝 0, ‖U - Z‖ ^ 2 + μ * ‖T‖ ^ 2 < b :=
      (hcont.tendsto 0) (gt_mem_nhds htrial)
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0),
      mem_nhdsWithin_of_mem_nhds hnear] with μ hμ hlt
    exact (cost_le_trial (le_of_lt hμ) h).trans_lt hlt

private theorem weighted_sub_sq (hμ : 0 < μ) (a b : F) :
    μ⁻¹ * ‖(μ : 𝕜) • a - b‖ ^ 2 =
      μ * ‖a‖ ^ 2 - 2 * re ⟪a, b⟫_𝕜 + μ⁻¹ * ‖b‖ ^ 2 := by
  rw [norm_sub_sq (𝕜 := 𝕜), norm_smul, norm_ofReal, abs_of_pos hμ,
    inner_smul_left, conj_ofReal, re_ofReal_mul]
  field_simp [hμ.ne']

private theorem trial_gap (hμ : 0 < μ) (h : GraphAdjoint G T Z)
    {w : WithLp 2 (E × F)} (hw : w ∈ G) :
    ‖U - Z‖ ^ 2 + μ * ‖T‖ ^ 2 - dual (𝕜 := 𝕜) μ U w =
      ‖(U - Z) - w.fst‖ ^ 2 + μ⁻¹ * ‖(μ : 𝕜) • T - w.snd‖ ^ 2 := by
  have hinner := congrArg re (h w hw)
  rw [dual, norm_sub_sq (𝕜 := 𝕜) (U - Z) w.fst, weighted_sub_sq hμ,
    inner_sub_left, map_sub, hinner]
  ring

private theorem residual_pairing (h : IsResidual G μ U Y T) :
    re ⟪U, Y⟫_𝕜 = ‖Y‖ ^ 2 + μ * ‖T‖ ^ 2 := by
  have hinner : ⟪U - Y, Y⟫_𝕜 = ⟪T, (μ : 𝕜) • T⟫_𝕜 := h.adj _ h.mem
  have hre := congrArg re hinner
  rw [inner_sub_left, map_sub, inner_smul_right, re_ofReal_mul,
    inner_self_eq_norm_sq, inner_self_eq_norm_sq] at hre
  exact sub_eq_iff_eq_add'.mp hre

private theorem weighted_norm_sq (hμ : 0 < μ) (T : F) :
    μ⁻¹ * ‖(μ : 𝕜) • T‖ ^ 2 = μ * ‖T‖ ^ 2 := by
  simpa using weighted_sub_sq (𝕜 := 𝕜) hμ T 0

private theorem dual_at_residual (hμ : 0 < μ) (h : IsResidual G μ U Y T) :
    dual (𝕜 := 𝕜) μ U (WithLp.toLp 2 (Y, (μ : 𝕜) • T)) = ‖Y‖ ^ 2 + μ * ‖T‖ ^ 2 := by
  change 2 * re ⟪U, Y⟫_𝕜 - ‖Y‖ ^ 2 - μ⁻¹ * ‖(μ : 𝕜) • T‖ ^ 2 = _
  rw [residual_pairing h, weighted_norm_sq hμ]
  ring

private theorem cost_eq_residual (hμ : 0 < μ) (h : IsResidual G μ U Y T) :
    cost G μ U = ‖Y‖ ^ 2 + μ * ‖T‖ ^ 2 := by
  apply le_antisymm
  · simpa only [sub_sub_cancel] using cost_le_trial (U := U) hμ.le h.adj
  · refine le_csInf (trials_nonempty G μ U) ?_
    rintro _ ⟨T', Z', h', rfl⟩
    have hgap := trial_gap (U := U) hμ h' h.mem
    rw [dual_at_residual hμ h] at hgap
    apply sub_nonneg.mp
    rw [hgap]
    positivity

theorem ResidualValue.proof : ResidualValue.Stmt := by
  intro 𝕜 _ E _ _ _ F _ _ _ G μ U Y T hμ h
  have hp := residual_pairing h
  have hv := cost_eq_residual hμ h
  have hc := re_inner_le_norm (𝕜 := 𝕜) U Y
  have ht : 0 ≤ μ * ‖T‖ ^ 2 := mul_nonneg hμ.le (sq_nonneg _)
  refine ⟨hv.trans hp.symm, hv, ?_, ?_, ?_, fun ν hν => ?_⟩
  · by_contra! hgt
    have hpos := mul_pos (sub_pos.mpr hgt) ((norm_nonneg U).trans_lt hgt)
    nlinarith only [hp, hc, ht, hpos]
  · nlinarith only [hp, hc, sq_nonneg (‖Y‖ - ‖U‖ / 2)]
  · apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_sub_sq (𝕜 := 𝕜), hp]
    linarith only [ht, sq_nonneg ‖Y‖]
  · simpa only [sub_sub_cancel] using cost_le_trial (U := U) hν h.adj

theorem ResidualSquares.proof : ResidualSquares.Stmt := by
  intro 𝕜 _ E _ _ _ F _ _ _ G μ U Y T hμ h
  rw [cost_eq_residual hμ h]
  constructor
  · intro w hw
    simpa only [sub_sub_cancel] using trial_gap (U := U) hμ h.adj hw
  · intro T' Z h'
    have hgap := trial_gap (U := U) hμ h' h.mem
    rw [dual_at_residual hμ h] at hgap
    change _ = ‖(U - Z) - Y‖ ^ 2 + μ⁻¹ * ‖(μ : 𝕜) • T' - (μ : 𝕜) • T‖ ^ 2 at hgap
    rwa [← smul_sub, weighted_norm_sq hμ] at hgap

theorem ResidualScore.proof : ResidualScore.Stmt := by
  intro 𝕜 _ E _ _ _ F _ _ _ G H _ _ μ U Z Dg T w g S δw hμ hT hw hDg hU hwg hS
  have hgap := trial_gap (U := U) hμ hT (G.add_mem hw hDg)
  have htest : dual (𝕜 := 𝕜) μ U (w + WithLp.toLp 2 (Dg, (0 : F))) ≤
      ‖U - Z‖ ^ 2 + μ * ‖T‖ ^ 2 := by
    apply sub_nonneg.mp
    rw [hgap]
    positivity
  change 2 * re ⟪U, w.fst + Dg⟫_𝕜 - ‖w.fst + Dg‖ ^ 2 - μ⁻¹ * ‖w.snd + 0‖ ^ 2 ≤ _ at htest
  rw [add_zero, inner_add_right, map_add, norm_add_sq (𝕜 := 𝕜), hU, hwg] at htest
  have hscalar : 0 ≤ μ * ‖g‖ ^ 2 - 2 * re ⟪δw, g⟫_𝕜 + μ⁻¹ * ‖δw‖ ^ 2 := by
    rw [inner_re_symm δw g, ← weighted_sub_sq hμ]
    positivity
  unfold dual
  linarith only [htest, hscalar, hS]

private theorem adjoint_iff_mem_orthogonal :
    GraphAdjoint G T Z ↔ WithLp.toLp 2 (Z, -T) ∈ Gᗮ := by
  rw [Submodule.mem_orthogonal']
  unfold GraphAdjoint
  simp only [WithLp.prod_inner_apply]
  constructor
  · intro h w hw
    change ⟪Z, w.fst⟫_𝕜 + ⟪-T, w.snd⟫_𝕜 = 0
    rw [h w hw, inner_neg_left, add_neg_cancel]
  · intro h w hw
    have he := h w hw
    change ⟪Z, w.fst⟫_𝕜 + ⟪-T, w.snd⟫_𝕜 = 0 at he
    rw [inner_neg_left, ← sub_eq_add_neg] at he
    exact sub_eq_zero.mp he

private noncomputable def adjointRange (G : Submodule 𝕜 (WithLp 2 (E × F))) : Submodule 𝕜 E :=
  Gᗮ.map ((ContinuousLinearMap.fst 𝕜 E F).comp
    (WithLp.prodContinuousLinearEquiv 2 𝕜 E F).toContinuousLinearMap).toLinearMap

private theorem mem_adjointRange :
    Z ∈ adjointRange G ↔ ∃ T, GraphAdjoint G T Z := by
  rw [adjointRange, Submodule.mem_map]
  constructor
  · rintro ⟨w, hw, he⟩
    change w.fst = Z at he
    subst Z
    refine ⟨-w.snd, adjoint_iff_mem_orthogonal.mpr ?_⟩
    simpa only [neg_neg, show (w.fst, w.snd) = w.ofLp from rfl, WithLp.toLp_ofLp] using hw
  · rintro ⟨T, hT⟩
    exact ⟨WithLp.toLp 2 (Z, -T), adjoint_iff_mem_orthogonal.mp hT, rfl⟩

private theorem mem_adjointRange_orthogonal [G.HasOrthogonalProjection] (V : E) :
    V ∈ (adjointRange G)ᗮ ↔ WithLp.toLp 2 (V, (0 : F)) ∈ G := by
  calc
    V ∈ (adjointRange G)ᗮ ↔ WithLp.toLp 2 (V, (0 : F)) ∈ Gᗮᗮ := by
      rw [Submodule.mem_orthogonal', Submodule.mem_orthogonal']
      have hinner (w : WithLp 2 (E × F)) :
          ⟪WithLp.toLp 2 (V, (0 : F)), w⟫_𝕜 = ⟪V, w.fst⟫_𝕜 := by
        rw [WithLp.prod_inner_apply]
        change ⟪V, w.fst⟫_𝕜 + ⟪(0 : F), w.snd⟫_𝕜 = _
        rw [inner_zero_left, add_zero]
      constructor
      · intro h w hw
        rw [hinner]
        exact h _ (Submodule.mem_map.mpr ⟨w, hw, rfl⟩)
      · intro h Z hZ
        obtain ⟨w, hw, he⟩ := Submodule.mem_map.mp hZ
        change w.fst = Z at he
        rw [← he, ← hinner]
        exact h w hw
    _ ↔ WithLp.toLp 2 (V, (0 : F)) ∈ G := by rw [G.orthogonal_orthogonal]

private theorem cost_zero_eq [CompleteSpace E] [G.HasOrthogonalProjection]
    (hY : WithLp.toLp 2 (Y, (0 : F)) ∈ G)
    (horth : ∀ V : E, WithLp.toLp 2 (V, (0 : F)) ∈ G → ⟪U - Y, V⟫_𝕜 = 0) :
    cost G 0 U = ‖Y‖ ^ 2 := by
  apply le_antisymm
  · have hperp : U - Y ∈ (adjointRange G)ᗮᗮ :=
      (Submodule.mem_orthogonal' _ _).mpr fun V hV =>
        horth V ((mem_adjointRange_orthogonal V).mp hV)
    rw [Submodule.orthogonal_orthogonal_eq_closure] at hperp
    have hclosed : IsClosed {Z : E | cost G 0 U ≤ ‖U - Z‖ ^ 2} :=
      isClosed_le continuous_const ((continuous_const.sub continuous_id).norm.pow 2)
    have hsub : (adjointRange G : Set E) ⊆ {Z : E | cost G 0 U ≤ ‖U - Z‖ ^ 2} := by
      intro Z hZ
      obtain ⟨T, hT⟩ := mem_adjointRange.mp hZ
      change cost G 0 U ≤ ‖U - Z‖ ^ 2
      simpa only [zero_mul, add_zero] using cost_le_trial (U := U) (μ := 0) le_rfl hT
    have hmem : U - Y ∈ closure (adjointRange G : Set E) := hperp
    have hle := closure_minimal hsub hclosed hmem
    change cost G 0 U ≤ ‖U - (U - Y)‖ ^ 2 at hle
    rwa [sub_sub_cancel] at hle
  · refine le_csInf (trials_nonempty G 0 U) ?_
    rintro _ ⟨T, Z, hT, rfl⟩
    have hZY : ⟪Z, Y⟫_𝕜 = 0 := by
      have h := hT _ hY
      change ⟪Z, Y⟫_𝕜 = ⟪T, (0 : F)⟫_𝕜 at h
      simpa only [inner_zero_right] using h
    have hz : ⟪U - Y - Z, Y⟫_𝕜 = 0 := by
      rw [inner_sub_left, horth Y hY, hZY, sub_zero]
    have he : U - Z = (U - Y - Z) + Y := by abel
    rw [zero_mul, add_zero, he, norm_add_sq (𝕜 := 𝕜), hz, map_zero, mul_zero, add_zero]
    exact le_add_of_nonneg_left (sq_nonneg _)

theorem ResidualZeroProjection.proof : ResidualZeroProjection.Stmt := by
  intro 𝕜 _ E _ _ _ F _ _ _ G hG U
  let : CompleteSpace G := hG.completeSpace_coe
  let K := (adjointRange G)ᗮ
  let : CompleteSpace K := (adjointRange G).isClosed_orthogonal.completeSpace_coe
  let Y := K.starProjection U
  have hY := (mem_adjointRange_orthogonal Y).mp (K.starProjection_apply_mem U)
  have horth (V : E) (hV : WithLp.toLp 2 (V, (0 : F)) ∈ G) : ⟪U - Y, V⟫_𝕜 = 0 :=
    Submodule.starProjection_inner_eq_zero U V ((mem_adjointRange_orthogonal V).mpr hV)
  refine ⟨Y, ⟨hY, horth, cost_zero_eq hY horth⟩, ?_⟩
  rintro V ⟨hV, hVorth, _⟩
  exact (Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    ((mem_adjointRange_orthogonal V).mpr hV)
    (fun W hW => hVorth W ((mem_adjointRange_orthogonal W).mp hW))).symm

end SigmaModel.Bg
