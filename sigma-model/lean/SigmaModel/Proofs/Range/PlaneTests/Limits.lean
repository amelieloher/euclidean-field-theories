module

public import SigmaModel.Proofs.Range.PlaneTests.Pairs
import SigmaModel.Proofs.Point.Limit.Closed.PointLocalHeatLimit
import SigmaModel.Proofs.Model.Closable.ModelClosable
import SigmaModel.Proofs.Model.Heat.Semigroup

/-!
# Limits of the torus tests of u.range.plane-pair

P2:L6462–6475. Norms converge by local weak convergence, heat pairings by
`PointLocalHeatLimit`, and the shifted pairings by dominated convergence.
-/

public section

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace

namespace SigmaModel.RangePlaneTests

variable {n : ℕ}

/-! ### General L² facts -/

private theorem norm_sq_eq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (u : Lp ℂ 2 μ) {h : α → ℂ} (hu : u =ᵐ[μ] h) : ‖u‖ ^ 2 = ∫ q, ‖h q‖ ^ 2 ∂μ := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), L2.inner_def,
    ← integral_re (L2.integrable_inner u u)]
  refine integral_congr_ae (hu.mono fun q hq => ?_)
  dsimp only
  rw [inner_self_eq_norm_sq, hq]

/-- The scalar pairing of a mean zero function, without the constant term. -/
theorem pairing_of_mean_zero {ι : Type*} [MeasurableSpace ι]
    (μ : Measure (Config ι n)) [IsFiniteMeasure μ] (v : ℝ) (g f : FunL2 μ)
    (hf : ∫ q, f q ∂μ = 0) :
    relaxScalarPairing v g f =
      if 0 < v then ⟪g, f⟫_ℂ - (v : ℂ) * ∫ t in Ioi (0 : ℝ),
        (Real.exp (-v * t) : ℂ) * ⟪g, heat μ t f⟫_ℂ
      else ⟪g, f⟫_ℂ := by
  unfold relaxScalarPairing
  rw [hf, map_zero, sub_zero]

private theorem norm_heat_apply_le {ι : Type*} [MeasurableSpace ι]
    (μ : Measure (Config ι n)) [IsFiniteMeasure μ]
    (hcl : Bg.Spectrum.IsClosedGraph (gradGraph μ)) (t : ℝ) (f : FunL2 μ) :
    ‖heat μ t f‖ ≤ ‖f‖ :=
  ((heat μ t).le_opNorm f).trans (by
    simpa using mul_le_mul_of_nonneg_right
      ((ModelHeatSemigroup.proof μ hcl).2.2.2.1 t).2.2 (norm_nonneg f))

private theorem inner_perturb {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (H : E → E) (hsub : ∀ x y, H (x - y) = H x - H y) (hH : ∀ x, ‖H x‖ ≤ ‖x‖)
    (f f' g g' : E) (hf : ‖f‖ ≤ 1) (hg : ‖g‖ ≤ 1) :
    ‖⟪g, H f⟫_ℂ - ⟪g', H f'⟫_ℂ‖ ≤ ‖g - g'‖ + (1 + ‖g - g'‖) * ‖f - f'‖ := by
  have he : ⟪g, H f⟫_ℂ - ⟪g', H f'⟫_ℂ = ⟪g - g', H f⟫_ℂ + ⟪g', H (f - f')⟫_ℂ := by
    rw [hsub, inner_sub_left, inner_sub_right]
    ring
  have hg' : ‖g'‖ ≤ 1 + ‖g - g'‖ := by
    have := norm_le_norm_add_norm_sub g g'
    linarith
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_inner_le_norm _ _).trans ?_
    exact mul_le_of_le_one_right (norm_nonneg _) ((hH f).trans hf)
  · refine (norm_inner_le_norm _ _).trans ?_
    exact mul_le_mul hg' (hH _) (norm_nonneg _) (by positivity)

/-! ### Norms -/

variable (hn : 3 ≤ n) {β : ℝ} (hβ : 0 < β) {μ : Measure (Config (Site 0 0) n)}
variable [IsProbabilityMeasure μ] (hlim : IsPlaneLimit β μ)

include hn hlim

/-- Centring by the torus mean or by the plane mean makes no difference in the limit. -/
private theorem tendsto_centring (H : LocalFun (Site 0 0) n) :
    Tendsto (fun m => ‖(torusPair β m H (torusMean β m H)).fst -
      (torusPair β m H (planeMean μ H)).fst‖) atTop (𝓝 0) := by
  have hn0 : 0 < n := by omega
  have hm : Tendsto (fun m => torusMean β m H) atTop (𝓝 (planeMean μ H)) :=
    hlim.tendsto_local_complex hn0 H.sites H.val (ModelClosable.continuous_val H)
      fun _ _ h => H.val_congr h
  refine (tendsto_iff_norm_sub_tendsto_zero.1 hm).congr fun m => ?_
  have := isProbabilityMeasure_torusLaw hn0 β (m + 3) (m + 3)
  have hae : ((torusPair β m H (torusMean β m H)).fst -
      (torusPair β m H (planeMean μ H)).fst : FunL2 (torusLaw β (m + 3) (m + 3) n))
      =ᵐ[torusLaw β (m + 3) (m + 3) n] fun _ => planeMean μ H - torusMean β m H := by
    filter_upwards [Lp.coeFn_sub (torusPair β m H (torusMean β m H)).fst
        (torusPair β m H (planeMean μ H)).fst,
      torusPair_val β m H (torusMean β m H),
      torusPair_val β m H (planeMean μ H)] with q h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]
    ring
  have h := norm_sq_eq _ hae
  rw [integral_const, probReal_univ, one_smul] at h
  rw [norm_sub_rev]
  exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h).symm

omit hn in
private theorem tendsto_norm (H : LocalFun (Site 0 0) n) :
    Tendsto (fun m => ‖(torusPair β m H (planeMean μ H)).fst‖) atTop
      (𝓝 ‖(planePair μ H (planeMean μ H)).fst‖) := by
  let b := planeMean μ H
  let Φ (q : Config (Site 0 0) n) : ℝ := ‖H.val q - b‖ ^ 2
  have h := hlim.tendsto_local H.sites Φ
    (((ModelClosable.continuous_val H).sub continuous_const).norm.pow 2)
    (fun _ _ h => by simp only [Φ, H.val_congr h])
  have hμ : ‖(planePair μ H b).fst‖ ^ 2 = ∫ q, Φ q ∂μ := norm_sq_eq _ (planePair_val μ H b)
  have hm (m : ℕ) : ‖(torusPair β m H b).fst‖ ^ 2 =
      ∫ q, Φ (q ∘ toTorus (m + 3)) ∂torusLaw β (m + 3) (m + 3) n :=
    norm_sq_eq _ (torusPair_val β m H b)
  rw [← hμ] at h
  have h' := (h.congr fun m => (hm m).symm).sqrt
  simpa only [Real.sqrt_sq (norm_nonneg _)] using h'

/-- The bound of the norm passes from the tori to the plane. -/
theorem planePair_norm_le (H : LocalFun (Site 0 0) n)
    (h1 : ∀ᶠ m in atTop, ‖(torusPair β m H (torusMean β m H)).fst‖ ≤ 1) :
    ‖(planePair μ H (planeMean μ H)).fst‖ ≤ 1 := by
  have h2 := (tendsto_centring hn hlim H).const_add 1
  rw [add_zero] at h2
  refine le_of_tendsto_of_tendsto (tendsto_norm hlim H) h2 ?_
  filter_upwards [h1] with m hm
  exact (norm_le_norm_add_norm_sub (torusPair β m H (torusMean β m H)).fst _).trans
    (add_le_add hm le_rfl)

/-! ### Heat pairings and shifted pairings -/

include hβ

variable (F G : LocalFun (Site 0 0) n)

/-- Convergence of the heat pairings, with centring by the plane means. -/
private theorem tendsto_heat_planeMean (t : ℝ) (ht : 0 ≤ t) :
    Tendsto (fun m => ⟪(torusPair β m G (planeMean μ G)).fst,
        heat (torusLaw β (m + 3) (m + 3) n) t (torusPair β m F (planeMean μ F)).fst⟫_ℂ) atTop
      (𝓝 ⟪(planePair μ G (planeMean μ G)).fst,
        heat μ t (planePair μ F (planeMean μ F)).fst⟫_ℂ) := by
  obtain ⟨η⟩ := nonempty_of_isProbabilityMeasure μ
  let A := F.sites ∪ G.sites
  let F' (r : Config A n) : ℂ := F.val (glue A r η) - planeMean μ F
  let G' (r : Config A n) : ℂ := G.val (glue A r η) - planeMean μ G
  have hF' : Continuous F' :=
    ((ModelClosable.continuous_val F).comp (continuous_glue A η)).sub continuous_const
  have hG' : Continuous G' :=
    ((ModelClosable.continuous_val G).comp (continuous_glue A η)).sub continuous_const
  have eF (q : Config (Site 0 0) n) : F' (A.restrict q) = F.val q - planeMean μ F :=
    congrArg (· - planeMean μ F) (F.val_congr fun x hx =>
      glue_of_mem _ _ (Finset.mem_union_left _ hx))
  have eG (q : Config (Site 0 0) n) : G' (A.restrict q) = G.val q - planeMean μ G :=
    congrArg (· - planeMean μ G) (G.val_congr fun x hx =>
      glue_of_mem _ _ (Finset.mem_union_right _ hx))
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn
    (hF'.norm.add hG'.norm).continuousOn
  have hlocal := PointLocalHeatLimit.proof n hn β hβ μ hlim A F' G' hF'.measurable
    hG'.measurable ⟨M, fun r => (le_abs_self _).trans (hM r trivial)⟩
    (planePair μ F (planeMean μ F)).fst (planePair μ G (planeMean μ G)).fst
    ((planePair_val μ F _).trans (.of_forall fun q => (eF q).symm))
    ((planePair_val μ G _).trans (.of_forall fun q => (eG q).symm))
    (fun m => (torusPair β m F (planeMean μ F)).fst)
    (fun m => (torusPair β m G (planeMean μ G)).fst)
    (fun m => (torusPair_val β m F _).trans
      (.of_forall fun q => (eF (q ∘ toTorus (m + 3))).symm))
    (fun m => (torusPair_val β m G _).trans
      (.of_forall fun q => (eG (q ∘ toTorus (m + 3))).symm))
    t ht
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [hlocal (ε / 2) (by positivity)] with m hm
  rw [dist_eq_norm]
  exact (hm t ⟨ht, le_rfl⟩).trans_lt (by linarith)

variable (hF : ∀ᶠ m in atTop, ‖(torusPair β m F (torusMean β m F)).fst‖ ≤ 1)
variable (hG : ∀ᶠ m in atTop, ‖(torusPair β m G (torusMean β m G)).fst‖ ≤ 1)

include hF hG

/-- Convergence of the heat pairings of the torus tests. -/
private theorem tendsto_heat (t : ℝ) (ht : 0 ≤ t) :
    Tendsto (fun m => ⟪(torusPair β m G (torusMean β m G)).fst,
        heat (torusLaw β (m + 3) (m + 3) n) t (torusPair β m F (torusMean β m F)).fst⟫_ℂ) atTop
      (𝓝 ⟪(planePair μ G (planeMean μ G)).fst,
        heat μ t (planePair μ F (planeMean μ F)).fst⟫_ℂ) := by
  have hdiff : Tendsto (fun m => ⟪(torusPair β m G (torusMean β m G)).fst,
        heat (torusLaw β (m + 3) (m + 3) n) t (torusPair β m F (torusMean β m F)).fst⟫_ℂ -
      ⟪(torusPair β m G (planeMean μ G)).fst,
        heat (torusLaw β (m + 3) (m + 3) n) t (torusPair β m F (planeMean μ F)).fst⟫_ℂ)
      atTop (𝓝 0) := by
    have h := (tendsto_centring hn hlim G).add
      (((tendsto_centring hn hlim G).const_add 1).mul (tendsto_centring hn hlim F))
    rw [mul_zero, add_zero] at h
    refine squeeze_zero_norm' ?_ h
    filter_upwards [hF, hG] with m hmF hmG
    have hcl := (ModelClosable.proof.1 n hn β hβ).1 (m + 3) (m + 3) (by omega) (by omega)
    exact inner_perturb (heat (torusLaw β (m + 3) (m + 3) n) t) (fun x y => map_sub _ x y)
      (norm_heat_apply_le _ hcl t) _ _ _ _ hmF hmG
  have h := hdiff.add (tendsto_heat_planeMean hn hβ hlim F G t ht)
  rw [zero_add] at h
  exact h.congr fun m => sub_add_cancel _ _

/-- Convergence of the scalar pairings at every shift. -/
theorem tendsto_pairing (v : ℝ)
    (hF0 : ∀ᶠ m in atTop, ∫ q, (torusPair β m F (torusMean β m F)).fst q
      ∂torusLaw β (m + 3) (m + 3) n = 0)
    (hμ0 : ∫ q, (planePair μ F (planeMean μ F)).fst q ∂μ = 0) :
    Tendsto (fun m => relaxScalarPairing v (torusPair β m G (torusMean β m G)).fst
        (torusPair β m F (torusMean β m F)).fst) atTop
      (𝓝 (relaxScalarPairing v (planePair μ G (planeMean μ G)).fst
        (planePair μ F (planeMean μ F)).fst)) := by
  have hcl (m : ℕ) : Bg.Spectrum.IsClosedGraph (gradGraph (torusLaw β (m + 3) (m + 3) n)) :=
    (ModelClosable.proof.1 n hn β hβ).1 (m + 3) (m + 3) (by omega) (by omega)
  have hheat := tendsto_heat hn hβ hlim F G hF hG
  have h0 := hheat 0 le_rfl
  have hheat0 {ι : Type} [MeasurableSpace ι] (κ : Measure (Config ι n)) (u : FunL2 κ) :
      heat κ 0 u = u := by
    simp [heat, graphHeat]
  simp only [hheat0] at h0
  rw [pairing_of_mean_zero μ v _ _ hμ0]
  have he : ∀ᶠ m in atTop, _ = relaxScalarPairing v (torusPair β m G (torusMean β m G)).fst
      (torusPair β m F (torusMean β m F)).fst :=
    hF0.mono fun m hm => (pairing_of_mean_zero _ v _ _ hm).symm
  refine Tendsto.congr' he ?_
  by_cases hv : 0 < v
  · simp only [ite_eq_left hv]
    refine h0.sub (Tendsto.const_mul _ ?_)
    refine tendsto_integral_filter_of_dominated_convergence (fun t => Real.exp (-v * t))
      ?_ ?_ (exp_neg_integrableOn_Ioi 0 hv) ?_
    · refine .of_forall fun m => (Continuous.mul (by fun_prop) ?_).aestronglyMeasurable
      have := isProbabilityMeasure_torusLaw (show 0 < n by omega) β (m + 3) (m + 3)
      exact continuous_const.inner ((ModelHeatSemigroup.proof _ (hcl m)).1 _)
    · filter_upwards [hF, hG] with m hmF hmG
      refine .of_forall fun t => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      refine mul_le_of_le_one_right (Real.exp_pos _).le ((norm_inner_le_norm _ _).trans ?_)
      exact (mul_le_of_le_one_right (norm_nonneg _)
        ((norm_heat_apply_le _ (hcl m) t _).trans hmF)).trans hmG
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact (hheat t (le_of_lt ht)).const_mul _
  · simpa only [ite_eq_right hv] using h0

end SigmaModel.RangePlaneTests
