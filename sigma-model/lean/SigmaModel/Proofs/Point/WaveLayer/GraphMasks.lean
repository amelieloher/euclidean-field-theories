module

public import SigmaModel.Proofs.Point.WaveLayer.SiteMask
public import SigmaModel.Proofs.Point.WaveLayer.SourceDense
public import SigmaModel.Proofs.Bg.Forms.GradientFibre.LocalCore

/-! Partial gradient graphs and orthogonal label restrictions, L7407 and L7436.
The smooth-core argument adapts Bg/Forms/GradientFibre/LocalCore.lean. -/

public section

open MeasureTheory
open scoped InnerProductSpace
namespace SigmaModel.WaveLayer

open FormCalc Bg

variable {ι : Type} [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι]
    {n : ℕ} {μ : Measure (Config ι n)} [IsFiniteMeasure μ]

local notation "V" => WithLp 2 (FunL2 μ × FormL2 μ)
local notation "pair" => WithLp.toLp 2

/-- Mask the second coordinate of a graph pair. -/
@[expose] noncomputable def maskPair (S : Set ι) : V →L[ℂ] V :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ (FunL2 μ) (FormL2 μ)).symm.toContinuousLinearMap.comp
    ((WithLp.fstL 2 ℂ _ _).prod ((siteMask S).comp (WithLp.sndL 2 ℂ _ _)))

omit [IsFiniteMeasure μ] in
theorem maskPair_apply (S : Set ι) (v : V) :
    maskPair S v = pair (v.fst, siteMask S v.snd) := by rfl

open Classical in
private def localPairs (S : Set ι) : Set V :=
  {p | ∃ F : LocalFun ι n, p.fst =ᵐ[μ] F.val ∧
      p.snd =ᵐ[μ.prod Measure.count] fun z => if z.2 ∈ S then F.grad z.1 z.2 else 0}

private theorem localPairs_image (S : Set ι) :
    maskPair S '' localPairs (μ := μ) Set.univ = localPairs (μ := μ) S := by
  classical
  ext p
  constructor
  · rintro ⟨v, ⟨F, hF, hd⟩, rfl⟩
    rw [maskPair_apply]
    refine ⟨F, hF, ?_⟩
    filter_upwards [siteMask_ae S v.snd, hd] with z hz hdz
    simp [hz, hdz]
  · rintro ⟨F, hF, hd⟩
    have hg := local_gradient_memLp (ν := μ) F
    let d := hg.toLp _
    let v : V := pair (p.fst, d)
    refine ⟨v, ⟨F, hF, ?_⟩, ?_⟩
    · change d =ᵐ[μ.prod Measure.count] _
      simpa only [Set.mem_univ, ite_eq_left] using hg.coeFn_toLp
    · rw [maskPair_apply]
      apply WithLp.ofLp_injective
      apply Prod.ext
      · rfl
      · apply Lp.ext
        filter_upwards [siteMask_ae S d, hd, hg.coeFn_toLp] with z hz hp hdz
        change siteMask S d z = p.snd z
        rw [hz, hp]
        have hd' : d z = F.grad z.1 z.2 := hdz
        rw [hd']

/-- Partial smooth graph pairs already form a submodule. -/
private theorem partialGraph_eq_closure (S : Set ι) :
    (partialGraph μ S : Set V) = closure (localPairs (μ := μ) S) := by
  classical
  let A : Submodule ℂ V :=
    { carrier := localPairs (μ := μ) Set.univ
      add_mem' := by
        rintro p q ⟨F,hF,hFd⟩ ⟨G,hG,hGd⟩
        obtain ⟨H,hH,hHd⟩ := PointDual.exists_add_test F G
        refine ⟨H, ?_, ?_⟩
        · filter_upwards [Lp.coeFn_add p.fst q.fst, hF, hG] with x ha hf hg
          simpa only [WithLp.add_fst, Pi.add_apply, hH, hf, hg] using ha
        · filter_upwards [Lp.coeFn_add p.snd q.snd, hFd, hGd] with z ha hf hg
          simpa only [Set.mem_univ, ite_eq_left, WithLp.add_snd, Pi.add_apply,
            hHd, hf, hg] using ha
      zero_mem' := by
        obtain ⟨F,hF,hFd⟩ := PointDual.exists_zero_test ι n
        refine ⟨F, ?_, ?_⟩
        · filter_upwards [Lp.coeFn_zero (E := ℂ) (p := 2) (μ := μ)] with q h
          simpa only [WithLp.zero_fst, hF, Pi.zero_apply] using h
        · filter_upwards [Lp.coeFn_zero (E := EuclideanSpace ℂ (Fin n)) (p := 2)
            (μ := μ.prod Measure.count)] with z h
          simpa only [Set.mem_univ, ite_eq_left, WithLp.zero_snd, hFd, Pi.zero_apply] using h
      smul_mem' := by
        rintro c p ⟨F,hF,hFd⟩
        refine ⟨PointDual.scale c F, ?_, ?_⟩
        · filter_upwards [Lp.coeFn_smul c p.fst, hF] with x ha hf
          simpa only [WithLp.smul_fst, Pi.smul_apply, hf, PointDual.scale_val,
            smul_eq_mul] using ha
        · filter_upwards [Lp.coeFn_smul c p.snd, hFd] with z ha hf
          simpa only [Set.mem_univ, ite_eq_left, WithLp.smul_snd, Pi.smul_apply,
            hf, PointDual.scale_grad] using ha }
  let B := A.map (maskPair S).toLinearMap
  have hB : (B : Set V) = localPairs S := localPairs_image S
  have he : Submodule.span ℂ (localPairs (μ := μ) S) = B := by
    rw [← hB, Submodule.span_eq]
  change closure (Submodule.span ℂ (localPairs (μ := μ) S) : Set V) = _
  rw [he, hB]

open Classical in
/-- Approximation by single smooth cylinder pairs with summable squared errors. -/
theorem partial_approximate (S : Set ι) (v : V) (hv : v ∈ partialGraph μ S) :
    ∃ (b : ℕ → V) (a : ℕ → LocalFun ι n),
      (∀ k, (b k).fst =ᵐ[μ] (a k).val) ∧
      (∀ k, (b k).snd =ᵐ[μ.prod Measure.count] fun z =>
        if z.2 ∈ S then (a k).grad z.1 z.2 else 0) ∧
      Summable (fun k => ‖(b k).fst - v.fst‖ ^ 2) ∧
      Summable (fun k => ‖(b k).snd - v.snd‖ ^ 2) := by
  classical
  have hp : v ∈ closure (localPairs (μ := μ) S) := by rwa [← partialGraph_eq_closure (μ := μ)]
  have h (k : ℕ) := Metric.mem_closure_iff.mp hp ((1 / 2 : ℝ) ^ k) (by positivity)
  choose b hb hdist using h
  choose a ha hd using hb
  have hbound (k : ℕ) : ‖b k - v‖ ^ 2 ≤ ((1 / 2 : ℝ) ^ k) := by
    have hk : ‖b k - v‖ ≤ (1 / 2 : ℝ) ^ k := by
      simpa only [dist_eq_norm, norm_sub_rev] using (hdist k).le
    have hone : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    nlinarith [norm_nonneg (b k - v)]
  have hprod (k : ℕ) : ‖b k - v‖ ^ 2 =
      ‖(b k).fst - v.fst‖ ^ 2 + ‖(b k).snd - v.snd‖ ^ 2 :=
    WithLp.prod_norm_sq_eq_of_L2 _
  have hs : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ k) :=
    summable_geometric_of_abs_lt_one (by norm_num)
  refine ⟨b, a, ha, hd, ?_, ?_⟩
  · exact hs.of_nonneg_of_le (fun _ => sq_nonneg _) fun k => by
      linarith [hprod k, hbound k, sq_nonneg ‖(b k).snd - v.snd‖]
  · exact hs.of_nonneg_of_le (fun _ => sq_nonneg _) fun k => by
      linarith [hprod k, hbound k, sq_nonneg ‖(b k).fst - v.fst‖]

/-- Restriction of a partial gradient to any smaller set of labels. -/
theorem partial_mask (S T : Set ι) (hTS : T ⊆ S) (v : V)
    (hv : v ∈ partialGraph μ S) : maskPair T v ∈ partialGraph μ T := by
  classical
  have hp : v ∈ closure (localPairs (μ := μ) S) := by rwa [← partialGraph_eq_closure (μ := μ)]
  refine closure_minimal ?_ ((Submodule.isClosed_topologicalClosure _).preimage
    (maskPair T).continuous) hp
  rintro p ⟨F,hF,hd⟩
  change maskPair T p ∈ partialGraph μ T
  rw [maskPair_apply]
  apply Submodule.le_topologicalClosure
  apply Submodule.subset_span
  refine ⟨F, hF, ?_⟩
  filter_upwards [siteMask_ae T p.snd, hd] with z hz hdz
  by_cases h : z.2 ∈ T
  · simp [hz, h, hdz, hTS h]
  · simp [hz, h]

/-- A partial gradient is zero on the omitted labels. -/
theorem partial_supported (S : Set ι) (v : V) (hv : v ∈ partialGraph μ S) :
    siteMask S v.snd = v.snd := by
  classical
  have hp : v ∈ closure (localPairs (μ := μ) S) := by rwa [← partialGraph_eq_closure (μ := μ)]
  have hcl : IsClosed {v : V | siteMask S v.snd = v.snd} :=
    isClosed_eq ((siteMask S).continuous.comp (WithLp.sndL 2 ℂ _ _).continuous)
      (WithLp.sndL 2 ℂ _ _).continuous
  refine closure_minimal ?_ hcl hp
  rintro p ⟨F,hF,hd⟩
  apply Lp.ext
  filter_upwards [siteMask_ae S p.snd, hd] with z hz hdz
  by_cases h : z.2 ∈ S <;> simp [hz, hdz, h]

omit [Countable ι] [MeasurableSingletonClass ι] [IsFiniteMeasure μ] in
/-- The full gradient equals the partial gradient with every label retained. -/
theorem partial_univ : partialGraph μ Set.univ = gradGraph μ := by
  classical
  simp only [partialGraph, gradGraph, Set.mem_univ, ite_eq_left]

omit [IsFiniteMeasure μ] in
/-- The two complementary masks add to the original form. -/
theorem mask_compl (S : Set ι) (d : FormL2 μ) :
    siteMask S d + siteMask Sᶜ d = d := by
  classical
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (siteMask S d) (siteMask Sᶜ d),
    siteMask_ae S d, siteMask_ae Sᶜ d] with z hz h₁ h₂
  rw [hz, Pi.add_apply, h₁, h₂]
  by_cases h : z.2 ∈ S <;> simp [h]

omit [IsFiniteMeasure μ] in
/-- Label masks are self-adjoint. -/
theorem mask_inner (S : Set ι) (a d : FormL2 μ) :
    ⟪siteMask S a, d⟫_ℂ = ⟪a, siteMask S d⟫_ℂ := by
  classical
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [siteMask_ae S a, siteMask_ae S d] with z ha hd
  rw [ha, hd]
  by_cases h : z.2 ∈ S <;> simp [h]

/-- The adjoint of a regional gradient agrees with the full adjoint on regional forms. -/
theorem partial_adjoint_full (S : Set ι) (a : FormL2 μ) (z : FunL2 μ)
    (ha : siteMask S a = a) (hadj : GraphAdjoint (partialGraph μ S) a z) :
    GraphAdjoint (gradGraph μ) a z := by
  intro p hp
  have hg := partial_mask Set.univ S (Set.subset_univ _) p ((partial_univ (μ := μ)).symm ▸ hp)
  have h := hadj _ hg
  rw [maskPair_apply] at h
  change ⟪z,p.fst⟫_ℂ = ⟪a,siteMask S p.snd⟫_ℂ at h
  rwa [← mask_inner, ha] at h

end SigmaModel.WaveLayer

