module

public import SigmaModel.Statements.FormCalc.Operators
public import SigmaModel.Proofs.FormCalc.Partial.Indicator
public import SigmaModel.Proofs.Field.Dual.Conditional
public import SigmaModel.Proofs.Field.Dual.Tests
public import SigmaModel.Proofs.Model.Closable.Core

/-!
# Smooth cylinders and restriction for PartialGraphClosed

Bounded restriction of the full gradient graph and the smooth partial core
at L7400–L7407. The cylinder-space argument adapts
SigmaModel/Proofs/Bg/Forms/GradientFibre/LocalCore.lean.
-/

public section

open MeasureTheory Filter
open scoped ENNReal

namespace SigmaModel.FormCalc.PartialGraphClosed

variable {ι : Type*} [MeasurableSpace ι] {n : ℕ} {μ : Measure (Config ι n)}

local notation "V" => WithLp 2 (FunL2 μ × FormL2 μ)
local notation "pair" => WithLp.toLp 2

open Classical in
private def localPairs (S : Set ι) : Set V :=
  {p | ∃ F : LocalFun ι n, p.fst =ᵐ[μ] F.val ∧
    p.snd =ᵐ[μ.prod Measure.count] fun z => if z.2 ∈ S then F.grad z.1 z.2 else 0}

private theorem partial_eq_closure (S : Set ι) :
    (partialGraph μ S : Set V) = closure (localPairs (μ := μ) S) := by
  classical
  let A : Submodule ℂ V :=
    { carrier := localPairs S
      add_mem' := by
        rintro p q ⟨F, hF, hdF⟩ ⟨G, hG, hdG⟩
        obtain ⟨H, hH, hdH⟩ := PointDual.exists_add_test F G
        refine ⟨H, ?_, ?_⟩
        · filter_upwards [Lp.coeFn_add p.fst q.fst, hF, hG] with x ha hf hg
          simpa only [WithLp.add_fst, Pi.add_apply, hH, hf, hg] using ha
        · filter_upwards [Lp.coeFn_add p.snd q.snd, hdF, hdG] with z ha hf hg
          simp only [WithLp.add_snd, Pi.add_apply] at ha ⊢
          rw [ha, hf, hg, hdH]
          split <;> simp
      zero_mem' := by
        obtain ⟨F, hF, hdF⟩ := PointDual.exists_zero_test ι n
        refine ⟨F, ?_, ?_⟩
        · filter_upwards [Lp.coeFn_zero (E := ℂ) (p := 2) (μ := μ)] with q h
          simpa only [WithLp.zero_fst, hF, Pi.zero_apply] using h
        · filter_upwards [Lp.coeFn_zero (E := EuclideanSpace ℂ (Fin n)) (p := 2)
            (μ := μ.prod Measure.count)] with z h
          simp only [WithLp.zero_snd, hdF, ite_self]
          exact h
      smul_mem' := by
        rintro c p ⟨F, hF, hdF⟩
        refine ⟨PointDual.scale c F, ?_, ?_⟩
        · filter_upwards [Lp.coeFn_smul c p.fst, hF] with x ha hf
          simpa only [WithLp.smul_fst, Pi.smul_apply, hf, PointDual.scale_val,
            smul_eq_mul] using ha
        · filter_upwards [Lp.coeFn_smul c p.snd, hdF] with z ha hf
          simp only [WithLp.smul_snd, Pi.smul_apply] at ha ⊢
          rw [ha, hf, PointDual.scale_grad]
          split <;> simp }
  change closure (Submodule.span ℂ (localPairs (μ := μ) S) : Set V) = _
  change closure (Submodule.span ℂ (A : Set V) : Set V) = closure (A : Set V)
  rw [Submodule.span_eq]

/-- Keeping all labels recovers the full gradient. -/
theorem univ_eq : partialGraph μ Set.univ = gradGraph μ := by
  classical
  simp only [partialGraph, gradGraph, Set.mem_univ, ite_eq_left]

variable [Countable ι] [MeasurableSingletonClass ι]

private noncomputable def mask (S : Set ι) : FormL2 μ →L[ℂ] FormL2 μ :=
  lpIndicator (Prod.snd ⁻¹' S) (measurable_snd (Set.to_countable S).measurableSet)

open Classical in
private theorem mask_ae (S : Set ι) (d : FormL2 μ) :
    mask S d =ᵐ[μ.prod Measure.count] fun z => if z.2 ∈ S then d z else 0 :=
  lpIndicator_ae _ _ d

private noncomputable def maskPair (S : Set ι) : V →L[ℂ] V :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ (FunL2 μ) (FormL2 μ)).symm.toContinuousLinearMap.comp
    ((WithLp.fstL 2 ℂ _ _).prod ((mask S).comp (WithLp.sndL 2 ℂ _ _)))

private theorem maskPair_apply (S : Set ι) (v : V) :
    maskPair S v = pair (v.fst, mask S v.snd) := rfl

/-- Restricting the gradient of a graph-domain function gives a partial graph element. -/
theorem restrict_graph (S : Set ι) (F : FunL2 μ) (d dS : FormL2 μ)
    (h : pair (F, d) ∈ gradGraph μ)
    (hd : ∀ᵐ z ∂μ.prod Measure.count,
      dS z = open Classical in if z.2 ∈ S then d z else 0) :
    pair (F, dS) ∈ partialGraph μ S := by
  classical
  have he : mask S d = dS := Lp.ext ((mask_ae S d).trans (Filter.EventuallyEq.symm hd))
  have hp : pair (F, d) ∈ closure (localPairs (μ := μ) Set.univ) := by
    rwa [← partial_eq_closure, univ_eq]
  have hc : IsClosed ((maskPair S) ⁻¹' (partialGraph μ S : Set V)) :=
    (Submodule.isClosed_topologicalClosure _).preimage (maskPair S).continuous
  have hm := closure_minimal (s := localPairs (μ := μ) Set.univ)
    (t := (maskPair S) ⁻¹' (partialGraph μ S : Set V)) (by
      rintro p ⟨a, ha, hda⟩
      change maskPair S p ∈ partialGraph μ S
      rw [maskPair_apply]
      apply Submodule.le_topologicalClosure
      apply Submodule.subset_span
      refine ⟨a, ha, ?_⟩
      filter_upwards [mask_ae S p.snd, hda] with z hz hdz
      simp [hz, hdz]) hc hp
  change maskPair S (pair (F, d)) ∈ partialGraph μ S at hm
  simpa only [maskPair_apply, WithLp.toLp_fst, WithLp.toLp_snd, he] using hm

/-- The partial graph has dense domain under any finite spin law. -/
theorem dense_domain [IsFiniteMeasure μ] (S : Set ι) :
    Dense {f : FunL2 μ | ∃ d : FormL2 μ, pair (f, d) ∈ partialGraph μ S} :=
  (ModelClosable.dense_domain μ).mono (by
    rintro f ⟨d, hd⟩
    exact ⟨mask S d, restrict_graph S f d _ hd (mask_ae S d)⟩)

/-- Every element of the partial graph has zero one-form components at omitted sites. -/
theorem supported (S : Set ι) (p : V) (hp : p ∈ partialGraph μ S) :
    ∀ᵐ z ∂μ.prod Measure.count, z.2 ∉ S → p.snd z = 0 := by
  classical
  have hc : IsClosed {v : V | mask S v.snd = v.snd} :=
    isClosed_eq ((mask S).continuous.comp (WithLp.sndL 2 ℂ _ _).continuous)
      (WithLp.sndL 2 ℂ _ _).continuous
  have hp' : p ∈ closure (localPairs (μ := μ) S) := by rwa [← partial_eq_closure]
  have he : mask S p.snd = p.snd := closure_minimal (by
    rintro v ⟨a, ha, hd⟩
    change mask S v.snd = v.snd
    apply Lp.ext
    filter_upwards [mask_ae S v.snd, hd] with z hz hdz
    by_cases h : z.2 ∈ S <;> simp [hz, hdz, h]) hc hp'
  filter_upwards [mask_ae S p.snd] with z hz hzS
  simpa [he, hzS] using hz

omit [Countable ι] [MeasurableSingletonClass ι] in
open Classical in
/-- Approximate a partial graph element by cylinders with summable squared errors. -/
theorem approximate (S : Set ι) (p : V) (hp : p ∈ partialGraph μ S) :
    ∃ (b : ℕ → V) (a : ℕ → LocalFun ι n),
      (∀ k, (b k).fst =ᵐ[μ] (a k).val) ∧
      (∀ k, (b k).snd =ᵐ[μ.prod Measure.count] fun z =>
        if z.2 ∈ S then (a k).grad z.1 z.2 else 0) ∧
      Summable (fun k => ‖(b k).fst - p.fst‖ ^ 2) ∧
      Summable (fun k => ‖(b k).snd - p.snd‖ ^ 2) := by
  classical
  have hcl : p ∈ closure (localPairs (μ := μ) S) := by rwa [← partial_eq_closure]
  have h (k : ℕ) := Metric.mem_closure_iff.mp hcl ((1 / 2 : ℝ) ^ k) (by positivity)
  choose b hb hdist using h
  choose a ha hd using hb
  have hbound (k : ℕ) : ‖b k - p‖ ^ 2 ≤ ((1 / 2 : ℝ) ^ k) := by
    have hk : ‖b k - p‖ ≤ (1 / 2 : ℝ) ^ k := by
      simpa only [dist_eq_norm, norm_sub_rev] using (hdist k).le
    have hone : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    nlinarith [norm_nonneg (b k - p)]
  have hprod (k : ℕ) : ‖b k - p‖ ^ 2 =
      ‖(b k).fst - p.fst‖ ^ 2 + ‖(b k).snd - p.snd‖ ^ 2 :=
    WithLp.prod_norm_sq_eq_of_L2 _
  have hs : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ k) :=
    summable_geometric_of_abs_lt_one (by norm_num)
  refine ⟨b, a, ha, hd, ?_, ?_⟩
  · exact hs.of_nonneg_of_le (fun _ => sq_nonneg _) fun k => by
      linarith [hprod k, hbound k, sq_nonneg ‖(b k).snd - p.snd‖]
  · exact hs.of_nonneg_of_le (fun _ => sq_nonneg _) fun k => by
      linarith [hprod k, hbound k, sq_nonneg ‖(b k).fst - p.fst‖]

end SigmaModel.FormCalc.PartialGraphClosed
