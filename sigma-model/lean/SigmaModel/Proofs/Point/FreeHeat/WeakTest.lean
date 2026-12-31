module

public import SigmaModel.Proofs.Bg.Forms.GradientFibre.LocalCore
public import SigmaModel.Proofs.Point.FreeHeat.WeightedTest
public import SigmaModel.Proofs.Point.FreeHeat.Drift

/-! Testing the gradient adjoint on cylinders, for PointFreeGenerator (L213–L225). -/

public section

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace SigmaModel.FreeHeat

open Bg

noncomputable section

variable {ι : Type} {n : ℕ} [Countable ι] [MeasurableSpace ι]
  [MeasurableSingletonClass ι] {ν : Measure (Config ι n)} [IsFiniteMeasure ν]

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] in
private theorem val_memLp (F : LocalFun ι n) : MemLp F.val 2 ν :=
  (PointDual.continuous_val F).memLp_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private theorem grad_memLp (F : LocalFun ι n) :
    MemLp (fun z : Config ι n × ι => F.grad z.1 z.2) 2 (ν.prod Measure.count) := by
  classical
  let S : Set (Config ι n × ι) := Set.univ ×ˢ (F.sites : Set ι)
  have hS : MeasurableSet S := MeasurableSet.univ.prod F.sites.measurableSet
  have hmass : (ν.prod Measure.count) S < ⊤ := by
    rw [show S = Set.univ ×ˢ (F.sites : Set ι) from rfl, Measure.prod_prod,
      Measure.count_apply_finset]
    exact ENNReal.mul_lt_top (measure_lt_top _ _) (ENNReal.natCast_lt_top _)
  let : IsFiniteMeasure ((ν.prod Measure.count).restrict S) := ⟨by simpa using hmass⟩
  have hm : Measurable (fun z : Config ι n × ι => F.grad z.1 z.2) :=
    measurable_from_prod_countable_left fun x => (PointDual.continuous_grad F x).measurable
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_finsetSum F.sites fun x _ => (PointDual.continuous_grad F x).norm).continuousOn
  have hB (q : Config ι n) (x : ι) : ‖F.grad q x‖ ≤ |C| := by
    by_cases hx : x ∈ F.sites
    · exact (Finset.single_le_sum (fun y _ => norm_nonneg (F.grad q y)) hx).trans
        ((le_abs_self _).trans ((hC q trivial).trans (le_abs_self _)))
    · have hz : F.grad q x = 0 := by ext i; simp [LocalFun.grad, LocalFun.ambGrad, hx]
      simp [hz]
  have hLp := MemLp.of_bound (μ := (ν.prod Measure.count).restrict S) (p := 2)
    hm.aestronglyMeasurable |C| (.of_forall fun p => hB p.1 p.2)
  refine (memLp_congr_ae (.of_forall fun p => ?_)).mp
    ((memLp_indicator_iff_restrict hS).2 hLp)
  by_cases hp : p.2 ∈ F.sites
  · exact Set.indicator_of_mem (show p ∈ S from ⟨trivial, hp⟩) _
  · rw [Set.indicator_of_notMem (show p ∉ S from fun h => hp h.2)]
    ext i
    simp [LocalFun.grad, LocalFun.ambGrad, hp]

/-- A smooth cylinder and its gradient supply a pair of L² classes. -/
theorem exists_local_pair (F : LocalFun ι n) :
    ∃ (f : FunL2 ν) (d : FormL2 ν), (f =ᵐ[ν] F.val) ∧
      (d =ᵐ[ν.prod Measure.count] fun z => F.grad z.1 z.2) ∧
      WithLp.toLp 2 (f, d) ∈ gradGraph ν := by
  let f := (val_memLp (ν := ν) F).toLp _
  let d := (grad_memLp (ν := ν) F).toLp _
  refine ⟨f, d, (val_memLp F).coeFn_toLp, (grad_memLp F).coeFn_toLp, ?_⟩
  exact Submodule.le_topologicalClosure _ (Submodule.subset_span
    ⟨F, (val_memLp F).coeFn_toLp, (grad_memLp F).coeFn_toLp⟩)

omit [Countable ι] [MeasurableSingletonClass ι] [IsFiniteMeasure ν] in
/-- The closed gradient adjoint follows from the weak equation on its cylinder core. -/
theorem adjoint_of_local {d : FormL2 ν} {v : FunL2 ν}
    (h : ∀ (F : LocalFun ι n) (f : FunL2 ν) (e : FormL2 ν),
      (f =ᵐ[ν] F.val) → (e =ᵐ[ν.prod Measure.count] fun z => F.grad z.1 z.2) →
      ⟪v, f⟫_ℂ = ⟪d, e⟫_ℂ) : GraphAdjoint (gradGraph ν) d v := by
  intro p hp
  rw [← SetLike.mem_coe, gradGraph_eq_closure_local] at hp
  let S : Set (WithLp 2 (FunL2 ν × FormL2 ν)) :=
    {w | ⟪v, w.fst⟫_ℂ = ⟪d, w.snd⟫_ℂ}
  have hs : IsClosed S := isClosed_eq
    (continuous_const.inner (WithLp.fstL 2 ℂ _ _).continuous)
    (continuous_const.inner (WithLp.sndL 2 ℂ _ _).continuous)
  have hsub : {w : WithLp 2 (FunL2 ν × FormL2 ν) | ∃ F : LocalFun ι n,
      w.fst =ᵐ[ν] F.val ∧ w.snd =ᵐ[ν.prod Measure.count] fun z => F.grad z.1 z.2} ⊆ S := by
    rintro w ⟨F, hf, he⟩
    exact h F _ _ hf he
  exact closure_minimal hsub hs hp

/-- Tangentiality of every gradient in the finite closed graph. -/
theorem gradient_tangent [Fintype ι] (hn : 0 < n) {f : FunL2 ν} {d : FormL2 ν}
    (hd : WithLp.toLp 2 (f, d) ∈ gradGraph ν) :
    ∀ᵐ q ∂ν, ∀ x : ι, (∑ k : Fin n, ((q x : Amb n) k : ℂ) * d (q, x) k) = 0 := by
  obtain ⟨T, rfl, _⟩ := (Bg.Penalty.gradient_mem_iff f d).mp hd
  have ha := Measure.ae_ae_of_ae_prod (Bg.Penalty.siteEmbedding_ae T)
  filter_upwards [T.property, ha] with q hq he x
  have he' := Measure.ae_count_iff.mp he x
  simp_rw [he']
  let k : Fin n := ⟨0, hn⟩
  have h := hq.2 (fun _ => (x, k)) 0 x
  have hu (j : Fin n) : Function.update (fun _ : Fin 1 => (x, k)) 0 (x, j) =
      fun _ => (x, j) := by
    funext l
    fin_cases l
    simp
  simp_rw [hu] at h
  exact h

end

end SigmaModel.FreeHeat
