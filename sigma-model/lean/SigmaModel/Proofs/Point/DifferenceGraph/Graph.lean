module

public import SigmaModel.Proofs.Point.DifferenceGraph.Bounds
public import SigmaModel.Proofs.Point.DifferenceGraph.Synthesis

/-! Smooth graph approximation for RangeDifferenceGraph (L7429–L7431).
The product averages preserve each of the rotation derivatives in the weak sense,
and the finite-support tangent synthesis passes to the ambient closed graph. -/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace SigmaModel.DifferenceGraph

open Bg

noncomputable section

variable {n t w : ℕ} {μ : Measure (Config (Site t w) n)} [IsProbabilityMeasure μ]
  {Q : Finset (Site t w)}

local notation "margLaw" => marginal Q μ
local notation "area" => productUnif Q n

/-- Smooth a marginal class with respect to product area and lift it back. -/
def approxClass [IsFiniteMeasure area] (h : ComparableMeasures margLaw area)
    (o : Sph n) (ε : ℝ) (F : Lp ℂ 2 margLaw) : FunL2 μ :=
  liftClass Q (h.backward (averageClass o ε (h.forward F)))

omit [IsProbabilityMeasure μ] in
theorem approxClass_ae [IsFiniteMeasure area] (h : ComparableMeasures margLaw area)
    (o : Sph n) (ε : ℝ) (F : Lp ℂ 2 margLaw) :
    approxClass h o ε F =ᵐ[μ] fun q =>
      smoothAverage o ε (h.forward F) (ambientConfig (Q.restrict q)) := by
  have hr := restrict_preserving (μ := μ) Q
  have he := (h.backward_ae (averageClass o ε (h.forward F))).trans
    ((Measure.absolutelyContinuous_of_le_smul h.le).ae_eq
      (averageClass_ae o ε (h.forward F)))
  unfold approxClass
  refine (liftClass_ae Q _).trans ?_
  exact ae_of_ae_map (μ := μ) hr.measurable.aemeasurable
    (show ∀ᵐ q ∂μ.map Q.restrict, h.backward (averageClass o ε (h.forward F)) q =
      smoothAverage o ε (h.forward F) (ambientConfig q) by rw [hr.map_eq]; exact he)

omit [IsProbabilityMeasure μ] in
theorem approxClass_tendsto [IsProbabilityMeasure area] (h : ComparableMeasures margLaw area)
    (o : Sph n) (hn : 0 < n) (ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k)
    (hε' : ∀ k, ε k ≤ 1 / 2) (hε0 : Tendsto ε atTop (𝓝 0)) (F : Lp ℂ 2 margLaw) :
    Tendsto (fun k => approxClass h o (ε k) F) atTop (𝓝 (liftClass Q F)) := by
  have ht := averageClass_tendsto o hn ε hε hε' hε0 (h.forward F)
  have hb := h.backward.continuous.tendsto (h.forward F) |>.comp ht
  have hl := (liftClass Q).continuous.tendsto (h.backward (h.forward F)) |>.comp hb
  simpa only [approxClass, Function.comp_def, h.backward_forward] using hl

/-- Include the exterior sites in the finite marginal. -/
@[expose] def extSite (I N : Finset (Site t w)) (y : N) : (I ∪ N : Finset (Site t w)) :=
  ⟨y.val, Finset.mem_union_right I y.property⟩

private theorem graph_smooth (I N : Finset (Site t w)) (hIN : Disjoint I N)
    [IsFiniteMeasure (productUnif (I ∪ N : Finset (Site t w)) n)]
    (h : ComparableMeasures (marginal (I ∪ N) μ) (productUnif (I ∪ N : Finset _) n))
    (o : Sph n) (ε : ℝ) (F : Lp ℂ 2 (marginal (I ∪ N) μ))
    (D : N → RotPlane n → Lp ℂ 2 (marginal (I ∪ N) μ))
    (hder : ∀ y τ q, fderiv ℝ (smoothAverage o ε (h.forward F)) (ambientConfig q)
        (Pi.single (extSite I N y) (planeGenerator τ (q (extSite I N y) : Amb n))) =
      smoothAverage o ε (h.forward (D y τ)) (ambientConfig q)) :
    WithLp.toLp 2 (approxClass h o ε F,
      synthClass N (fun y τ => approxClass h o ε (D y τ))) ∈
      FormCalc.partialGraph μ (I : Set (Site t w))ᶜ := by
  classical
  let Q := I ∪ N
  let G : LocalFun (Site t w) n :=
    ⟨Q, smoothAverage o ε (h.forward F),
      smoothAverage_smooth o ε ((Lp.memLp (h.forward F)).integrable (by norm_num))⟩
  apply Submodule.le_topologicalClosure
  apply Submodule.subset_span
  refine ⟨G, approxClass_ae h o ε F, ?_⟩
  have ha : ∀ᵐ q ∂μ, ∀ y : N, ∀ τ, approxClass h o ε (D y τ) q =
      smoothAverage o ε (h.forward (D y τ)) (ambientConfig (Q.restrict q)) := by
    rw [ae_all_iff]
    intro y
    rw [ae_all_iff]
    intro τ
    exact approxClass_ae h o ε (D y τ)
  filter_upwards [synthClass_ae N (fun y τ => approxClass h o ε (D y τ)),
    (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := Measure.count)).ae ha] with z hz ha'
  change synthClass N (fun y τ => approxClass h o ε (D y τ)) z = _
  rw [hz]
  by_cases hy : z.2 ∈ N
  · let y : N := ⟨z.2, hy⟩
    have hni : z.2 ∉ I := fun hi => Finset.disjoint_left.mp hIN hi hy
    simp only [Set.mem_compl_iff, Finset.mem_coe, hni, not_false_eq_true, ite_true]
    rw [synthField_in N _ z.1 y]
    have hg := local_grad_synth G z.1 (extSite I N y)
    change _ = G.grad z.1 (extSite I N y)
    rw [hg]
    congr 1
    funext τ
    rw [ha' y τ]
    exact (hder y τ (Q.restrict z.1)).symm
  · rw [synthField_out N _ z.1 z.2 hy]
    by_cases hi : z.2 ∈ I
    · simp [hi]
    · have hq : z.2 ∉ G.sites := by simp [G, Q, hi, hy]
      simp only [Set.mem_compl_iff, Finset.mem_coe, hi, not_false_eq_true, ite_true]
      ext i
      simp [LocalFun.grad, LocalFun.ambGrad, hq]

/-- Membership of the partial gradient graph from the weak rotation derivatives. -/
theorem graph_of_weak_derivatives (I N : Finset (Site t w)) (hIN : Disjoint I N)
    (hn : 0 < n) [IsProbabilityMeasure (productUnif (I ∪ N : Finset (Site t w)) n)]
    (h : ComparableMeasures (marginal (I ∪ N) μ) (productUnif (I ∪ N : Finset _) n))
    (F : Lp ℂ 2 (marginal (I ∪ N) μ))
    (D : N → RotPlane n → Lp ℂ 2 (marginal (I ∪ N) μ))
    (hder : ∀ (o : Sph n) (ε : ℝ), 0 < ε → ε ≤ 1 / 2 → ∀ y τ q,
      fderiv ℝ (smoothAverage o ε (h.forward F)) (ambientConfig q)
        (Pi.single (extSite I N y) (planeGenerator τ (q (extSite I N y) : Amb n))) =
      smoothAverage o ε (h.forward (D y τ)) (ambientConfig q)) :
    WithLp.toLp 2 (liftClass (I ∪ N) F,
      synthClass N (fun y τ => liftClass (I ∪ N) (D y τ))) ∈
      FormCalc.partialGraph μ (I : Set (Site t w))ᶜ := by
  let o : Sph n := ⟨EuclideanSpace.single (⟨0, hn⟩ : Fin n) 1, by simp⟩
  let ε (k : ℕ) : ℝ := ((k : ℝ) + 2)⁻¹
  have hε (k : ℕ) : 0 < ε k := by dsimp [ε]; positivity
  have hε' (k : ℕ) : ε k ≤ 1 / 2 := by
    dsimp [ε]
    rw [← one_div ((k : ℝ) + 2)]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hε0 : Tendsto ε atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
  let G := FormCalc.partialGraph μ (I : Set (Site t w))ᶜ
  have hs : IsClosed (G : Set (RangeState μ)) := Submodule.isClosed_topologicalClosure _
  have hf := approxClass_tendsto h o hn ε hε hε' hε0 F
  have hd := synthClass_tendsto N (fun k y τ => approxClass h o (ε k) (D y τ))
    (fun y τ => liftClass (I ∪ N) (D y τ))
    (fun y τ => approxClass_tendsto h o hn ε hε hε' hε0 (D y τ))
  have hc := (WithLp.prodContinuousLinearEquiv 2 ℝ (FunL2 μ) (FormL2 μ)).symm.continuous
  have hlim := (hc.tendsto (liftClass (I ∪ N) F,
    synthClass N (fun y τ => liftClass (I ∪ N) (D y τ)))).comp (hf.prodMk_nhds hd)
  exact hs.mem_of_tendsto hlim (.of_forall fun k =>
    graph_smooth I N hIN h o (ε k) F D (hder o (ε k) (hε k) (hε' k)))

end

end SigmaModel.DifferenceGraph


