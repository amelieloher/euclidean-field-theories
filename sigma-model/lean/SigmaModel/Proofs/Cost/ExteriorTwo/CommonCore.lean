module

public import SigmaModel.Proofs.Cost.ExteriorTwo.BoxCore
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! The joint smooth core can be chosen independently of the exterior (L4840). -/

public section

open MeasureTheory Set
open scoped InnerProductSpace

namespace SigmaModel.CostExteriorTwo

open Bg FormCalc FibreFields

variable {𝕜 : Type} [RCLike 𝕜] {n t w p : ℕ}

noncomputable section

private abbrev TrialSpace (Q : Finset (Site t w)) (n p : ℕ) (𝕜 : Type) [RCLike 𝕜] :=
  C(Config Q n, Arr 𝕜 Q n (p + 1)) ×
    (C(Config (Site t w) n × Config Q n, Arr 𝕜 Q n p) ×
      C(Config Q n, Arr 𝕜 Q n (p + 1 + 1)))

private def continuousTrial (β : ℝ) (Q : Finset (Site t w)) (sp : Q → ℝ)
    (a : Smooth 𝕜 Q n (p + 1)) : TrialSpace Q n p 𝕜 :=
  (⟨fun q => arr (a.val q), continuous_arr.comp
      (SmoothFormClass.proof 𝕜 Q n (p + 1) a sp).2.1⟩,
    ⟨fun z => arr (a.codiff (boxPotential β Q z.1) sp z.2),
      continuous_arr.comp (continuous_boxCodiff β Q sp a)⟩,
    ⟨fun q => arr (a.ext sp q), by
      rw [← Smooth.val_d]
      exact continuous_arr.comp (SmoothFormClass.proof 𝕜 Q n (p + 1 + 1) (a.d sp) sp).2.1⟩)

private theorem cls_eq_projection {ι : Type} [Fintype ι] {d : ℕ}
    (ν : Measure (Config ι n)) [IsFiniteMeasure ν]
    (f : C(Config ι n, Arr 𝕜 ι n d)) (W : Config ι n → Idx ι n d → 𝕜)
    (h : ∀ q, f q = arr (W q)) :
    cls ν W = (formSpace 𝕜 ν d).orthogonalProjectionOnto (ContinuousMap.toLp 2 ν 𝕜 f) := by
  have hae : f =ᵐ[ν] fun q => arr (W q) := Filter.Eventually.of_forall h
  have hm : MemLp (fun q => arr (W q)) 2 ν :=
    (memLp_congr_ae hae).1 (ContinuousMap.memLp (p := 2) ν 𝕜 f)
  rw [cls, dite_eq_left hm]
  congr 1
  apply Lp.ext
  exact hm.coeFn_toLp.trans (hae.symm.trans (ContinuousMap.coeFn_toLp ν f).symm)

private def toTrial (β : ℝ) (Q : Finset (Site t w)) (η : Config (Site t w) n)
    [IsFiniteMeasure (condLaw β Q η)] (f : TrialSpace Q n p 𝕜) :
    WithLp 2 (FormSp 𝕜 (condLaw β Q η) (p + 1) × PairSp 𝕜 (condLaw β Q η) p) :=
  let ν := condLaw β Q η
  WithLp.toLp 2
    ((formSpace 𝕜 ν (p + 1)).orthogonalProjectionOnto (ContinuousMap.toLp 2 ν 𝕜 f.1),
      WithLp.toLp 2 ((formSpace 𝕜 ν p).orthogonalProjectionOnto
          (ContinuousMap.toLp 2 ν 𝕜 (f.2.1.comp ⟨fun q => (η, q),
            continuous_const.prodMk continuous_id⟩)),
        (formSpace 𝕜 ν (p + 1 + 1)).orthogonalProjectionOnto
          (ContinuousMap.toLp 2 ν 𝕜 f.2.2)))

private theorem continuous_toTrial (β : ℝ) (Q : Finset (Site t w)) (η : Config (Site t w) n)
    [IsFiniteMeasure (condLaw β Q η)] : Continuous (toTrial (𝕜 := 𝕜) (p := p) β Q η) := by
  let ν := condLaw β Q η
  have hproj (d : ℕ) :
      Continuous fun f : C(Config Q n, Arr 𝕜 Q n d) =>
        (formSpace 𝕜 ν d).orthogonalProjectionOnto (ContinuousMap.toLp 2 ν 𝕜 f) :=
    (formSpace 𝕜 ν d).orthogonalProjectionOnto.continuous.comp
      (ContinuousMap.toLp 2 ν 𝕜).continuous
  apply (WithLp.prodContinuousLinearEquiv 2 𝕜 _ _).symm.continuous.comp
  apply (hproj (p + 1) |>.comp continuous_fst).prodMk
  apply (WithLp.prodContinuousLinearEquiv 2 𝕜 _ _).symm.continuous.comp
  refine ((hproj p).comp ?_).prodMk ((hproj (p + 1 + 1)).comp
    (continuous_snd.comp continuous_snd))
  let e : C(Config Q n, Config (Site t w) n × Config Q n) :=
    ⟨fun q => (η, q), continuous_const.prodMk continuous_id⟩
  exact (ContinuousMap.compCLM 𝕜 (Arr 𝕜 Q n p) e).continuous.comp
    (continuous_fst.comp continuous_snd)

private theorem toTrial_eq (β : ℝ) (Q : Finset (Site t w)) (sp : Q → ℝ)
    (η : Config (Site t w) n) [IsFiniteMeasure (condLaw β Q η)]
    (a : Smooth 𝕜 Q n (p + 1)) :
    toTrial β Q η (continuousTrial β Q sp a) = boxTrial β Q sp a η := by
  apply WithLp.ofLp_injective 2
  refine Prod.ext (cls_eq_projection _ _ _ (fun _ => rfl)).symm ?_
  apply WithLp.ofLp_injective 2
  exact Prod.ext (cls_eq_projection _ _ _ (fun _ => rfl)).symm
    (cls_eq_projection _ _ _ (fun _ => rfl)).symm

private theorem smooth_dense (hn : 2 ≤ n) (β : ℝ) (Q : Finset (Site t w)) (sp : Q → ℝ)
    (η : Config (Site t w) n) :
    (hodgeGraph 𝕜 (condLaw β Q η) sp p : Set _) ⊆
      closure (range fun a : Smooth 𝕜 Q n (p + 1) => boxTrial β Q sp a η) := by
  intro P hP
  obtain ⟨c, hc⟩ := (LawInstances.proof n t w (by omega) β).1 Q η
  let U := boxPotential β Q η
  have hlaw : condLaw β Q η = expLaw fun u => U u + c := by
    simpa [U, boxPotential] using hc (fun _ => 0) continuous_const
  have hs : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun u => U u + c) :=
    (boxPotential_smooth β Q η).add contDiff_const
  rw [Metric.mem_closure_iff]
  intro ε hε
  have ha : ∃ a : Smooth 𝕜 Q n (p + 1),
      ‖P.fst - cls (condLaw β Q η) a.val‖ < ε / 2 ∧
      ‖P.snd.fst - cls (condLaw β Q η) (a.codiff U sp)‖ < ε / 2 ∧
      ‖P.snd.snd - cls (condLaw β Q η) (a.ext sp)‖ < ε / 2 := by
    have h : ∀ a : Smooth 𝕜 Q n (p + 1),
        a.codiff (fun u => U u + c) sp = a.codiff U sp := by
      intro a
      funext q I
      simp only [Smooth.codiff, fderiv_add_const]
    simp_rw [← h]
    generalize hν : condLaw β Q η = ν at P hP hlaw ⊢
    clear hν
    subst ν
    exact FormCore.proof 𝕜 Q n p hn _ hs sp P.fst P.snd.fst P.snd.snd
      hP.1 hP.2 (ε / 2) (by positivity)
  obtain ⟨a, ha, hb, hd⟩ := ha
  refine ⟨boxTrial β Q sp a η, mem_range_self a, ?_⟩
  rw [dist_eq_norm]
  have he : ‖P - boxTrial β Q sp a η‖ ^ 2 < ε ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2 (P - _).snd]
    simp only [WithLp.sub_fst, WithLp.sub_snd]
    change ‖P.fst - cls (condLaw β Q η) a.val‖ ^ 2 +
      (‖P.snd.fst - cls (condLaw β Q η) (a.codiff U sp)‖ ^ 2 +
        ‖P.snd.snd - cls (condLaw β Q η) (a.ext sp)‖ ^ 2) < ε ^ 2
    have hbound (x : ℝ) (hx : 0 ≤ x) (h : x < ε / 2) : x ^ 2 ≤ (ε / 2) ^ 2 := by
      gcongr
    linarith only [hbound _ (norm_nonneg _) ha, hbound _ (norm_nonneg _) hb,
      hbound _ (norm_nonneg _) hd, sq_pos_of_pos hε]
  nlinarith [norm_nonneg (P - boxTrial β Q sp a η)]

/-- One sequence of smooth forms is dense in the conditional joint graph for every exterior. -/
theorem exists_common_hodge_core (hn : 2 ≤ n) (β : ℝ) (Q : Finset (Site t w)) (sp : Q → ℝ) :
    ∃ a : ℕ → Smooth 𝕜 Q n (p + 1), ∀ η : Config (Site t w) n,
      (hodgeGraph 𝕜 (condLaw β Q η) sp p : Set _) ⊆
        closure (range fun k => boxTrial β Q sp (a k) η) := by
  classical
  let : SecondCountableTopology (Config (Site t w) n) := inferInstance
  let : SecondCountableTopology (Config Q n) := inferInstance
  let : SecondCountableTopology 𝕜 := inferInstance
  let : SecondCountableTopology C(Config Q n, Arr 𝕜 Q n (p + 1)) := inferInstance
  let : SecondCountableTopology C(Config Q n, Arr 𝕜 Q n (p + 1 + 1)) := inferInstance
  let : SecondCountableTopology C(Config (Site t w) n × Config Q n, Arr 𝕜 Q n p) :=
    inferInstance
  let : SecondCountableTopology (TrialSpace Q n p 𝕜) := inferInstance
  let S := range (continuousTrial (𝕜 := 𝕜) (n := n) (p := p) β Q sp)
  have : Nonempty S := ⟨⟨_, mem_range_self
    (Smooth.mk (fun _ => 0) contDiff_const : Smooth 𝕜 Q n (p + 1))⟩⟩
  obtain ⟨b, hb⟩ := TopologicalSpace.exists_dense_seq S
  choose a ha using fun k => (b k).property
  refine ⟨a, fun η => (smooth_dense hn β Q sp η).trans ?_⟩
  have : IsProbabilityMeasure (condLaw β Q η) :=
    isProbabilityMeasure_condLaw (by omega) β Q η
  apply closure_minimal _ isClosed_closure
  rintro _ ⟨c, rfl⟩
  have hc : (⟨continuousTrial β Q sp c, mem_range_self c⟩ : S) ∈ closure (range b) :=
    hb _
  have h := ((continuous_toTrial (𝕜 := 𝕜) (p := p) β Q η).comp
    continuous_subtype_val).continuousWithinAt.mem_closure_image hc
  change toTrial β Q η (continuousTrial β Q sp c) ∈
    closure ((toTrial β Q η ∘ Subtype.val) '' range b) at h
  rw [toTrial_eq, ← range_comp] at h
  have he : (toTrial β Q η ∘ Subtype.val) ∘ b = fun k => boxTrial β Q sp (a k) η := by
    funext k
    change toTrial β Q η (b k).val = _
    rw [← ha k, toTrial_eq]
  rwa [he] at h

end

end SigmaModel.CostExteriorTwo
