module

public import SigmaModel.Statements.Screen.Printed
import SigmaModel.Proofs.Bg.Forms.Graph.SmoothFormDense
import SigmaModel.Proofs.Bg.Forms.Classes.SmoothFormClass
import Mathlib.Tactic.FinCases

/-!
# Approximation of one-forms with labels and dependence in `D` (l.scr.local, L5797)

Smooth forms are dense for the marginal law of the spins in `D`; their pull backs are smooth forms
with labels and dependence in `D`.
-/

public section

open MeasureTheory ContinuousAlternatingMap Filter
open scoped Topology ContDiff

namespace SigmaModel.ScreenPrintedDensity

open FormCalc Bg

variable {X : Type} [Fintype X] {n : ℕ} (S : Set X) [Fintype S]

/-- The labels in `S` among all labels. -/
private def incl (I : Idx S n 1) : Idx X n 1 := fun k => ((I k).1.1, (I k).2)

omit [Fintype X] [Fintype S] in
private theorem incl_injective : Function.Injective (incl (n := n) S) := by
  intro I J h
  funext k
  have hk := congrFun h k
  simp only [incl, Prod.mk.injEq] at hk
  exact Prod.ext (Subtype.ext hk.1) hk.2

/-- The components with labels in `S`. -/
private noncomputable def res (v : Arr ℝ X n 1) : Arr ℝ S n 1 :=
  WithLp.toLp 2 fun I => v (incl S I)

private theorem res_measurable : Measurable (res (n := n) S) :=
  (PiLp.continuous_toLp 2 _).measurable.comp
    (Measurable.of_eval fun I => (PiLp.continuous_apply 2 _ (incl S I)).measurable)

omit [Fintype X] in
private theorem idx_eq (I : Idx X n 1) : I = fun _ => I 0 :=
  funext fun k => by rw [Subsingleton.elim k 0]

private theorem norm_res (v : Arr ℝ X n 1) (hv : ∀ I : Idx X n 1, (I 0).1 ∉ S → v I = 0) :
    ‖res S v‖ = ‖v‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  refine Fintype.sum_of_injective (incl S) (incl_injective S) _ _ (fun I hI => ?_) fun _ => rfl
  have h : (I 0).1 ∉ S := by
    intro h
    exact hI ⟨fun _ => (⟨(I 0).1, h⟩, (I 0).2), (idx_eq I).symm⟩
  rw [hv I h]
  simp

/-- Restriction of the spins to `S`. -/
private def rest (q : Config X n) : Config S n := fun x => q x.1

omit [Fintype X] [Fintype S] in
private theorem rest_measurable : Measurable (rest (n := n) S) :=
  Measurable.of_eval fun x => measurable_pi_apply x.1

private noncomputable def restMap : (X → Amb n) →L[ℝ] (S → Amb n) :=
  ContinuousLinearMap.pi fun x => ContinuousLinearMap.proj x.1

/-- The pull back of a smooth form of the spins in `S`. -/
private noncomputable def pull (a : Smooth ℝ S n 1) : Smooth ℝ X n 1 where
  toFun := (compContinuousLinearMapCLM (restMap S) ∘ a.toFun) ∘ restMap S
  smooth := ((compContinuousLinearMapCLM (F := ℝ) (ι := Fin 1)
    (restMap (n := n) S)).contDiff.comp a.smooth).comp (restMap S).contDiff

private theorem pull_val (a : Smooth ℝ S n 1) (q : Config X n) (I : Idx X n 1) :
    (pull S a).val q I =
      a.toFun (ambient (rest S q)) (fun k => restMap S (frame q (I k))) := rfl

omit [Fintype X] [Fintype S] in
private theorem restMap_frame_mem (q : Config X n) (y : S) (i : Fin n) :
    restMap S (frame q (y.1, i)) = frame (rest S q) (y, i) := by
  classical
  funext z
  change ambFrame (ambient q) (y.1, i) z.1 = ambFrame (ambient (rest S q)) (y, i) z
  simp only [ambFrame, Pi.single_apply, Subtype.ext_iff]
  split_ifs <;> rfl

omit [Fintype X] [Fintype S] in
private theorem restMap_frame_notMem (q : Config X n) {y : X} (hy : y ∉ S) (i : Fin n) :
    restMap S (frame q (y, i)) = 0 := by
  classical
  funext z
  change ambFrame (ambient q) (y, i) z.1 = 0
  have h : z.1 ≠ y := fun e => hy (by rw [← e]; exact z.2)
  simp only [ambFrame, Pi.single_apply, ite_eq_right h]

private theorem pull_val_incl (a : Smooth ℝ S n 1) (q : Config X n) (I : Idx S n 1) :
    (pull S a).val q (incl S I) = a.val (rest S q) I := by
  rw [pull_val]
  exact congrArg _ (funext fun k => restMap_frame_mem S q (I k).1 (I k).2)

private theorem pull_val_notMem (a : Smooth ℝ S n 1) (q : Config X n) (I : Idx X n 1)
    (hI : (I 0).1 ∉ S) : (pull S a).val q I = 0 := by
  rw [pull_val]
  exact (a.toFun _).toAlternatingMap.toMultilinearMap.map_coord_zero (i := 0)
    (restMap_frame_notMem S q hI _)

private theorem pull_val_dep (a : Smooth ℝ S n 1) (q q' : Config X n)
    (h : ∀ x ∈ S, q x = q' x) : (pull S a).val q = (pull S a).val q' := by
  have hr : rest S q = rest S q' := funext fun x => h x.1 x.2
  funext I
  by_cases hI : (I 0).1 ∈ S
  · have he : I = incl S fun _ => (⟨(I 0).1, hI⟩, (I 0).2) := idx_eq I
    rw [he, pull_val_incl, pull_val_incl, hr]
  · rw [pull_val_notMem S a q I hI, pull_val_notMem S a q' I hI]

private theorem res_pull (a : Smooth ℝ S n 1) (q : Config X n) :
    res S (arr ((pull S a).val q)) = arr (a.val (rest S q)) := by
  apply PiLp.ext
  intro I
  simp only [res, arr, pull_val_incl]

private theorem measurableSet_fibre {g : Config S n → Arr ℝ S n 1} (hg : Measurable g) :
    MeasurableSet {σ | g σ ∈ fibre ℝ σ 1} := by
  have hg' (I : Idx S n 1) : Measurable fun σ => g σ I :=
    (PiLp.continuous_apply 2 _ I).measurable.comp hg
  have he : {σ | g σ ∈ fibre ℝ σ 1} = ⋂ (I : Idx S n 1) (k : Fin 1) (x : S),
      {σ | ∑ i, ((σ x : Amb n) i : ℝ) * g σ (Function.update I k (x, i)) = 0} := by
    ext σ
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    exact ⟨fun h => h.2, fun h => ⟨fun I k l hkl => (hkl (Subsingleton.elim k l)).elim, h⟩⟩
  rw [he]
  refine .iInter fun I => .iInter fun k => .iInter fun x => ?_
  refine measurableSet_eq_fun (Finset.measurable_sum _ fun i _ => ?_) measurable_const
  refine Measurable.mul ?_ (hg' _)
  have h : Continuous fun σ : Config S n => σ x := continuous_apply x
  exact ((PiLp.continuous_apply 2 _ i).comp (continuous_subtype_val.comp h)).measurable

private theorem res_fibre {q : Config X n} {v : Arr ℝ X n 1} (h : v ∈ fibre ℝ q 1) :
    res S v ∈ fibre ℝ (rest S q) 1 := by
  refine ⟨fun I k l hkl => (hkl (Subsingleton.elim k l)).elim, fun I k x => ?_⟩
  have he (i : Fin n) : incl S (Function.update I k (x, i)) =
      Function.update (incl S I) k (x.1, i) := by
    funext l
    rw [Subsingleton.elim l k]
    simp [incl]
  have h' := h.2 (incl S I) k x.1
  simp only [← he] at h'
  exact h'

/-- Every square integrable one-form with labels and dependence in `S` is a limit of smooth forms
with labels and dependence in `S`. -/
theorem local_dense (ν : Measure (Config X n)) [IsFiniteMeasure ν] (U : FormSp ℝ ν 1)
    (hlab : ∀ᵐ q ∂ν, ∀ (x : X) (i : Fin n), x ∉ S →
      (U.val : Config X n → Arr ℝ X n 1) q (fun _ => (x, i)) = 0)
    (f : Config S n → Arr ℝ X n 1) (hf : Measurable f)
    (hdep : (U.val : Config X n → Arr ℝ X n 1) =ᵐ[ν] fun q => f fun x => q x.1) :
    ∃ V : ℕ → Smooth ℝ X n 1,
      (∀ k q (x : X) (i : Fin n), x ∉ S → (V k).val q (fun _ => (x, i)) = 0) ∧
      (∀ k q q', (∀ x ∈ S, q x = q' x) → (V k).val q = (V k).val q') ∧
      Tendsto (fun k => cls ν (V k).val) atTop (𝓝 U) := by
  let ν' := ν.map (rest S)
  have hρ : Measurable (rest (n := n) S) := rest_measurable S
  have : IsFiniteMeasure ν' := by unfold ν'; infer_instance
  let g (σ : Config S n) := res S (f σ)
  have hg : Measurable g := (res_measurable S).comp hf
  have hUf : ∀ᵐ q ∂ν, (U.val : Config X n → Arr ℝ X n 1) q ∈ fibre ℝ q 1 := U.property
  have hgρ : ∀ᵐ q ∂ν, res S ((U.val : Config X n → Arr ℝ X n 1) q) = g (rest S q) :=
    hdep.mono fun q hq => congrArg (res S) hq
  have hzero : ∀ᵐ q ∂ν, ∀ I : Idx X n 1, (I 0).1 ∉ S →
      (U.val : Config X n → Arr ℝ X n 1) q I = 0 := by
    filter_upwards [hlab] with q hq I hI
    exact (congrArg _ (idx_eq I)).trans (hq (I 0).1 (I 0).2 hI)
  have hgmem : MemLp g 2 ν' := by
    refine (memLp_map_measure_iff hg.aestronglyMeasurable hρ.aemeasurable).mpr ?_
    refine (Lp.memLp U.val).of_le (hg.comp hρ).aestronglyMeasurable ?_
    filter_upwards [hgρ, hzero] with q h1 h2
    change ‖g (rest S q)‖ ≤ _
    rw [← h1, norm_res S _ h2]
  have hfib : ∀ᵐ σ ∂ν', g σ ∈ fibre ℝ σ 1 := by
    refine (ae_map_iff hρ.aemeasurable (measurableSet_fibre S hg)).mpr ?_
    filter_upwards [hUf, hgρ] with q h1 h2
    rw [← h2]
    exact res_fibre S h1
  have hmem : hgmem.toLp g ∈ formSpace ℝ ν' 1 := by
    change ∀ᵐ σ ∂ν', (hgmem.toLp g) σ ∈ fibre ℝ σ 1
    filter_upwards [hfib, hgmem.coeFn_toLp] with σ h1 h2
    rwa [h2]
  let G : FormSp ℝ ν' 1 := ⟨hgmem.toLp g, hmem⟩
  have hcl : G ∈ closure {V : FormSp ℝ ν' 1 | ∃ a : Smooth ℝ S n 1, V = cls ν' a.val} :=
    SmoothFormDense.proof ℝ S n 1 ν' G
  obtain ⟨Gk, hGk, hlim⟩ := mem_closure_iff_seq_limit.mp hcl
  choose a ha using hGk
  refine ⟨fun k => pull S (a k), fun k q x i hx => pull_val_notMem S _ q _ hx,
    fun k q q' h => pull_val_dep S _ q q' h, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero] at hlim ⊢
  refine hlim.congr fun k => ?_
  have hV : (cls ν (pull S (a k)).val).val =ᵐ[ν] fun q => arr ((pull S (a k)).val q) :=
    ((SmoothFormClass.proof ℝ X n 1 (pull S (a k)) fun _ => 1).2.2 ν).1
  have hA : (cls ν' (a k).val).val =ᵐ[ν'] fun σ => arr ((a k).val σ) :=
    ((SmoothFormClass.proof ℝ S n 1 (a k) fun _ => 1).2.2 ν').1
  have h1 : (Gk k - G).val.val =ᵐ[ν'] fun σ => arr ((a k).val σ) - g σ := by
    rw [ha k]
    change ⇑((cls ν' (a k).val).val - G.val) =ᵐ[ν'] _
    refine (Lp.coeFn_sub (cls ν' (a k).val).val G.val).trans ?_
    filter_upwards [hA, hgmem.coeFn_toLp] with σ h2 h3
    change (cls ν' (a k).val).val σ - (hgmem.toLp g) σ = _
    rw [h2, h3]
  have h4 : (cls ν (pull S (a k)).val - U).val.val =ᵐ[ν]
      fun q => arr ((pull S (a k)).val q) - (U.val : Config X n → Arr ℝ X n 1) q := by
    refine (Lp.coeFn_sub (cls ν (pull S (a k)).val).val U.val).trans ?_
    filter_upwards [hV] with q hq
    rw [Pi.sub_apply, hq]
  change ‖(Gk k - G).val‖ = ‖(cls ν (pull S (a k)).val - U).val‖
  rw [Lp.norm_def, Lp.norm_def]
  congr 1
  rw [eLpNorm_congr_ae h1, eLpNorm_congr_ae h4]
  have hm : AEStronglyMeasurable (fun σ => arr ((a k).val σ) - g σ) ν' :=
    ((Lp.aestronglyMeasurable (cls ν' (a k).val).val).congr hA).sub hg.aestronglyMeasurable
  rw [eLpNorm_map_measure hm hρ.aemeasurable]
  refine eLpNorm_congr_norm_ae ?_ ?_ ?_
  · exact hm.comp_aemeasurable hρ.aemeasurable
  · exact ((Lp.aestronglyMeasurable (cls ν (pull S (a k)).val).val).congr hV).sub
      (Lp.aestronglyMeasurable U.val)
  filter_upwards [hgρ, hzero] with q h2 h3
  change ‖arr ((a k).val (rest S q)) - g (rest S q)‖ = _
  rw [← h2, ← res_pull S]
  have hsub (v v' : Arr ℝ X n 1) : res S v - res S v' = res S (v - v') := by
    apply PiLp.ext
    intro I
    rfl
  rw [hsub, norm_res]
  intro I hI
  change arr ((pull S (a k)).val q) I - (U.val : Config X n → Arr ℝ X n 1) q I = 0
  rw [h3 I hI]
  simp only [arr, pull_val_notMem S _ q I hI, mul_zero, sub_zero]

end SigmaModel.ScreenPrintedDensity
