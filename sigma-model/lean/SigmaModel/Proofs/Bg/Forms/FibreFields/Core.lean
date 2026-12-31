module

public import SigmaModel.Statements.Bg.Forms.Fibred
public import SigmaModel.Proofs.Bg.Forms.Classes.SmoothFormClass
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-! A common countable smooth graph core for the conditional laws of L4753 and L4923–L4926. -/

public section

open MeasureTheory Set
open scoped InnerProductSpace

namespace SigmaModel.Bg.FibreFields

open FormCalc

variable {𝕜 : Type} [RCLike 𝕜] {ι : Type} [Fintype ι] {n p : ℕ}

/-- The graph test given by a smooth form. -/
noncomputable def testPair (ν : Measure (Config ι n)) (w : ι → ℝ)
    (a : Smooth 𝕜 ι n p) : WithLp 2 (FormSp 𝕜 ν p × FormSp 𝕜 ν (p + 1)) :=
  WithLp.toLp 2 (cls ν a.val, cls ν (a.ext w))

theorem testPair_class (ν : Measure (Config ι n)) [IsFiniteMeasure ν]
    (w : ι → ℝ) (a : Smooth 𝕜 ι n p) :
    IsClass (testPair ν w a).fst a.val ∧ IsClass (testPair ν w a).snd (a.ext w) ∧
      testPair ν w a ∈ extGraph 𝕜 ν w p :=
  (SmoothFormClass.proof 𝕜 ι n p a w).2.2 ν

private theorem class_add {ν : Measure (Config ι n)} {A B : Config ι n → Idx ι n p → 𝕜}
    {u v : FormSp 𝕜 ν p} (hu : IsClass u A) (hv : IsClass v B) :
    IsClass (u + v) (A + B) := by
  filter_upwards [Lp.coeFn_add u.val v.val, hu, hv] with q h ha hb
  change (u.val + v.val) q = arr ((A + B) q)
  rw [h]
  change u.val q + v.val q = arr ((A + B) q)
  rw [show u.val q = arr (A q) from ha, show v.val q = arr (B q) from hb]
  apply PiLp.ext
  intro I
  simp [arr, mul_add]

private theorem class_smul {ν : Measure (Config ι n)} (c : 𝕜)
    {A : Config ι n → Idx ι n p → 𝕜} {u : FormSp 𝕜 ν p} (hu : IsClass u A) :
    IsClass (c • u) (c • A) := by
  filter_upwards [Lp.coeFn_smul c u.val, hu] with q h ha
  change (c • u.val) q = arr ((c • A) q)
  rw [h]
  change c • u.val q = arr ((c • A) q)
  rw [show u.val q = arr (A q) from ha]
  apply PiLp.ext
  intro I
  simp [arr, mul_left_comm]

private theorem class_zero (ν : Measure (Config ι n)) :
    IsClass (0 : FormSp 𝕜 ν p) 0 := by
  filter_upwards [Lp.coeFn_zero (Arr 𝕜 ι n p) 2 ν] with q h
  change (0 : Lp (Arr 𝕜 ι n p) 2 ν) q = arr (0 : Idx ι n p → 𝕜)
  rw [h]
  apply PiLp.ext
  intro I
  simp [arr]

private theorem smooth_ext_add (w : ι → ℝ) (a b : Smooth 𝕜 ι n p) :
    (Smooth.mk (fun u => a.toFun u + b.toFun u) (a.smooth.add b.smooth)).ext w =
      a.ext w + b.ext w := by
  funext q J
  have hd : fderiv ℝ (fun u => a.toFun u + b.toFun u) (ambient q) =
      fderiv ℝ a.toFun (ambient q) + fderiv ℝ b.toFun (ambient q) :=
    fderiv_add (a.smooth.differentiable (by simp) _) (b.smooth.differentiable (by simp) _)
  simp [Smooth.ext, hd, mul_add, Finset.sum_add_distrib]

private theorem smooth_ext_smul (w : ι → ℝ) (c : 𝕜) (a : Smooth 𝕜 ι n p) :
    (Smooth.mk (fun u => c • a.toFun u) (a.smooth.const_smul c)).ext w = c • a.ext w := by
  funext q J
  have hd : fderiv ℝ (fun u => c • a.toFun u) (ambient q) =
      c • fderiv ℝ a.toFun (ambient q) :=
    fderiv_const_smul (a.smooth.differentiable (by simp) _) c
  simp [Smooth.ext, hd, Finset.mul_sum, mul_left_comm]

private def smoothCore (ν : Measure (Config ι n)) (w : ι → ℝ) (p : ℕ) :
    Submodule 𝕜 (WithLp 2 (FormSp 𝕜 ν p × FormSp 𝕜 ν (p + 1))) where
  carrier := {P | ∃ a : Smooth 𝕜 ι n p, IsClass P.fst a.val ∧ IsClass P.snd (a.ext w)}
  zero_mem' := by
    refine ⟨⟨fun _ => 0, contDiff_const⟩, ?_, ?_⟩
    · exact class_zero ν
    · have he : (Smooth.mk (fun _ => 0) contDiff_const : Smooth 𝕜 ι n p).ext w = 0 := by
        funext q J
        simp [Smooth.ext, fderiv_const_apply]
      rw [he]
      exact class_zero ν
  add_mem' := by
    rintro P Q ⟨a, ha, hda⟩ ⟨b, hb, hdb⟩
    refine ⟨⟨fun u => a.toFun u + b.toFun u, a.smooth.add b.smooth⟩,
      class_add ha hb, ?_⟩
    rw [smooth_ext_add]
    exact class_add hda hdb
  smul_mem' := by
    rintro c P ⟨a, ha, hda⟩
    refine ⟨⟨fun u => c • a.toFun u, a.smooth.const_smul c⟩, class_smul c ha, ?_⟩
    rw [smooth_ext_smul]
    exact class_smul c hda

theorem extGraph_eq_closure (ν : Measure (Config ι n)) [IsFiniteMeasure ν] (w : ι → ℝ) :
    (extGraph 𝕜 ν w p : Set (WithLp 2 (FormSp 𝕜 ν p × FormSp 𝕜 ν (p + 1)))) =
      closure (range (testPair ν w : Smooth 𝕜 ι n p → _)) := by
  change closure ((Submodule.span 𝕜
    (smoothCore (𝕜 := 𝕜) ν w p : Set (WithLp 2 (FormSp 𝕜 ν p × FormSp 𝕜 ν (p + 1))))) :
    Set (WithLp 2 (FormSp 𝕜 ν p × FormSp 𝕜 ν (p + 1)))) = _
  rw [Submodule.span_eq]
  congr 1
  ext P
  constructor
  · rintro ⟨a, hv, he⟩
    obtain ⟨hv', he', _⟩ := testPair_class ν w a
    refine ⟨a, WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)⟩
    · exact Subtype.ext (Lp.ext (hv'.trans hv.symm))
    · exact Subtype.ext (Lp.ext (he'.trans he.symm))
  · rintro ⟨a, rfl⟩
    exact ⟨a, (testPair_class ν w a).1, (testPair_class ν w a).2.1⟩

theorem continuous_arr : Continuous (arr : (Idx ι n p → 𝕜) → Arr 𝕜 ι n p) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun I => continuous_const.mul (continuous_apply I))

private noncomputable def continuousTest (w : ι → ℝ) (a : Smooth 𝕜 ι n p) :
    C(Config ι n, Arr 𝕜 ι n p) × C(Config ι n, Arr 𝕜 ι n (p + 1)) :=
  (⟨fun q => arr (a.val q), continuous_arr.comp
      (SmoothFormClass.proof 𝕜 ι n p a w).2.1⟩,
   ⟨fun q => arr (a.ext w q), by
      rw [← Smooth.val_d]
      exact continuous_arr.comp (SmoothFormClass.proof 𝕜 ι n (p + 1) (a.d w) w).2.1⟩)

private theorem cls_eq_projection (ν : Measure (Config ι n)) [IsFiniteMeasure ν]
    (f : C(Config ι n, Arr 𝕜 ι n p)) (W : Config ι n → Idx ι n p → 𝕜)
    (h : ∀ q, f q = arr (W q)) :
    cls ν W = (formSpace 𝕜 ν p).orthogonalProjectionOnto (ContinuousMap.toLp 2 ν 𝕜 f) := by
  have hae : f =ᵐ[ν] fun q => arr (W q) := Filter.Eventually.of_forall h
  have hm : MemLp (fun q => arr (W q)) 2 ν :=
    (memLp_congr_ae hae).1 (ContinuousMap.memLp (p := 2) ν 𝕜 f)
  rw [cls, dite_eq_left hm]
  congr 1
  apply Lp.ext
  exact hm.coeFn_toLp.trans (hae.symm.trans (ContinuousMap.coeFn_toLp ν f).symm)

/-- One countable collection of smooth forms is dense in the graph for every finite law. -/
theorem exists_common_core (w : ι → ℝ) :
    ∃ a : ℕ → Smooth 𝕜 ι n p, ∀ (ν : Measure (Config ι n)) [IsFiniteMeasure ν],
      (extGraph 𝕜 ν w p : Set (WithLp 2 (FormSp 𝕜 ν p × FormSp 𝕜 ν (p + 1)))) ⊆
        closure (range fun k => testPair ν w (a k)) := by
  classical
  let S := range (continuousTest (𝕜 := 𝕜) (p := p) (n := n) w)
  have : Nonempty S := ⟨⟨_, mem_range_self
    (Smooth.mk (fun _ => 0) contDiff_const : Smooth 𝕜 ι n p)⟩⟩
  obtain ⟨b, hb⟩ := TopologicalSpace.exists_dense_seq S
  choose a ha using fun k => (b k).property
  refine ⟨a, fun ν _ => ?_⟩
  let F : C(Config ι n, Arr 𝕜 ι n p) × C(Config ι n, Arr 𝕜 ι n (p + 1)) →
      WithLp 2 (FormSp 𝕜 ν p × FormSp 𝕜 ν (p + 1)) :=
    fun f => WithLp.toLp 2
      ((formSpace 𝕜 ν p).orthogonalProjectionOnto (ContinuousMap.toLp 2 ν 𝕜 f.1),
       (formSpace 𝕜 ν (p + 1)).orthogonalProjectionOnto (ContinuousMap.toLp 2 ν 𝕜 f.2))
  have hF : Continuous F := by
    apply (WithLp.prodContinuousLinearEquiv 2 𝕜 _ _).symm.continuous.comp
    exact ((formSpace 𝕜 ν p).orthogonalProjectionOnto.continuous.comp
      ((ContinuousMap.toLp 2 ν 𝕜).continuous.comp continuous_fst)).prodMk
      ((formSpace 𝕜 ν (p + 1)).orthogonalProjectionOnto.continuous.comp
        ((ContinuousMap.toLp 2 ν 𝕜).continuous.comp continuous_snd))
  have hEq (c : Smooth 𝕜 ι n p) : F (continuousTest w c) = testPair ν w c := by
    apply WithLp.ofLp_injective 2
    exact Prod.ext (cls_eq_projection ν (continuousTest w c).1 c.val (fun _ => rfl)).symm
      (cls_eq_projection ν (continuousTest w c).2 (c.ext w) (fun _ => rfl)).symm
  rw [extGraph_eq_closure ν w]
  apply closure_minimal _ isClosed_closure
  rintro _ ⟨c, rfl⟩
  have hc : (⟨continuousTest w c, mem_range_self c⟩ : S) ∈ closure (range b) := hb _
  have h := (hF.comp continuous_subtype_val).continuousWithinAt.mem_closure_image hc
  change F (continuousTest w c) ∈ closure ((F ∘ Subtype.val) '' range b) at h
  rw [hEq, ← range_comp] at h
  have he : (F ∘ Subtype.val) ∘ b = fun k => testPair ν w (a k) := by
    funext k
    change F (b k).val = _
    rw [← ha k, hEq]
  rwa [he] at h

end SigmaModel.Bg.FibreFields
