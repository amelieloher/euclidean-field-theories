module

public import SigmaModel.Statements.Bg.Forms.Links
import SigmaModel.Proofs.Bg.Forms.Classes.SmoothFormClass

/-!
# Smooth pairs in the exterior graph for `Bg.LinkRelations`

The smooth pairs form a subspace, and their closure gives the exterior graph of L224–L231.
The adjoint pairing can be tested on those pairs.
-/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel.Bg.FormLinks

open FormCalc

variable {ι : Type} [Fintype ι] {n p : ℕ} {ν : Measure (Config ι n)}

private abbrev GraphPair (ν : Measure (Config ι n)) (p : ℕ) :=
  WithLp 2 (FormSp ℝ ν p × FormSp ℝ ν (p + 1))

private theorem class_zero : IsClass (0 : FormSp ℝ ν p) 0 := by
  filter_upwards [Lp.coeFn_zero (Arr ℝ ι n p) 2 ν] with q h
  change (0 : Lp (Arr ℝ ι n p) 2 ν) q = arr (0 : Idx ι n p → ℝ)
  rw [h]
  apply PiLp.ext
  intro I
  simp [arr]

private theorem class_add {A B : Config ι n → Idx ι n p → ℝ} {v z : FormSp ℝ ν p}
    (ha : IsClass v A) (hb : IsClass z B) : IsClass (v + z) (A + B) := by
  filter_upwards [Lp.coeFn_add v.val z.val, ha, hb] with q hadd ha hb
  change (v.val + z.val) q = arr ((A + B) q)
  rw [hadd]
  change v.val q + z.val q = arr ((A + B) q)
  rw [show v.val q = arr (A q) from ha, show z.val q = arr (B q) from hb]
  apply PiLp.ext
  intro I
  simp [arr, mul_add]

private theorem class_smul (c : ℝ) {A : Config ι n → Idx ι n p → ℝ} {v : FormSp ℝ ν p}
    (ha : IsClass v A) : IsClass (c • v) (c • A) := by
  filter_upwards [Lp.coeFn_smul c v.val, ha] with q hsmul ha
  change (c • v.val) q = arr ((c • A) q)
  rw [hsmul]
  change c • v.val q = arr ((c • A) q)
  rw [show v.val q = arr (A q) from ha]
  apply PiLp.ext
  intro I
  simp [arr, mul_left_comm]

private theorem smooth_ext_zero :
    (Smooth.mk (fun _ => 0) contDiff_const : Smooth ℝ ι n p).ext (fun _ => 1) = 0 := by
  funext q J
  simp [Smooth.ext, fderiv_const_apply]

private theorem smooth_ext_add (a b : Smooth ℝ ι n p) :
    (Smooth.mk (fun u => a.toFun u + b.toFun u) (a.smooth.add b.smooth)).ext (fun _ => 1) =
      a.ext (fun _ => 1) + b.ext (fun _ => 1) := by
  funext q J
  have hd : fderiv ℝ (fun u => a.toFun u + b.toFun u) (ambient q) =
      fderiv ℝ a.toFun (ambient q) + fderiv ℝ b.toFun (ambient q) :=
    fderiv_add (a.smooth.differentiable (by simp) (ambient q))
      (b.smooth.differentiable (by simp) (ambient q))
  simp [Smooth.ext, hd, mul_add, Finset.sum_add_distrib]

private theorem smooth_ext_smul (c : ℝ) (a : Smooth ℝ ι n p) :
    (Smooth.mk (fun u => c • a.toFun u) (a.smooth.const_smul c)).ext (fun _ => 1) =
      c • a.ext (fun _ => 1) := by
  funext q J
  have hd : fderiv ℝ (fun u => c • a.toFun u) (ambient q) =
      c • fderiv ℝ a.toFun (ambient q) :=
    fderiv_const_smul (a.smooth.differentiable (by simp) (ambient q)) c
  simp [Smooth.ext, hd, Finset.mul_sum, mul_left_comm]

private def smoothCore (ν : Measure (Config ι n)) (p : ℕ) : Submodule ℝ (GraphPair ν p) where
  carrier := {P | ∃ a : Smooth ℝ ι n p, IsClass P.fst a.val ∧ IsClass P.snd (a.ext (fun _ => 1))}
  zero_mem' := by
    refine ⟨⟨fun _ => 0, contDiff_const⟩, class_zero, ?_⟩
    rw [smooth_ext_zero]
    exact class_zero
  add_mem' := by
    rintro P Q ⟨a, ha, hda⟩ ⟨b, hb, hdb⟩
    refine ⟨⟨fun u => a.toFun u + b.toFun u, a.smooth.add b.smooth⟩, class_add ha hb, ?_⟩
    rw [smooth_ext_add]
    exact class_add hda hdb
  smul_mem' := by
    rintro c P ⟨a, ha, hda⟩
    refine ⟨⟨fun u => c • a.toFun u, a.smooth.const_smul c⟩, class_smul c ha, ?_⟩
    rw [smooth_ext_smul]
    exact class_smul c hda

/-- Subtraction of graph representatives agrees with subtraction of their components. -/
theorem class_sub {A B : Config ι n → Idx ι n p → ℝ} {v z : FormSp ℝ ν p}
    (ha : IsClass v A) (hb : IsClass z B) : IsClass (v - z) (A - B) := by
  filter_upwards [Lp.coeFn_sub v.val z.val, ha, hb] with q hsub ha hb
  change (v.val - z.val) q = arr ((A - B) q)
  rw [hsub]
  change v.val q - z.val q = arr ((A - B) q)
  rw [show v.val q = arr (A q) from ha, show z.val q = arr (B q) from hb]
  apply PiLp.ext
  intro I
  simp [arr, mul_sub]

/-- The pair of classes of a smooth form and its exterior derivative at unit speeds. -/
noncomputable def smoothGraphPair (ν : Measure (Config ι n)) (a : Smooth ℝ ι n p) :
    WithLp 2 (FormSp ℝ ν p × FormSp ℝ ν (p + 1)) :=
  WithLp.toLp 2 (cls ν a.val, cls ν (a.ext (fun _ => 1)))

/-- Both entries of a smooth graph pair have their given smooth components. -/
theorem smoothGraphPair_class [IsFiniteMeasure ν] (a : Smooth ℝ ι n p) :
    IsClass (smoothGraphPair ν a).fst a.val ∧
      IsClass (smoothGraphPair ν a).snd (a.ext (fun _ => 1)) := by
  obtain ⟨hv, he, _⟩ := (SmoothFormClass.proof ℝ ι n p a (fun _ => 1)).2.2 ν
  exact ⟨hv, he⟩

private theorem smoothCore_eq_range (ν : Measure (Config ι n)) [IsFiniteMeasure ν] (p : ℕ) :
    (smoothCore ν p : Set (GraphPair ν p)) = Set.range (smoothGraphPair ν) := by
  ext P
  constructor
  · rintro ⟨a, hv, he⟩
    obtain ⟨hv', he'⟩ := smoothGraphPair_class (ν := ν) a
    refine ⟨a, WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)⟩
    · exact Subtype.ext (Lp.ext (hv'.trans hv.symm))
    · exact Subtype.ext (Lp.ext (he'.trans he.symm))
  · rintro ⟨a, rfl⟩
    exact ⟨a, smoothGraphPair_class a⟩

/-- At unit speeds the exterior graph is the closure of the set of smooth graph pairs. -/
theorem extGraph_eq_closure (ν : Measure (Config ι n)) [IsFiniteMeasure ν] (p : ℕ) :
    (extGraph ℝ ν (fun _ => 1) p : Set (WithLp 2 (FormSp ℝ ν p × FormSp ℝ ν (p + 1)))) =
      closure (Set.range (smoothGraphPair ν)) := by
  change closure (↑(Submodule.span ℝ (smoothCore ν p : Set (GraphPair ν p))) :
    Set (GraphPair ν p)) = _
  rw [Submodule.span_eq, smoothCore_eq_range]

/-- Testing the adjoint on the closed graph is equivalent to testing on smooth pairs. -/
theorem graphAdjoint_iff_smooth [IsFiniteMeasure ν] (T : FormSp ℝ ν (p + 1)) (Z : FormSp ℝ ν p) :
    GraphAdjoint (extGraph ℝ ν (fun _ => 1) p) T Z ↔
      ∀ a : Smooth ℝ ι n p,
        ⟪Z, (smoothGraphPair ν a).fst⟫_ℝ = ⟪T, (smoothGraphPair ν a).snd⟫_ℝ := by
  let S : Set (GraphPair ν p) := {P | ⟪Z, P.fst⟫_ℝ = ⟪T, P.snd⟫_ℝ}
  have hS : IsClosed S := isClosed_eq (by fun_prop) (by fun_prop)
  change ((extGraph ℝ ν (fun _ => 1) p : Set (GraphPair ν p)) ⊆ S) ↔ _
  rw [extGraph_eq_closure]
  constructor
  · intro h a
    exact h (subset_closure (Set.mem_range_self a))
  · intro h
    apply closure_minimal _ hS
    rintro _ ⟨a, rfl⟩
    exact h a

end SigmaModel.Bg.FormLinks
