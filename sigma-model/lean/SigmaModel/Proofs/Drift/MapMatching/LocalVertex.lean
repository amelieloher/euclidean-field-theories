module

public import SigmaModel.Defs.Drift.Tensors
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Translation sums of local chart derivatives, L2181–L2192

Retain every numbered argument of a local vertex, including coincident
site labels. Its plane tensor is obtained by choosing the translation
from the first external occurrence.
-/

public section

namespace SigmaModel.DriftMapMatching

noncomputable section

variable {J : Type} [Fintype J]

/-- A chart derivative of one translated local vertex, summed over translations.
The first inserted argument fixes the translation, leaving a finite slot sum. -/
def localVertexTensor {d m : ℕ} (η : J → Lattice)
    (D : DriftTensor d J (m+1)) : DriftTensor d Lattice (m+1) :=
  fun I w => ∑ U : Fin (m+1) → J,
    if ∀ i, I i - I 0 = η (U i) - η (U 0) then D U w else 0

theorem localVertex_translate {d m : ℕ} (η : J → Lattice)
    (D : DriftTensor d J (m+1)) (a : Lattice) (I : Fin (m+1) → Lattice)
    (w : Fin (m+1) → Amb d) :
    localVertexTensor η D (fun i => a + I i) w = localVertexTensor η D I w := by
  simp [localVertexTensor]

/-- The fold of a single vertex only replaces the relative labels by
their projections. Coincidences are preserved slot by slot. -/
theorem localVertex_fold {d m : ℕ} {X : Type} [AddCommGroup X] [DecidableEq X]
    (P : Periods X) (η : J → Lattice) (D : DriftTensor d J (m+1))
    (I : Fin (m+1) → X) (w : Fin (m+1) → Amb d) :
    driftFoldTensor P (localVertexTensor η D) I w =
    ∑ U : Fin (m+1) → J,
      if ∀ i, I i - I 0 = P.proj (η (U i) - η (U 0)) then D U w else 0 := by
  classical
  let Z := ∀ i : Fin m, {z : Lattice // P.proj z = I i.succ}
  let K (z : Z) : Fin (m+1) → Lattice := Fin.cons (P.lift (I 0)) fun i => (z i).val
  let p (U : Fin (m+1) → J) (z : Z) :=
    ∀ i, K z i - K z 0 = η (U i) - η (U 0)
  have hinj (U : Fin (m+1) → J) : ∀ z z', p U z → p U z' → z = z' := by
    intro z z' hz hz'
    funext i
    apply Subtype.ext
    exact sub_left_inj.mp ((hz i.succ).trans (hz' i.succ).symm)
  have hsum (U : Fin (m+1) → J) : Summable (fun z : Z => if p U z then D U w else 0) := by
    by_cases h : ∃ z, p U z
    · obtain ⟨z, hz⟩ := h
      apply summable_of_ne_finset_zero (s := {z})
      intro z' hz'
      exact ite_eq_right fun hp => hz' (by simp [hinj U z' z hp hz])
    · simp only [not_exists] at h
      simp [h]
  change (∑' z : Z, ∑ U : Fin (m+1) → J, if p U z then D U w else 0) = _
  rw [Summable.tsum_finsetSum (fun U _ => hsum U)]
  apply Finset.sum_congr rfl
  intro U _
  by_cases h : ∀ i, I i - I 0 = P.proj (η (U i) - η (U 0))
  · let z : Z := fun i => ⟨P.lift (I 0) + (η (U i.succ) - η (U 0)), by
      rw [map_add, P.proj_lift, ← h]
      abel⟩
    have hz : p U z := by
      intro i
      refine Fin.cases ?_ (fun a => ?_) i
      · simp [K]
      · simp [K, z]
    rw [ite_eq_left h, tsum_eq_single z]
    · exact ite_eq_left hz
    · intro z' hz'
      exact ite_eq_right fun hp => hz' (hinj U z' z hp hz)
  · rw [ite_eq_right h]
    have hnone (z : Z) : ¬ p U z := by
      intro hz
      apply h
      intro i
      have hp := congrArg P.proj (hz i)
      have hK (i : Fin (m+1)) : P.proj (K z i) = I i := by
        refine Fin.cases ?_ (fun a => ?_) i
        · simp [K, P.proj_lift]
        · exact (z a).property
      simpa only [map_sub, hK] using hp
    simp [hnone]

private def labelRead {d : ℕ} {X : Type} [Fintype X] (η : J → X) :
    (X → Amb d) →L[ℝ] (J → Amb d) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (η i)

private theorem pullback_vertex_derivative {d m : ℕ} {X : Type} [Fintype X]
    [DecidableEq X] [DecidableEq J] (η : J → X) (f : (J → Amb d) → ℝ)
    (hf : ContDiff ℝ m f) (I : Fin m → X) (w : Fin m → Amb d) :
    driftDerivative (fun u => f (fun j => u (η j))) I w =
      ∑ U : Fin m → J, if ∀ i, η (U i) = I i then driftDerivative f U w else 0 := by
  classical
  let A := labelRead (d := d) η
  have he : ∀ i : Fin m, A (Pi.single (I i) (w i)) =
      ∑ j : J, if η j = I i then Pi.single j (w i) else 0 := by
    intro i
    ext j
    simp only [A, labelRead, ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply,
      Finset.sum_apply, Pi.single_apply, ite_apply, Pi.zero_apply]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj
      simp [Ne.symm hkj]
    · simp
  unfold driftDerivative
  change iteratedFDeriv ℝ m (f ∘ A) 0 (fun i => Pi.single (I i) (w i)) = _
  rw [A.iteratedFDeriv_comp_right hf 0 (le_refl _), map_zero]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, he]
  rw [ContinuousMultilinearMap.map_sum]
  apply Finset.sum_congr rfl
  intro U _
  by_cases h : ∀ i, η (U i) = I i
  · simp [h]
  · obtain ⟨i, hi⟩ := not_forall.mp h
    rw [ite_eq_right h]
    exact ContinuousMultilinearMap.map_coord_zero _ i (by simp [hi])

/-- The finite translation sum of a smooth local vertex differentiates
to the exact folded plane tensor. -/
theorem localVertex_derivative_fold {d m : ℕ} {X : Type} [AddCommGroup X]
    [Fintype X] [DecidableEq X] [DecidableEq J] (P : Periods X)
    (η : J → Lattice) (f : (J → Amb d) → ℝ) (hf : ContDiff ℝ (m+1 : ℕ) f)
    (I : Fin (m+1) → X) (w : Fin (m+1) → Amb d) :
    driftDerivative (fun u => ∑ o : X, f (fun j => u (o + P.proj (η j)))) I w =
      driftFoldTensor P (localVertexTensor η (driftDerivative f)) I w := by
  classical
  have hs (o : X) : ContDiff ℝ (m+1 : ℕ) (fun u : X → Amb d =>
      f (fun j => u (o + P.proj (η j)))) :=
    hf.comp (labelRead (d := d) (fun j => o + P.proj (η j))).contDiff
  unfold driftDerivative
  rw [iteratedFDeriv_fun_sum_apply (fun o _ => (hs o).contDiffAt), sum_apply]
  change (∑ o : X, driftDerivative (fun u => f (fun j => u (o + P.proj (η j)))) I w) = _
  simp_rw [pullback_vertex_derivative _ f hf I w]
  rw [Finset.sum_comm, localVertex_fold]
  apply Finset.sum_congr rfl
  intro U _
  let o := I 0 - P.proj (η (U 0))
  have ho (x : X) (h : ∀ i, x + P.proj (η (U i)) = I i) : x = o := by
    exact eq_sub_iff_add_eq.mpr (h 0)
  rw [Finset.sum_eq_single o]
  · congr 1
    apply propext
    constructor
    · intro h i
      rw [← h i, ← h 0, map_sub]
      abel
    · intro h i
      have hi := h i
      rw [map_sub] at hi
      exact sub_left_inj.mp (calc
        o + P.proj (η (U i)) - I 0 = P.proj (η (U i)) - P.proj (η (U 0)) := by
          dsimp [o]
          abel
        _ = I i - I 0 := hi.symm)
  · intro x _ hx
    exact ite_eq_right fun h => hx (ho x h)
  · simp

end

end SigmaModel.DriftMapMatching

