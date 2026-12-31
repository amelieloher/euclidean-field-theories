module

public import SigmaModel.Defs.Mob.Direction
public import SigmaModel.Proofs.Cost.Tuples.Geometry

/-! The Mob Jacobian bound after reading a cell, as in L6346. -/

public section

namespace SigmaModel.MassNondegenerate

open FormCalc
open scoped InnerProductSpace

noncomputable section

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {n : ℕ}

/-- Reading an indexed array is a continuous linear map. -/
def readMap (e : κ → ι) : (ι → Amb n) →L[ℝ] (κ → Amb n) :=
  ContinuousLinearMap.pi fun d => ContinuousLinearMap.proj (e d)

omit [Fintype ι] [Fintype κ] in
@[simp] theorem readMap_apply (e : κ → ι) (u : ι → Amb n) (d : κ) :
    readMap e u d = u (e d) := by rfl

omit [Fintype ι] [Fintype κ] in
/-- Pulling a site's frame back through an injective read gives the corresponding
frame if that site is read. -/
theorem read_frame (e : κ → ι) (he : Function.Injective e)
    (q : Config ι n) (d : κ) (i : Fin n) :
    readMap e (frame q (e d,i)) = frame (q ∘ e) (d,i) := by
  classical
  funext k
  simp only [readMap_apply, frame, ambFrame, ambient]
  by_cases hk : k = d
  · subst k
    simp
  · simp [Pi.single_eq_of_ne hk, Pi.single_eq_of_ne (fun h => hk (he h))]

omit [Fintype ι] [Fintype κ] in
theorem read_frame_off (e : κ → ι) (q : Config ι n) (x : ι)
    (hx : x ∉ Set.range e) (i : Fin n) :
    readMap e (frame q (x,i)) = 0 := by
  classical
  funext d
  simp [readMap_apply, frame, ambFrame, Pi.single_eq_of_ne
    (show e d ≠ x from fun h => hx ⟨d,h⟩)]

/-- The squared Hilbert–Schmidt norm of the pulled-back direction differential
equals the corresponding cell Jacobian norm. -/
theorem read_jacobian_sq (e : κ → ι) (he : Function.Injective e)
    (y : (κ → Amb n) → Amb n) (hy : Differentiable ℝ y) (q : Config ι n) :
    ∑ a : ι × Fin n, ‖fderiv ℝ (y ∘ readMap e) (ambient q) (frame q a)‖ ^ 2 =
      ∑ i : Fin n, ∑ a : κ × Fin n, (mobJacobian y (q ∘ e) i a) ^ 2 := by
  classical
  let E : κ × Fin n ↪ ι × Fin n :=
    ⟨fun a => (e a.1,a.2), fun a b h => Prod.ext
      (he (congrArg Prod.fst h)) (congrArg (Prod.snd : ι × Fin n → Fin n) h)⟩
  let f : ι × Fin n → ℝ := fun a =>
    ‖fderiv ℝ (y ∘ readMap e) (ambient q) (frame q a)‖ ^ 2
  have hd : fderiv ℝ (y ∘ readMap e) (ambient q) =
      (fderiv ℝ y (ambient (q ∘ e))).comp (readMap e) :=
    ((hy _).hasFDerivAt.comp _ (readMap e).hasFDerivAt).fderiv
  change ∑ a, f a = _
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map E))]
  · rw [Finset.sum_map, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    change ‖fderiv ℝ (y ∘ readMap e) (ambient q) (frame q (e a.1,a.2))‖ ^ 2 = _
    rw [hd, ContinuousLinearMap.comp_apply, read_frame e he]
    simp [EuclideanSpace.norm_sq_eq, mobJacobian, Real.norm_eq_abs, sq_abs]
  · intro a _ ha
    have h : a.1 ∉ Set.range e := by
      rintro ⟨d,hd⟩
      apply ha
      exact Finset.mem_map.mpr ⟨(d,a.2), Finset.mem_univ _, Prod.ext hd rfl⟩
    simp [f, hd, read_frame_off e q _ h]

theorem mobSite_injective {R ℓ : ℕ} (o : Site R R) (h : ℓ ≤ R) :
    Function.Injective (mobSite (s := ℓ) o) :=
  CostTuples.squareCorner_embedding o h

end

end SigmaModel.MassNondegenerate
