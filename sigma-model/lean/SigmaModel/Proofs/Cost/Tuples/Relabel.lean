module

public import SigmaModel.Defs.Forms
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Rotation-cost invariance for `CostHigherSpatialRecurrence` (L4778). -/

public section

open MeasureTheory
namespace SigmaModel.CostTuples

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {n : ℕ}

private def spins (e : ι ≃ κ) : Config ι n ≃ᵐ Config κ n :=
  MeasurableEquiv.piCongrLeft (fun _ => Sph n) e

omit [Fintype ι] [Fintype κ] in
@[simp] private theorem spins_apply (e : ι ≃ κ) (q : Config ι n) (x : κ) :
    spins e q x = q (e.symm x) := by
  change Equiv.piCongrLeft (fun _ => Sph n) e q x = _
  rw [← e.apply_symm_apply x, Equiv.piCongrLeft_apply_apply, e.symm_apply_apply]

private def ambientPerm (e : ι ≃ κ) : (ι → Amb n) ≃L[ℝ] (κ → Amb n) :=
  ContinuousLinearEquiv.piCongrLeft ℝ (fun _ => Amb n) e

omit [Fintype ι] [Fintype κ] in
@[simp] private theorem ambientPerm_apply (e : ι ≃ κ) (u : ι → Amb n) (x : κ) :
    ambientPerm e u x = u (e.symm x) := by
  change Equiv.piCongrLeft (fun _ => Amb n) e u x = _
  rw [← e.apply_symm_apply x, Equiv.piCongrLeft_apply_apply, e.symm_apply_apply]

omit [Fintype ι] [Fintype κ] in
private theorem ambient_spins (e : ι ≃ κ) (q : Config ι n) :
    ambient (spins e q) = ambientPerm e (ambient q) := by
  funext x
  simp [ambient]

omit [Fintype ι] [Fintype κ] in
@[simp] private theorem ambientPerm_symm_apply (e : ι ≃ κ) (u : κ → Amb n) (x : ι) :
    (ambientPerm e).symm u x = u (e x) := by
  have h := congrFun ((ambientPerm e).apply_symm_apply u) (e x)
  simpa using h

private noncomputable def pushForm (e : ι ≃ κ) (a : SmoothForm ι n) : SmoothForm κ n where
  toFun := ambientPerm e ∘ a.toFun ∘ (ambientPerm e).symm
  smooth := (ambientPerm e).contDiff.comp (a.smooth.comp (ambientPerm e).symm.contDiff)

private theorem pushForm_val (e : ι ≃ κ) (a : SmoothForm ι n) (q : Config ι n) (x : ι) :
    (pushForm e a).val (spins e q) (e x) = a.val q x := by
  simp [SmoothForm.val, pushForm, ambient_spins]

omit [Fintype ι] [Fintype κ] in
open Classical in
private theorem ambientPerm_symm_single (e : ι ≃ κ) (x : ι) (u : Amb n) :
    (ambientPerm e).symm (Pi.single (e x) u) = Pi.single x u := by
  classical
  funext y
  simp [Pi.single_apply]

open Classical in
private theorem pushForm_fderiv (e : ι ≃ κ) (a : SmoothForm ι n) (q : Config ι n)
    (x y : ι) (u : Amb n) :
    fderiv ℝ (pushForm e a).toFun (ambient (spins e q)) (Pi.single (e x) u) (e y) =
      fderiv ℝ a.toFun (ambient q) (Pi.single x u) y := by
  classical
  have ha : DifferentiableAt ℝ a.toFun (ambient q) :=
    (a.smooth.differentiable (by simp)) _
  let L : (ι → Amb n) ≃L[ℝ] (κ → Amb n) := ambientPerm e
  have ha' : DifferentiableAt ℝ a.toFun (L.symm (L (ambient q))) := by simpa using ha
  have hc := ha'.hasFDerivAt.comp (L (ambient q)) L.symm.hasFDerivAt
  have hder := L.hasFDerivAt.comp (L (ambient q)) hc
  rw [ambient_spins]
  change fderiv ℝ (⇑L ∘ a.toFun ∘ ⇑L.symm) (L (ambient q)) _ _ = _
  rw [hder.fderiv]
  simp [L, ambientPerm_symm_single]

private theorem pushForm_ext (e : ι ≃ κ) (a : SmoothForm ι n) (q : Config ι n)
    (x y : ι) (i j : Fin n) :
    (pushForm e a).ext (spins e q) (e x) (e y) i j = a.ext q x y i j := by
  simp [SmoothForm.ext, pushForm_fderiv]

private theorem codiff_pull (e : ι ≃ κ) {μ : Measure (Config ι n)}
    {ν : Measure (Config κ n)} (hm : MeasurePreserving (spins e) μ ν)
    {V : Config κ n → κ → κ → Fin n → Fin n → ℝ} {U : Config κ n → κ → Amb n}
    (h : IsCodiff ν V U) :
    IsCodiff μ (fun q x y => V (spins e q) (e x) (e y)) (fun q x => U (spins e q) (e x)) := by
  refine ⟨⟨fun x y i j => (h.1.1 (e x) (e y) i j).comp_measurePreserving hm,
    fun q x y i j => h.1.2.1 _ _ _ _ _, ?_⟩,
    ⟨fun x => (h.2.1.1 (e x)).comp_measurePreserving hm, ?_⟩, ?_⟩
  · intro q x y j
    simpa using h.1.2.2 (spins e q) (e x) (e y) j
  · intro q x
    simpa using h.2.1.2 (spins e q) (e x)
  · intro a
    have hL (q : Config ι n) :
        (∑ x, inner ℝ (a.val q x) (U (spins e q) (e x))) =
          ∑ x, inner ℝ ((pushForm e a).val (spins e q) x) (U (spins e q) x) := by
      rw [← e.sum_comp (fun x => inner ℝ ((pushForm e a).val (spins e q) x) (U (spins e q) x))]
      simp only [pushForm_val]
    have hR (q : Config ι n) :
        (∑ x, ∑ y, ∑ i, ∑ j, a.ext q x y i j * V (spins e q) (e x) (e y) i j) =
          ∑ x, ∑ y, ∑ i, ∑ j,
            (pushForm e a).ext (spins e q) x y i j * V (spins e q) x y i j := by
      simp_rw [← pushForm_ext e a q]
      rw [← e.sum_comp (fun x => ∑ y, ∑ i, ∑ j,
        (pushForm e a).ext (spins e q) x y i j * V (spins e q) x y i j)]
      exact Finset.sum_congr rfl fun x _ => e.sum_comp (fun y => ∑ i, ∑ j,
        (pushForm e a).ext (spins e q) (e x) y i j * V (spins e q) (e x) y i j)
    simp_rw [hL, hR]
    rw [hm.integral_comp (spins e).measurableEmbedding
      (fun q => ∑ x, inner ℝ ((pushForm e a).val q x) (U q x)),
      hm.integral_comp (spins e).measurableEmbedding
      (fun q => (∑ x, ∑ y, ∑ i, ∑ j, (pushForm e a).ext q x y i j * V q x y i j) / 2)]
    exact h.2.2 (pushForm e a)

private theorem costCandidates_subset (e : ι ≃ κ) {μ : Measure (Config ι n)}
    {ν : Measure (Config κ n)} (hm : MeasurePreserving (spins e) μ ν)
    (w : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    {c | ∃ V U, IsCodiff ν V U ∧
      c = (oneFormSq ν (fun q x => rotField A q x - U q x) + w * twoFormSq ν V) /
        Fintype.card κ} ⊆
    {c | ∃ V U, IsCodiff μ V U ∧
      c = (oneFormSq μ (fun q x => rotField A q x - U q x) + w * twoFormSq μ V) /
        Fintype.card ι} := by
  rintro c ⟨V, U, h, rfl⟩
  refine ⟨_, _, codiff_pull e hm h, ?_⟩
  have hL (q : Config ι n) :
      (∑ x, ‖rotField A q x - U (spins e q) (e x)‖ ^ 2) =
        ∑ x, ‖rotField A (spins e q) x - U (spins e q) x‖ ^ 2 := by
    rw [← e.sum_comp (fun x => ‖rotField A (spins e q) x - U (spins e q) x‖ ^ 2)]
    simp [rotField]
  have hR (q : Config ι n) :
      (∑ x, ∑ y, ∑ i, ∑ j, V (spins e q) (e x) (e y) i j ^ 2) =
        ∑ x, ∑ y, ∑ i, ∑ j, V (spins e q) x y i j ^ 2 := by
    rw [← e.sum_comp (fun x => ∑ y, ∑ i, ∑ j, V (spins e q) x y i j ^ 2)]
    exact Finset.sum_congr rfl fun x _ =>
      e.sum_comp (fun y => ∑ i, ∑ j, V (spins e q) (e x) y i j ^ 2)
  simp only [oneFormSq, twoFormSq, Fintype.card_congr e]
  simp_rw [hL, hR]
  rw [hm.integral_comp (spins e).measurableEmbedding
    (fun q => ∑ x, ‖rotField A q x - U q x‖ ^ 2),
    hm.integral_comp (spins e).measurableEmbedding
    (fun q => (∑ x, ∑ y, ∑ i, ∑ j, V q x y i j ^ 2) / 2)]

theorem rotCost_relabel (e : ι ≃ κ) {μ : Measure (Config ι n)}
    {ν : Measure (Config κ n)} (hm : MeasurePreserving (fun (q : Config ι n) y => q (e.symm y)) μ ν)
    (w : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) : rotCost μ w A = rotCost ν w A := by
  have hs : MeasurePreserving (spins e) μ ν := by
    convert hm using 1
    exact funext fun q => funext fun x => spins_apply e q x
  have hr : MeasurePreserving (spins e.symm) ν μ := by
    convert hs.symm using 1
    funext q x
    have he := congrFun ((spins e).apply_symm_apply q) (e x)
    simpa using he.symm
  unfold rotCost
  exact congrArg sInf (Set.Subset.antisymm (costCandidates_subset e.symm hr w A)
    (costCandidates_subset e hs w A))

end SigmaModel.CostTuples
