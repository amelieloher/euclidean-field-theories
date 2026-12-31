module

public import SigmaModel.Defs.FormCalc.Labels
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Site projections for `ScreenWaveLayer`
The cut at L5983 is the orthogonal projection on the retained one-form labels.
-/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel.ScreenWaveProof

open FormCalc

variable {ι : Type} [Fintype ι] {n : ℕ} {ν : Measure (Config ι n)}

theorem label_eq {a b : FormSp ℂ ν 1}
    (hab : ∀ᵐ q ∂ν, ∀ I : Idx ι n 1,
      (a : Lp (Arr ℂ ι n 1) 2 ν) q I = (b : Lp (Arr ℂ ι n 1) 2 ν) q I) :
    a = b := by
  apply Subtype.ext
  apply Lp.ext
  exact hab.mono fun _ h => PiLp.ext h

open Classical in
private noncomputable def arrayMask (s : Set ι) : Arr ℂ ι n 1 →L[ℂ] Arr ℂ ι n 1 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun a => WithLp.toLp 2 fun I => if (I 0).1 ∈ s then a I else 0
      map_add' := by
        intro a b
        apply PiLp.ext
        intro I
        by_cases h : (I 0).1 ∈ s <;> simp [h]
      map_smul' := by
        intro z a
        apply PiLp.ext
        intro I
        by_cases h : (I 0).1 ∈ s <;> simp [h] }

open Classical in
private theorem arrayMask_apply (s : Set ι) (a : Arr ℂ ι n 1) (I : Idx ι n 1) :
    arrayMask s a I = if (I 0).1 ∈ s then a I else 0 := rfl

omit [Fintype ι] in
private theorem one_index_update (I : Idx ι n 1) (k : Fin 1) (a : ι × Fin n) :
    Function.update I k a 0 = a := by
  have : k = 0 := Subsingleton.elim _ _
  subst k
  simp

private theorem arrayMask_mem (s : Set ι) (q : Config ι n) {a : Arr ℂ ι n 1}
    (ha : a ∈ fibre ℂ q 1) : arrayMask s a ∈ fibre ℂ q 1 := by
  classical
  refine ⟨fun _ k l h => (h (Subsingleton.elim k l)).elim, ?_⟩
  intro I k x
  simp only [arrayMask_apply, one_index_update]
  by_cases hx : x ∈ s
  · simpa [hx] using ha.2 I k x
  · simp [hx]

private noncomputable def mask (s : Set ι) : FormSp ℂ ν 1 →L[ℂ] FormSp ℂ ν 1 :=
  (((arrayMask s).compLpL 2 ν).comp (formSpace ℂ ν 1).subtypeL).codRestrict _
    (fun a => by
      change ∀ᵐ q ∂ν, ((arrayMask s).compLpL 2 ν (a : Lp (Arr ℂ ι n 1) 2 ν)) q ∈ fibre ℂ q 1
      filter_upwards [a.property, (arrayMask s).coeFn_compLpL (a : Lp (Arr ℂ ι n 1) 2 ν)]
        with q ha hq
      rw [hq]
      exact arrayMask_mem s q ha)

open Classical in
private theorem mask_apply (s : Set ι) (a : FormSp ℂ ν 1) :
    ∀ᵐ q ∂ν, ∀ I : Idx ι n 1,
      (mask s a : Lp (Arr ℂ ι n 1) 2 ν) q I =
        if (I 0).1 ∈ s then (a : Lp (Arr ℂ ι n 1) 2 ν) q I else 0 := by
  filter_upwards [(arrayMask s).coeFn_compLpL (a : Lp (Arr ℂ ι n 1) 2 ν)] with q hq
  intro I
  change ((arrayMask s).compLpL 2 ν (a : Lp (Arr ℂ ι n 1) 2 ν)) q I = _
  rw [hq, arrayMask_apply]

/-- The closed subspace of forms supported on the indicated labels. -/
noncomputable def retained (s : Set ι) : Submodule ℂ (FormSp ℂ ν 1) :=
  LinearMap.ker ((ContinuousLinearMap.id ℂ (FormSp ℂ ν 1) - mask s).toLinearMap)

instance (s : Set ι) : CompleteSpace (retained (ν := ν) s) :=
  (ContinuousLinearMap.isClosed_ker _).completeSpace_coe

open Classical in
theorem retained_projection_apply (s : Set ι) (a : FormSp ℂ ν 1) :
    ∀ᵐ q ∂ν, ∀ I : Idx ι n 1,
      ((retained s).starProjection a : Lp (Arr ℂ ι n 1) 2 ν) q I =
        if (I 0).1 ∈ s then (a : Lp (Arr ℂ ι n 1) 2 ν) q I else 0 := by
  have hm : mask s a ∈ retained s := by
    change mask s a - mask s (mask s a) = 0
    apply sub_eq_zero.mpr
    apply label_eq
    filter_upwards [mask_apply s a, mask_apply s (mask s a)] with q hq hq'
    intro I
    by_cases h : (I 0).1 ∈ s <;> simp [hq I, hq' I, h]
  have ho : a - mask s a ∈ (retained s)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro b hb
    have he : mask s b = b := (sub_eq_zero.mp hb).symm
    change ⟪(b : Lp (Arr ℂ ι n 1) 2 ν),
      ((a - mask s a : FormSp ℂ ν 1) : Lp (Arr ℂ ι n 1) 2 ν)⟫_ℂ = 0
    rw [L2.inner_def]
    apply integral_eq_zero_of_ae
    filter_upwards [mask_apply s b, mask_apply s a,
      Lp.coeFn_sub (a : Lp (Arr ℂ ι n 1) 2 ν) (mask s a : Lp (Arr ℂ ι n 1) 2 ν)] with q hbq haq hsub
    rw [show (((a - mask s a : FormSp ℂ ν 1) : Lp (Arr ℂ ι n 1) 2 ν) q) =
      (a : Lp (Arr ℂ ι n 1) 2 ν) q - (mask s a : Lp (Arr ℂ ι n 1) 2 ν) q from hsub]
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    apply Finset.sum_eq_zero
    intro I _
    by_cases h : (I 0).1 ∈ s
    · simp [PiLp.sub_apply, haq I, h]
    · have hz : (b : Lp (Arr ℂ ι n 1) 2 ν) q I = 0 := by
        simpa [he, h] using hbq I
      simp [hz]
  have hproj : (retained s).starProjection a = mask s a := by
    have hp : (retained s).starProjection (a - mask s a) = 0 :=
      (Submodule.starProjection_apply_eq_zero_iff _).mpr ho
    rw [map_sub, Submodule.starProjection_eq_self_iff.mpr hm] at hp
    exact sub_eq_zero.mp hp
  rw [hproj]
  exact mask_apply s a

open Classical in
theorem retained_label_mul (s : Set ι) (a : FormSp ℂ ν 1) :
    IsLabelMul (fun l => if l 0 ∈ s then 1 else 0) a ((retained s).starProjection a) := by
  filter_upwards [retained_projection_apply s a] with q hq
  intro I
  by_cases h : (I 0).1 ∈ s <;> simp [labels, hq I, h]

open Classical in
theorem label_mul_projection_unique (s : Set ι) (a b : FormSp ℂ ν 1)
    (h : IsLabelMul (fun l => if l 0 ∈ s then 1 else 0) a b) :
    b = (retained s).starProjection a := by
  apply label_eq
  filter_upwards [h, retained_label_mul s a] with q hq hq' I
  exact (hq I).trans (hq' I).symm

theorem retained_components_zero (s : Set ι) (a : FormSp ℂ ν 1)
    (ha : a ∈ retained s) :
    ∀ᵐ q ∂ν, ∀ I : Idx ι n 1, (I 0).1 ∉ s → a.val q I = 0 := by
  have hp := (Submodule.starProjection_eq_self_iff (K := retained s)).mpr ha
  filter_upwards [retained_projection_apply s a] with q hq I hI
  simpa [hp, hI] using hq I

theorem orthogonal_components_zero (s : Set ι) (a : FormSp ℂ ν 1)
    (ha : a ∈ (retained s)ᗮ) :
    ∀ᵐ q ∂ν, ∀ I : Idx ι n 1, (I 0).1 ∈ s → a.val q I = 0 := by
  have hp := (Submodule.starProjection_apply_eq_zero_iff (retained s)).mpr ha
  filter_upwards [retained_projection_apply s a, Lp.coeFn_zero (Arr ℂ ι n 1) 2 ν]
    with q hq hzero I hI
  have hi := hq I
  rw [hp] at hi
  change (0 : Lp (Arr ℂ ι n 1) 2 ν) q I = _ at hi
  have hz : (0 : Lp (Arr ℂ ι n 1) 2 ν) q = (0 : Arr ℂ ι n 1) := hzero
  rw [hz] at hi
  simpa [hI] using hi.symm

end SigmaModel.ScreenWaveProof
