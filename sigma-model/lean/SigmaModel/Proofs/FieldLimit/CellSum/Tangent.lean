module

public import SigmaModel.Proofs.Bg.Forms.Classes.FieldClass
public import SigmaModel.Proofs.Cost.Adjoint.FibreNorm
public import SigmaModel.Proofs.Cost.TraceLow.Hat

/-! Pointwise tangent projection of real one-form arrays, used by FieldLiftCellSum
at L8029–L8033. -/

public section

open MeasureTheory
open scoped InnerProductSpace ENNReal

namespace SigmaModel.FieldCellSum

open FormCalc

noncomputable section

variable {S : Type*} [Fintype S] {n : ℕ}

/-- Remove the radial component at each site of a real one-form array. -/
@[expose] def tangentComponents (q : Config S n) (W : Idx S n 1 → ℝ) :
    Idx S n 1 → ℝ :=
  fun I => W I - (q (I 0).1 : Amb n) (I 0).2 *
    (∑ j, (q (I 0).1 : Amb n) j * W (fun _ => ((I 0).1, j)))

private theorem arr_apply (W : Idx S n 1 → ℝ) (I : Idx S n 1) :
    arr W I = W I := by
  simp [arr]

private theorem spin_sq (q : Sph n) : ∑ j, (q : Amb n) j ^ 2 = 1 := by
  have h : ‖(q : Amb n)‖ ^ 2 = 1 := by simp
  rw [EuclideanSpace.norm_sq_eq] at h
  simpa only [Real.norm_eq_abs, sq_abs] using h

/-- Summation over the single site-coordinate index of a one-form. -/
theorem sum_one_index (f : Idx S n 1 → ℝ) :
    ∑ I, f I = ∑ x : S, ∑ j : Fin n, f (fun _ => (x, j)) := by
  let e : (S × Fin n) ≃ Idx S n 1 :=
    { toFun := fun x _ => x
      invFun := fun I => I 0
      left_inv := fun _ => rfl
      right_inv := fun I => funext fun k => congrArg I (Subsingleton.elim 0 k) }
  rw [← e.sum_comp f, Fintype.sum_prod_type]
  rfl

theorem tangentComponents_mem (q : Config S n) (W : Idx S n 1 → ℝ) :
    arr (tangentComponents q W) ∈ fibre ℝ q 1 := by
  refine ⟨fun _ k l h => (h (Subsingleton.elim k l)).elim, ?_⟩
  intro I k x
  have hk : k = 0 := Subsingleton.elim _ _
  subst k
  simp only [arr_apply, tangentComponents, Function.update_self, mul_sub,
    Finset.sum_sub_distrib]
  have he (j : Fin n) : Function.update I 0 (x, j) = fun _ => (x, j) := by
    funext k
    have : k = 0 := Subsingleton.elim _ _
    subst k
    simp
  simp_rw [he]
  simp only [← mul_assoc, ← Finset.sum_mul]
  have hs : (∑ i, (q x : Amb n) i * (q x : Amb n) i) = 1 := by
    simpa only [pow_two] using spin_sq (q x)
  change (∑ j, (q x : Amb n) j * W (fun _ => (x, j))) -
    (∑ j, (q x : Amb n) j * (q x : Amb n) j) *
    (∑ j, (q x : Amb n) j * W (fun _ => (x, j))) = 0
  rw [hs, one_mul, sub_self]

private theorem tangent_residual_inner (q : Config S n) (W : Idx S n 1 → ℝ)
    (v : Arr ℝ S n 1) (hv : v ∈ fibre ℝ q 1) :
    ⟪arr W - arr (tangentComponents q W), v⟫_ℝ = 0 := by
  classical
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, star_trivial, PiLp.sub_apply, arr_apply, tangentComponents,
    sub_sub_cancel]
  rw [sum_one_index]
  apply Finset.sum_eq_zero
  intro x _
  by_cases hn : n = 0
  · subst n
    simp
  have hx := hv.2 (fun _ => (x, (⟨0, Nat.pos_of_ne_zero hn⟩ : Fin n))) 0 x
  have he (I : Idx S n 1) (j : Fin n) :
      Function.update I 0 (x, j) = fun _ => (x, j) := by
    funext k
    have : k = 0 := Subsingleton.elim _ _
    subst k
    simp
  simp only [he] at hx
  change (∑ j, (q x : Amb n) j * v (fun _ => (x, j))) = 0 at hx
  calc
    _ = (∑ j, (q x : Amb n) j * W (fun _ => (x, j))) *
        ∑ j, (q x : Amb n) j * v (fun _ => (x, j)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = 0 := by rw [hx, mul_zero]

theorem tangentComponents_norm_le (q : Config S n) (W : Idx S n 1 → ℝ) :
    ‖arr (tangentComponents q W)‖ ≤ ‖arr W‖ := by
  have h := tangent_residual_inner q W _ (tangentComponents_mem q W)
  rw [inner_sub_left, real_inner_self_eq_norm_sq, sub_eq_zero] at h
  have hs := norm_sub_sq_real (arr W) (arr (tangentComponents q W))
  rw [h] at hs
  nlinarith [sq_nonneg ‖arr W - arr (tangentComponents q W)‖,
    norm_nonneg (arr W), norm_nonneg (arr (tangentComponents q W))]

/-- Pointwise tangential projection commutes with the Hilbert-space form projection. -/
theorem tangentComponents_class {ν : Measure (Config S n)}
    (W : Config S n → Idx S n 1 → ℝ) (hW : MemLp (fun q => arr (W q)) 2 ν)
    (hT : AEStronglyMeasurable (fun q => arr (tangentComponents q (W q))) ν) :
    IsClass (cls ν W) (fun q => tangentComponents q (W q)) := by
  let T := fun q => tangentComponents q (W q)
  have hm : MemLp (fun q => arr (T q)) 2 ν :=
    hW.of_le hT (.of_forall fun q => tangentComponents_norm_le q (W q))
  let v := hW.toLp (fun q => arr (W q))
  let t := hm.toLp (fun q => arr (T q))
  have ht : t ∈ formSpace ℝ ν 1 := by
    filter_upwards [hm.coeFn_toLp] with q hq
    rw [show t q = arr (T q) from hq]
    exact tangentComponents_mem q (W q)
  let z : FormSp ℝ ν 1 := ⟨t, ht⟩
  have he : (formSpace ℝ ν 1).orthogonalProjectionOnto v = z := by
    let d := (formSpace ℝ ν 1).orthogonalProjectionOnto v - z
    have hin : ⟪v - t, d.val⟫_ℝ = 0 := by
      rw [L2.inner_def]
      apply integral_eq_zero_of_ae
      filter_upwards [hW.coeFn_toLp, hm.coeFn_toLp, d.property, Lp.coeFn_sub v t]
        with q hq hq' hd hv
      rw [show (v - t) q = v q - t q from hv,
        show v q = arr (W q) from hq, show t q = arr (T q) from hq']
      exact tangent_residual_inner q (W q) (d.val q) hd
    have hd : ⟪d, d⟫_ℝ = 0 := by
      rw [show ⟪d, d⟫_ℝ =
        ⟪(formSpace ℝ ν 1).orthogonalProjectionOnto v, d⟫_ℝ - ⟪z, d⟫_ℝ
        from inner_sub_left _ _ _,
        Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]
      change ⟪v, d.val⟫_ℝ - ⟪t, d.val⟫_ℝ = 0
      rwa [← inner_sub_left]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hd)
  unfold cls
  rw [dite_eq_left hW, he]
  exact hm.coeFn_toLp

/-- Tangential projection preserves measurability for arrays with measurable parameters. -/
theorem measurable_tangentComponents {X : Type*} [MeasurableSpace X]
    (q : X → Config S n) (W : X → Idx S n 1 → ℝ)
    (hq : Measurable q) (hW : Measurable W) :
    Measurable (fun x => arr (tangentComponents (q x) (W x))) := by
  have hm : Measurable (fun x => tangentComponents (q x) (W x)) := by
    apply Measurable.of_eval
    intro I
    have hcoord (s : S) (j : Fin n) : Measurable fun x => (q x s : Amb n) j := by
      have hc : Continuous (fun u : Config S n => (u s : Amb n) j) :=
        (PiLp.continuous_apply 2 _ j).comp
          (continuous_subtype_val.comp (continuous_apply s))
      exact hc.measurable.comp hq
    exact ((measurable_pi_apply I).comp hW).sub
      ((hcoord _ _).mul (Finset.measurable_sum _ fun j _ =>
        (hcoord _ j).mul ((measurable_pi_apply (fun _ => ((I 0).1, j))).comp hW)))
  have ha : Continuous (arr : (Idx S n 1 → ℝ) → Arr ℝ S n 1) := by
    apply (PiLp.continuous_toLp 2 _).comp
    exact continuous_pi fun I => continuous_const.mul (continuous_apply I)
  exact ha.measurable.comp hm



end

end SigmaModel.FieldCellSum
