module

public import SigmaModel.Proofs.Bg.Sphere.Harmonics.Trace
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-!
# Tensor powers and orthogonal projection

The algebra of the normalized symmetric traceless tensor at L458–L459,
and its homogeneous extension at L7680.
-/

public section

namespace SigmaModel.Bg.Harmonics

noncomputable section

open Finset

private abbrev axis {n : ℕ} (i : Fin n) : Amb n := EuclideanSpace.single i 1

private def entry {n : ℕ} (g : Amb n ≃ₗᵢ[ℝ] Amb n) (i j : Fin n) : ℝ := g (axis j) i

private theorem entry_symm {n : ℕ} (g : Amb n ≃ₗᵢ[ℝ] Amb n) (i j : Fin n) :
    entry g i j = entry g.symm j i := by
  have h := g.inner_map_eq_flip (axis j) (axis i)
  simpa [entry, axis, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right] using h

private theorem entry_columns {n : ℕ} (g : Amb n ≃ₗᵢ[ℝ] Amb n) (i j : Fin n) :
    (∑ k, entry g k i * entry g k j) = if i = j then 1 else 0 := by
  have h := g.inner_map_map (axis j) (axis i)
  rw [PiLp.inner_apply] at h
  simpa [entry, axis, EuclideanSpace.inner_single_left, PiLp.single_apply, eq_comm] using h

private theorem rotate_apply {n l : ℕ} (g : Amb n ≃ₗᵢ[ℝ] Amb n) (T : SpinTensor n l)
    (i : Fin l → Fin n) :
    tensorRot g T i = ∑ j, T j * ∏ a, entry g (i a) (j a) := rfl

private theorem prod_delta {α β : Type*} [Fintype α] [DecidableEq β] (i j : α → β) :
    (∏ a, if i a = j a then (1 : ℝ) else 0) = if i = j then 1 else 0 := by
  classical
  simp [Finset.prod_ite_zero, funext_iff]

private theorem rotate_adjacent {n l : ℕ} (g : Amb n ≃ₗᵢ[ℝ] Amb n) (T : SpinTensor n l) :
    tensorRot g.symm (tensorRot g T) = T := by
  classical
  ext i
  simp only [rotate_apply, sum_mul]
  rw [Finset.sum_comm]
  calc
    _ = ∑ j, T j * ∑ k : Fin l → Fin n, ∏ a, entry g (k a) (j a) * entry g (k a) (i a) := by
      apply sum_congr rfl
      intro j hj
      rw [mul_sum]
      apply sum_congr rfl
      intro k hk
      rw [mul_assoc, ← prod_mul_distrib]
      simp only [← entry_symm g]
    _ = T i := by
      have hk (j : Fin l → Fin n) :
          (∑ k : Fin l → Fin n, ∏ a, entry g (k a) (j a) * entry g (k a) (i a)) =
            if j = i then 1 else 0 := by
        rw [← Fintype.prod_sum (fun a (x : Fin n) => entry g x (j a) * entry g x (i a))]
        simp only [entry_columns, prod_delta]
      simp [hk, mul_ite]

private theorem rotate_inner {n l : ℕ} (g : Amb n ≃ₗᵢ[ℝ] Amb n) (T S : SpinTensor n l) :
    inner ℝ (tensorRot g T) S = inner ℝ T (tensorRot g.symm S) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, RCLike.conj_to_real, rotate_apply,
    mul_sum, sum_mul]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [show (∏ a, entry g.symm (i a) (j a)) = ∏ a, entry g (j a) (i a) by
    simp only [← entry_symm g]]
  ring

theorem tensorRot_norm {n l : ℕ} (g : Amb n ≃ₗᵢ[ℝ] Amb n) (T : SpinTensor n l) :
    ‖tensorRot g T‖ = ‖T‖ := by
  have h := rotate_inner g T (tensorRot g T)
  rw [rotate_adjacent, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg (tensorRot g T), norm_nonneg T]

private theorem map_coordinates {n : ℕ} (g : Amb n ≃ₗᵢ[ℝ] Amb n) (v : Amb n) (i : Fin n) :
    g v i = ∑ j, v j * entry g i j := by
  have hv : (∑ j, v j • axis j) = v := by
    ext k
    simp [axis, Pi.single_apply]
  have h := congrArg (fun w : Amb n => g w i) hv
  simpa [map_sum, entry] using h.symm

theorem spinPower_rotate {n l : ℕ} (g : Amb n ≃ₗᵢ[ℝ] Amb n) (v : Amb n) :
    spinPower l (g v) = tensorRot g (spinPower l v) := by
  classical
  ext i
  change (∏ a, g v (i a)) = _
  simp only [map_coordinates, Fintype.prod_sum, rotate_apply]
  exact sum_congr rfl fun j _ => prod_mul_distrib

theorem spinPower_smul {n l : ℕ} (t : ℝ) (v : Amb n) :
    spinPower l (t • v) = t ^ l • spinPower l v := by
  ext i
  change (∏ a, t * v (i a)) = t ^ l * ∏ a, v (i a)
  simp [prod_mul_distrib]

private theorem rotate_symmetric {n l : ℕ} (g : Amb n ≃ₗᵢ[ℝ] Amb n)
    (T : SpinTensor n l) (hT : T ∈ symTraceless n l)
    (σ : Equiv.Perm (Fin l)) (i : Fin l → Fin n) :
    tensorRot g T (i ∘ σ) = tensorRot g T i := by
  simp only [rotate_apply]
  let e : (Fin l → Fin n) ≃ (Fin l → Fin n) :=
    { toFun := fun j => j ∘ σ.symm
      invFun := fun j => j ∘ σ
      left_inv := fun j => funext fun a => by simp
      right_inv := fun j => funext fun a => by simp }
  refine Fintype.sum_equiv e _ _ fun j => ?_
  change T j * (∏ a, entry g (i (σ a)) (j a)) =
    T (j ∘ σ.symm) * ∏ a, entry g (i a) (j (σ.symm a))
  rw [hT.1 σ.symm j]
  congr 1
  simpa only [Equiv.symm_apply_apply] using
    Equiv.prod_comp σ (fun a => entry g (i a) (j (σ.symm a)))

private theorem prod_updated_entries {n l : ℕ} (g : Amb n ≃ₗᵢ[ℝ] Amb n)
    {a b : Fin l} (hab : a ≠ b) (i j : Fin l → Fin n) (k : Fin n) :
    (∏ d, entry g (Function.update (Function.update i a k) b k d) (j d)) =
      entry g k (j a) * entry g k (j b) *
        ∏ d ∈ (univ.erase a).erase b, entry g (i d) (j d) := by
  let f d := entry g (Function.update (Function.update i a k) b k d) (j d)
  change (∏ d, f d) = _
  rw [← mul_prod_erase univ f (mem_univ a),
    ← mul_prod_erase (univ.erase a) f (mem_erase.mpr ⟨hab.symm, mem_univ b⟩), ← mul_assoc]
  have ha : f a = entry g k (j a) := by simp [f, hab]
  have hb : f b = entry g k (j b) := by simp [f]
  rw [ha, hb]
  congr 1
  refine prod_congr rfl fun d hd => ?_
  exact congrArg (fun x => entry g x (j d)) (by
    rw [Function.update_of_ne (ne_of_mem_erase hd),
      Function.update_of_ne (ne_of_mem_erase (mem_of_mem_erase hd))])

private theorem rotate_traceless {n l : ℕ} (g : Amb n ≃ₗᵢ[ℝ] Amb n)
    (T : SpinTensor n l) (hT : T ∈ symTraceless n l)
    (a b : Fin l) (hab : a ≠ b) (i : Fin l → Fin n) :
    (∑ k, tensorRot g T (Function.update (Function.update i a k) b k)) = 0 := by
  classical
  let f (j : Fin l → Fin n) := ∏ d ∈ (univ.erase a).erase b, entry g (i d) (j d)
  simp only [rotate_apply, prod_updated_entries g hab]
  rw [Finset.sum_comm]
  have hr (j : Fin l → Fin n) :
      (∑ k, T j * (entry g k (j a) * entry g k (j b) * f j)) =
        if j a = j b then T j * f j else 0 := by
    calc
      _ = ∑ k, (entry g k (j a) * entry g k (j b)) * (T j * f j) :=
        sum_congr rfl fun k _ => by ring
      _ = _ := by rw [← sum_mul, entry_columns]; split_ifs <;> simp
  change (∑ j, ∑ k, T j * (entry g k (j a) * entry g k (j b) * f j)) = 0
  simp only [hr]
  apply sum_eq_zero_of_trace T hT hab f
  intro u v huv
  refine prod_congr rfl fun d hd => ?_
  rw [huv d (ne_of_mem_erase (mem_of_mem_erase hd)) (ne_of_mem_erase hd)]

private theorem rotate_mem {n l : ℕ} (g : Amb n ≃ₗᵢ[ℝ] Amb n)
    (T : SpinTensor n l) (hT : T ∈ symTraceless n l) :
    tensorRot g T ∈ symTraceless n l :=
  ⟨rotate_symmetric g T hT, rotate_traceless g T hT⟩

private theorem rotate_sub {n l : ℕ} (g : Amb n ≃ₗᵢ[ℝ] Amb n) (T S : SpinTensor n l) :
    tensorRot g (T - S) = tensorRot g T - tensorRot g S := by
  ext i
  simp [rotate_apply, sub_mul, sum_sub_distrib]

private theorem rotate_smul {n l : ℕ} (g : Amb n ≃ₗᵢ[ℝ] Amb n) (c : ℝ)
    (T : SpinTensor n l) : tensorRot g (c • T) = c • tensorRot g T := by
  ext i
  simp [rotate_apply, mul_sum, mul_assoc]

theorem projection_rotate {n l : ℕ} (g : Amb n ≃ₗᵢ[ℝ] Amb n) (T : SpinTensor n l) :
    (symTraceless n l).starProjection (tensorRot g T) =
      tensorRot g ((symTraceless n l).starProjection T) := by
  let S := symTraceless n l
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact rotate_mem g _ (S.orthogonalProjectionOnto T).property
  intro V hV
  rw [← rotate_sub, rotate_inner]
  exact Submodule.starProjection_inner_eq_zero T _ (rotate_mem g.symm V hV)

theorem harmonic_rotate {n l : ℕ} (P : SpinTensor n l →L[ℝ] SpinTensor n l) (c : ℝ)
    (h : IsSpinHarmonic P c) (g : Amb n ≃ₗᵢ[ℝ] Amb n) (v : Amb n) :
    spinHarmonic P c (g v) = tensorRot g (spinHarmonic P c v) := by
  simp only [spinHarmonic, (HarmonicDefs.proof n l P c h).1, spinPower_rotate,
    projection_rotate, rotate_smul]

theorem harmonic_smul {n l : ℕ} (P : SpinTensor n l →L[ℝ] SpinTensor n l)
    (c t : ℝ) (v : Amb n) : spinHarmonic P c (t • v) = t ^ l • spinHarmonic P c v := by
  simp [spinHarmonic, spinPower_smul, smul_comm c (t ^ l)]

end

end SigmaModel.Bg.Harmonics
