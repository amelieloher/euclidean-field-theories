module

public import SigmaModel.Proofs.Bg.Sphere.Harmonics.Algebra

/-!
# Harmonics

Existence of the normalized symmetric traceless tensor at L458–L459.
The real part of a power of the complex vector with coordinates `1, I, 0, …`
detects nonvanishing, including in degree zero.
-/

public section

namespace SigmaModel.Bg

open Finset Harmonics

noncomputable section

private def complexAxisPair {n : ℕ} (a b j : Fin n) : ℂ :=
  if j = a then 1 else if j = b then Complex.I else 0

private theorem complexAxisPair_null {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    (∑ j, complexAxisPair a b j * complexAxisPair a b j) = 0 := by
  classical
  have he : (∑ j ∈ univ.erase a, complexAxisPair a b j * complexAxisPair a b j) =
      Complex.I * Complex.I := by
    calc
      _ = complexAxisPair a b b * complexAxisPair a b b := by
        apply sum_eq_single b
        · intro j hj hjb
          simp [complexAxisPair, ne_of_mem_erase hj, hjb]
        · simp [hab.symm]
      _ = _ := by simp [complexAxisPair, hab.symm]
  rw [← sum_erase_add _ _ (mem_univ a), he]
  simp [complexAxisPair, ← pow_two, Complex.I_sq]

private def witness {n : ℕ} (l : ℕ) (a b : Fin n) : SpinTensor n l :=
  WithLp.toLp 2 fun i => (∏ d, complexAxisPair a b (i d)).re

private theorem witness_mem {n l : ℕ} {a b : Fin n} (hab : a ≠ b) :
    witness l a b ∈ symTraceless n l := by
  classical
  constructor
  · intro σ i
    exact congrArg Complex.re (Equiv.prod_comp σ (fun d => complexAxisPair a b (i d)))
  · intro s t hst i
    change (∑ j, Complex.re (∏ d, complexAxisPair a b
      (Function.update (Function.update i s j) t j d))) = 0
    have hprod (j : Fin n) :
        (∏ d, complexAxisPair a b (Function.update (Function.update i s j) t j d)) =
          (complexAxisPair a b j * complexAxisPair a b j) *
            ∏ d ∈ (univ.erase s).erase t, complexAxisPair a b (i d) := by
      let f d := complexAxisPair a b (Function.update (Function.update i s j) t j d)
      change (∏ d, f d) = _
      rw [← mul_prod_erase univ f (mem_univ s),
        ← mul_prod_erase _ f (mem_erase.mpr ⟨hst.symm, mem_univ t⟩), ← mul_assoc]
      have hs : f s = complexAxisPair a b j := by simp [f, hst]
      have ht : f t = complexAxisPair a b j := by simp [f]
      rw [hs, ht]
      congr 1
      refine prod_congr rfl fun d hd => ?_
      dsimp only [f]
      rw [Function.update_of_ne (ne_of_mem_erase hd),
        Function.update_of_ne (ne_of_mem_erase (mem_of_mem_erase hd))]
    simp_rw [hprod]
    change (∑ j, Complex.reLm ((complexAxisPair a b j * complexAxisPair a b j) * _)) = 0
    rw [← map_sum, ← sum_mul, complexAxisPair_null hab, zero_mul, map_zero]

private theorem inner_power_witness {n l : ℕ} (a b : Fin n) :
    inner ℝ (spinPower l (EuclideanSpace.single a 1)) (witness l a b) = 1 := by
  classical
  have h (i : Fin l → Fin n) :
      spinPower l (EuclideanSpace.single a (1 : ℝ)) i =
        if i = (fun _ => a) then 1 else 0 := by
    change (∏ d, (EuclideanSpace.single a (1 : ℝ)) (i d)) = _
    simp [PiLp.single_apply, prod_ite_zero, funext_iff]
  have hw : witness l a b (fun _ => a) = 1 := by
    simp [witness, complexAxisPair]
  simp only [PiLp.inner_apply, RCLike.inner_apply, RCLike.conj_to_real]
  simp [h, hw, mul_ite]

private theorem projected_power_ne_zero {n l : ℕ} {a b : Fin n} (hab : a ≠ b) :
    (symTraceless n l).starProjection (spinPower l (EuclideanSpace.single a 1)) ≠ 0 := by
  intro h
  have ho := Submodule.starProjection_inner_eq_zero (spinPower l (EuclideanSpace.single a 1))
    (witness l a b) (witness_mem hab)
  rw [h, sub_zero, inner_power_witness] at ho
  exact one_ne_zero ho

theorem Harmonics.proof : Harmonics.Stmt := by
  intro n l hn
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  let e : Amb n := EuclideanSpace.single a 1
  let S := symTraceless n l
  let m : ℝ := ‖S.starProjection (spinPower l e)‖
  have hab : a ≠ b := by simp [a, b, Fin.ext_iff]
  have hm : 0 < m := norm_pos_iff.mpr (projected_power_ne_zero hab)
  refine ⟨S.starProjection, m⁻¹, inv_pos.mpr hm, fun T => ⟨?_, ?_⟩, fun q => ?_⟩
  · exact (isSymmetricTraceless_iff_mem _).mpr (S.orthogonalProjectionOnto T).property
  · exact fun U hU => Submodule.starProjection_inner_eq_zero T U
      ((isSymmetricTraceless_iff_mem U).mp hU)
  have hnorm : ‖e‖ = ‖(q : Amb n)‖ := by
    have hq : ‖(q : Amb n)‖ = 1 := by simp
    simp [e, hq, PiLp.norm_single]
  let g : Amb n ≃ₗᵢ[ℝ] Amb n := (ℝ ∙ (e - (q : Amb n)))ᗮ.reflection
  have hg : g e = (q : Amb n) := Submodule.reflection_sub hnorm
  change ‖m⁻¹ • S.starProjection (spinPower l (q : Amb n))‖ = 1
  rw [← hg, spinPower_rotate, projection_rotate, norm_smul, tensorRot_norm, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hm)]
  exact inv_mul_cancel₀ hm.ne'

end

end SigmaModel.Bg
