module

public import SigmaModel.Statements.Bg.Sphere.Bridges

/-!
# HarmonicDefs

The normalized projection at L458–L459 in the two tensor notations.


-/

public section

namespace SigmaModel.Bg

theorem Harmonics.isSymmetricTraceless_iff_mem {n l : ℕ} (T : SpinTensor n l) :
    IsSymmetricTraceless T ↔ T ∈ symTraceless n l := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun a b hab I => ?_⟩
    have hl : 2 ≤ l := by
      have := a.2; have := b.2
      have : a.val ≠ b.val := fun h => hab (Fin.ext h)
      omega
    set i0 : Fin l := ⟨0, by omega⟩
    set i1 : Fin l := ⟨1, by omega⟩
    have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
    obtain ⟨σ, hσ0, hσ1⟩ : ∃ σ : Equiv.Perm (Fin l), σ i0 = a ∧ σ i1 = b := by
      let τ := Equiv.swap i0 a
      refine ⟨(Equiv.swap (τ i1) b) * τ, ?_, ?_⟩
      · have h3 : τ i0 = a := Equiv.swap_apply_left _ _
        have h4 : τ i1 ≠ a := fun h => h01 (τ.injective (h3.trans h.symm))
        simp only [Equiv.Perm.mul_apply, h3]
        exact Equiv.swap_apply_of_ne_of_ne h4.symm hab
      · simp
    have h5 := h2 hl (I ∘ σ)
    refine (Finset.sum_congr rfl fun k _ => ?_).trans h5
    rw [← h1 σ]
    refine congrArg (WithLp.ofLp T) ?_
    funext j
    simp only [Function.comp_apply, Function.update_apply]
    by_cases hj1 : j = i1
    · subst hj1
      simp [hσ1, i1]
    · by_cases hj0 : j = i0
      · subst hj0
        simp [hσ0, hab, h01, i0, i1]
      · have e1 : σ j ≠ b := fun h => hj1 (σ.injective (h.trans hσ1.symm))
        have e0 : σ j ≠ a := fun h => hj0 (σ.injective (h.trans hσ0.symm))
        have : j ≠ ⟨1, by omega⟩ := hj1
        have : j ≠ ⟨0, by omega⟩ := hj0
        simp [*]
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun h i => h2 _ _ (by simp [Fin.ext_iff]) i⟩

theorem HarmonicDefs.proof : HarmonicDefs.Stmt := by
  intro n l P c h
  obtain ⟨hc, hP, h1⟩ := h
  have key (T) : P T = (symTraceless n l).starProjection T := by
    symm
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
      ((Harmonics.isSymmetricTraceless_iff_mem _).1 (hP T).1) fun S hS => ?_
    exact (hP T).2 S ((Harmonics.isSymmetricTraceless_iff_mem _).2 hS)
  refine ⟨key, fun q => ?_⟩
  have h2 := h1 q
  have e : spinPower l (q : Amb n) = tensorPow l (q : Amb n) := rfl
  rw [spinHarmonic, key, e] at h2 ⊢
  rw [norm_smul, Real.norm_of_nonneg hc.le] at h2
  rw [harmonic, eq_inv_of_mul_eq_one_left h2]

end SigmaModel.Bg
