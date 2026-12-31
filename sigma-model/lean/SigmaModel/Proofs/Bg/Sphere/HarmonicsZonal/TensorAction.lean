module

public import SigmaModel.Proofs.Bg.Sphere.HarmonicsZonal.TensorForm
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-!
# Orthogonal action for HarmonicZonal

The stabilizer action on the harmonic tensor and on its polynomial at L3383.
-/

public section

namespace SigmaModel.Bg.HarmonicsZonal

noncomputable section

open Function Finset
open scoped RealInnerProductSpace

private abbrev axis {n : ℕ} (i : Fin n) : Amb n := EuclideanSpace.single i 1

private theorem transpose_entry {n : ℕ} (g : Amb n ≃ₗᵢ[ℝ] Amb n) (i j : Fin n) :
    g (axis j) i = g.symm (axis i) j := by
  simpa [axis, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right] using
    g.inner_map_eq_flip (axis j) (axis i)

theorem tensorForm_rotate {n l : ℕ} (g : Amb n ≃ₗᵢ[ℝ] Amb n) (T : SpinTensor n l)
    (v : Fin l → Amb n) : tensorForm (tensorRot g T) v = tensorForm T (g.symm ∘ v) := by
  let A := tensorForm (tensorRot g T)
  let C := (tensorForm T).compContinuousLinearMap
    (fun _ => g.symm.toLinearIsometry.toContinuousLinearMap)
  have h : A.toMultilinearMap = C.toMultilinearMap := by
    apply Module.Basis.ext_multilinear (fun _ => (EuclideanSpace.basisFun (Fin n) ℝ).toBasis)
    intro i
    simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    change A (fun a => axis (i a)) = C (fun a => axis (i a))
    rw [show A _ = tensorRot g T i from tensorForm_axis _ i]
    change (∑ j, T j * ∏ a, g (axis (j a)) (i a)) = tensorForm T (fun a => g.symm (axis (i a)))
    simp only [tensorForm_apply, transpose_entry g]
  exact DFunLike.congr_fun h v

private theorem rotate_adjoint {n l : ℕ} (g : Amb n ≃ₗᵢ[ℝ] Amb n) (T S : SpinTensor n l) :
    inner ℝ (tensorRot g T) S = inner ℝ T (tensorRot g.symm S) := by
  have h (g : Amb n ≃ₗᵢ[ℝ] Amb n) (T : SpinTensor n l) (i : Fin l → Fin n) :
      tensorRot g T i = ∑ j, T j * ∏ a, g (axis (j a)) (i a) := rfl
  simp only [PiLp.inner_apply, RCLike.inner_apply, RCLike.conj_to_real, h, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [show (∏ a, g.symm (axis (j a)) (i a)) = ∏ a, g (axis (i a)) (j a) by
    simp only [← transpose_entry g]]
  ring

private theorem rotate_traceless {n l : ℕ} (hn : 0 < n) (g : Amb n ≃ₗᵢ[ℝ] Amb n)
    {T : SpinTensor n l} (hT : IsSymmetricTraceless T) : IsSymmetricTraceless (tensorRot g T) := by
  constructor
  · intro σ i
    simp only [← tensorForm_axis (tensorRot g T), tensorForm_rotate]
    exact tensorForm_symm hT σ (fun a => g.symm (axis (i a)))
  · intro hl i
    let a : Fin l := ⟨0, by omega⟩
    let b : Fin l := ⟨1, by omega⟩
    have hab : a ≠ b := by simp [a, b, Fin.ext_iff]
    simp only [← tensorForm_axis (tensorRot g T), tensorForm_rotate]
    have ht := tensorForm_trace hn hT ((EuclideanSpace.basisFun (Fin n) ℝ).map g.symm)
      (fun k => g.symm (axis (i k))) hab
    have hu (k : Fin n) :
        (fun j => g.symm (axis (update (update i a k) b k j))) =
          update (update (fun j => g.symm (axis (i j))) a (g.symm (axis k))) b
            (g.symm (axis k)) := by
      change (g.symm ∘ axis) ∘ update (update i a k) b k = _
      rw [comp_update, comp_update]
      rfl
    change (∑ k, tensorForm T (fun j => g.symm (axis (update (update i a k) b k j)))) = 0
    simpa only [OrthonormalBasis.map_apply, EuclideanSpace.basisFun_apply, ← hu] using ht

theorem tensorForm_invariant {n l : ℕ} {T : SpinTensor n l} (e : Sph n)
    (h : ∀ g : Amb n ≃ₗᵢ[ℝ] Amb n, g e = (e : Amb n) → tensorRot g T = T)
    (g : Amb n ≃ₗᵢ[ℝ] Amb n) (hg : g e = (e : Amb n)) (v : Fin l → Amb n) :
    tensorForm T (g ∘ v) = tensorForm T v := by
  have h' := tensorForm_rotate g.symm T v
  rw [h g.symm ((g.symm_apply_eq).2 hg.symm), LinearIsometryEquiv.symm_symm] at h'
  exact h'.symm

theorem harmonic_fixed {n l : ℕ} (hn : 0 < n) {P : SpinTensor n l →L[ℝ] SpinTensor n l}
    {c : ℝ} (h : IsSpinHarmonic P c) (e : Sph n) (g : Amb n ≃ₗᵢ[ℝ] Amb n)
    (hg : g e = (e : Amb n)) : tensorRot g (spinHarmonic P c e) = spinHarmonic P c e := by
  let V := spinHarmonic P c e
  let U := tensorRot g V
  have hs : IsSymmetricTraceless V := by
    refine ⟨fun σ i => ?_, fun hl i => ?_⟩
    · simp [V, spinHarmonic, (h.2.1 _).1.1 σ i]
    · simp only [V, spinHarmonic, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ← mul_sum]
      rw [(h.2.1 _).1.2 hl i, mul_zero]
  have hu := rotate_traceless hn g hs
  have hsub : IsSymmetricTraceless (U - V) := by
    refine ⟨fun σ i => ?_, fun hl i => ?_⟩
    · simp [U, hu.1 σ i, hs.1 σ i]
    · simp only [WithLp.ofLp_sub, Pi.sub_apply, sum_sub_distrib, U]
      rw [hu.2 hl i, hs.2 hl i, sub_zero]
  have hvpair (S : SpinTensor n l) (hS : IsSymmetricTraceless S) :
      inner ℝ V S = c * tensorForm S (fun _ => (e : Amb n)) := by
    simp only [V, spinHarmonic, real_inner_smul_left, tensorForm_diag]
    have hz := (h.2.1 (spinPower l (e : Amb n))).2 S hS
    rw [inner_sub_left, sub_eq_zero] at hz
    rw [hz]
  have hz : inner ℝ U (U - V) = inner ℝ V (U - V) := by
    rw [rotate_adjoint, hvpair _ (rotate_traceless hn g.symm hsub), hvpair _ hsub,
      tensorForm_rotate]
    rw [LinearIsometryEquiv.symm_symm]
    change c * tensorForm (U - V) (fun _ => g e) = _
    rw [hg]
  have hzero : inner ℝ (U - V) (U - V) = 0 := by
    rw [inner_sub_left, sub_eq_zero, hz]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hzero)

end

end SigmaModel.Bg.HarmonicsZonal
