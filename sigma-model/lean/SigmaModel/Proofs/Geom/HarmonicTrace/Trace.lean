module

public import SigmaModel.Proofs.Bg.Sphere.Harmonics.Defs
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Contraction and the harmonic trace decomposition (P2:L5139–5142)

The contraction of a tensor power removes two slots and supplies the squared radius.
-/

public section

namespace SigmaModel.HarmonicTrace

open Bg Finset
open scoped InnerProductSpace

noncomputable section

/-- Contract the first two slots of a tensor. -/
@[expose] def contract (n r : ℕ) : SpinTensor n (r + 2) →ₗ[ℝ] SpinTensor n r where
  toFun T := WithLp.toLp 2 fun i => ∑ j : Fin n, T (Fin.cons j (Fin.cons j i))
  map_add' T U := by
    ext i
    simp [Finset.sum_add_distrib]
  map_smul' a T := by
    ext i
    simp [Finset.mul_sum]

theorem contract_apply {n r : ℕ} (T : SpinTensor n (r + 2)) (i : Fin r → Fin n) :
    contract n r T i = ∑ j : Fin n, T (Fin.cons j (Fin.cons j i)) := rfl

theorem contract_power {n r : ℕ} (z : Amb n) :
    contract n r (spinPower (r + 2) z) = ‖z‖ ^ 2 • spinPower r z := by
  ext i
  simp only [contract_apply, spinPower, PiLp.smul_apply, smul_eq_mul]
  simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  simp_rw [← mul_assoc]
  rw [← sum_mul, EuclideanSpace.norm_sq_eq]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [Real.norm_eq_abs, sq_abs, pow_two]

private def powerSpan (n r : ℕ) : Submodule ℝ (SpinTensor n r) :=
  Submodule.span ℝ (Set.range (spinPower r : Amb n → SpinTensor n r))

private theorem power_mem {n r : ℕ} (z : Amb n) : spinPower r z ∈ powerSpan n r :=
  Submodule.subset_span ⟨z, rfl⟩

private theorem powerSpan_symmetric {n r : ℕ} {T : SpinTensor n r}
    (hT : T ∈ powerSpan n r) (σ : Equiv.Perm (Fin r)) (i : Fin r → Fin n) :
    T (i ∘ σ) = T i := by
  induction hT using Submodule.span_induction with
  | mem T hT =>
    obtain ⟨z, rfl⟩ := hT
    exact Equiv.prod_comp σ (fun a => z (i a))
  | zero => simp
  | add T U _ _ hT hU => simp [hT, hU]
  | smul a T _ hT => simp [hT]

private theorem update_eq_cons {n r : ℕ} (i : Fin (r + 2) → Fin n) (j : Fin n) :
    Function.update (Function.update i 0 j) 1 j =
      Fin.cons j (Fin.cons j (Fin.tail (Fin.tail i))) := by
  funext a
  refine Fin.cases ?_ (fun b => Fin.cases ?_ (fun c => ?_) b) a
  · simp
  · simp
  · simp [Fin.tail, Fin.ext_iff]

private theorem traceless_of_contract_zero {n r : ℕ} {T : SpinTensor n (r + 2)}
    (hT : T ∈ powerSpan n (r + 2)) (h : contract n r T = 0) :
    IsSymmetricTraceless T := by
  refine ⟨powerSpan_symmetric hT, fun _ i => ?_⟩
  have he := congrArg (fun U : SpinTensor n r => U (Fin.tail (Fin.tail i))) h
  simp only [contract_apply, PiLp.zero_apply] at he
  have h0 : (⟨0, by omega⟩ : Fin (r + 2)) = 0 := Fin.ext (by simp)
  have h1 : (⟨1, by omega⟩ : Fin (r + 2)) = 1 := Fin.ext (by simp)
  simpa only [h0, h1, update_eq_cons] using he

/-- For degree zero or one every homogeneous polynomial has a traceless coefficient. -/
theorem low_degree {n r : ℕ} (hr : r < 2) (T : SpinTensor n r) :
    ∃ H : SpinTensor n r, IsSymmetricTraceless H ∧
      ∀ z : Amb n, inner ℝ T (spinPower r z) = inner ℝ H (spinPower r z) := by
  let S := powerSpan n r
  let H := S.orthogonalProjectionOnto T
  refine ⟨H, ⟨powerSpan_symmetric H.property, fun h _ => by omega⟩, fun z => ?_⟩
  have ho := S.starProjection_inner_eq_zero T (spinPower r z) (power_mem z)
  rw [inner_sub_left, sub_eq_zero] at ho
  exact ho

/-- Split a homogeneous polynomial into its traceless part and a radial factor
times a polynomial two degrees lower. -/
theorem split_trace {n r : ℕ} (T : SpinTensor n (r + 2)) :
    ∃ H : SpinTensor n (r + 2), IsSymmetricTraceless H ∧
      ∃ U : SpinTensor n r, ∀ z : Amb n,
        inner ℝ T (spinPower (r + 2) z) =
          inner ℝ H (spinPower (r + 2) z) + ‖z‖ ^ 2 * inner ℝ U (spinPower r z) := by
  let S := powerSpan n (r + 2)
  let t : S := S.orthogonalProjectionOnto T
  let D : S →ₗ[ℝ] SpinTensor n r := (contract n r).comp S.subtype
  let K := D.ker
  let h : S := K.starProjection t
  have hh : h ∈ K := (K.orthogonalProjectionOnto t).property
  have ht : t - h ∈ D.adjoint.range := by
    rw [← D.orthogonal_ker]
    exact Submodule.sub_starProjection_mem_orthogonal t
  obtain ⟨U, hU⟩ := ht
  refine ⟨h, traceless_of_contract_zero h.property (LinearMap.mem_ker.mp hh), U, ?_⟩
  intro z
  let p : S := ⟨spinPower (r + 2) z, power_mem z⟩
  have hproj := S.starProjection_inner_eq_zero T (spinPower (r + 2) z) (power_mem z)
  rw [inner_sub_left, sub_eq_zero] at hproj
  have hp : D p = ‖z‖ ^ 2 • spinPower r z := contract_power z
  have had := D.adjoint_inner_left p U
  rw [hU, inner_sub_left, hp, real_inner_smul_right, Submodule.coe_inner,
    Submodule.coe_inner] at had
  rw [hproj]
  rw [← had]
  change _ = _ + (_ - _)
  abel

end

end SigmaModel.HarmonicTrace
