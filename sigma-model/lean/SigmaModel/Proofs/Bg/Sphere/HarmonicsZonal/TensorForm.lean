module

public import SigmaModel.Statements.Bg.Sphere.Harmonics
public import Mathlib.Analysis.InnerProductSpace.CanonicalTensor
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.LinearAlgebra.Multilinear.Basis

/-!
# Tensor contraction for HarmonicZonal and HarmonicChartTrace

The scalar multilinear form of a tensor, and its trace in an orthonormal basis,
for the harmonicity and stabilizer arguments at L3381–L3383 and L3496–L3498.
-/

public section

namespace SigmaModel.Bg.HarmonicsZonal

noncomputable section

open Finset
open scoped RealInnerProductSpace

/-- The multilinear form whose coefficients in the coordinate basis are the tensor entries. -/
def tensorForm {n l : ℕ} (T : SpinTensor n l) :
    ContinuousMultilinearMap ℝ (fun _ : Fin l => Amb n) ℝ :=
  ∑ j : Fin l → Fin n, T j •
    (ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin l) ℝ).compContinuousLinearMap
      (fun a => EuclideanSpace.proj (j a))

theorem tensorForm_apply {n l : ℕ} (T : SpinTensor n l) (v : Fin l → Amb n) :
    tensorForm T v = ∑ j : Fin l → Fin n, T j * ∏ a, v a (j a) := by
  simp [tensorForm, smul_eq_mul]

theorem tensorForm_axis {n l : ℕ} (T : SpinTensor n l) (i : Fin l → Fin n) :
    tensorForm T (fun a => EuclideanSpace.single (i a) 1) = T i := by
  classical
  have delta (j : Fin l → Fin n) :
      (∏ a, (EuclideanSpace.single (i a) (1 : ℝ)) (j a)) = if j = i then 1 else 0 := by
    simp [prod_ite_zero, funext_iff]
  simp only [tensorForm_apply, delta, mul_ite, mul_one, mul_zero]
  simp

theorem tensorForm_symm {n l : ℕ} {T : SpinTensor n l} (hT : IsSymmetricTraceless T)
    (σ : Equiv.Perm (Fin l)) (v : Fin l → Amb n) :
    tensorForm T (v ∘ σ) = tensorForm T v := by
  classical
  simp only [tensorForm_apply, Function.comp_apply]
  refine Fintype.sum_equiv ((Equiv.arrowCongr σ (Equiv.refl (Fin n)))) _ _ fun j => ?_
  change T j * (∏ a, v (σ a) (j a)) = T (j ∘ σ.symm) * ∏ a, v a (j (σ.symm a))
  rw [hT.1 σ.symm j]
  congr 1
  simpa only [Equiv.symm_apply_apply] using
    Equiv.prod_comp σ (fun a => v a (j (σ.symm a)))

theorem tensorForm_diag {n l : ℕ} (T : SpinTensor n l) (v : Amb n) :
    tensorForm T (fun _ => v) = inner ℝ (spinPower l v) T := by
  simp [tensorForm_apply, PiLp.inner_apply, RCLike.inner_apply, spinPower]

section Restriction

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A multilinear form with the slots outside a finite set held fixed. -/
noncomputable def restrictSlots (A : ContinuousMultilinearMap ℝ (fun _ : ι => E) ℝ)
    (s : Finset ι) (w : ι → E) :
    ContinuousMultilinearMap ℝ (fun _ : {a // a ∈ s} => E) ℝ := by
  classical
  exact (A.iteratedFDerivComponent (Equiv.refl (↑s : Set ι)) (fun a => w a)).compContinuousLinearMap
    (fun _ => ContinuousLinearMap.pi (fun _ : ι => ContinuousLinearMap.id ℝ E))

theorem restrictSlots_apply (A : ContinuousMultilinearMap ℝ (fun _ : ι => E) ℝ)
    (s : Finset ι) (w : ι → E) (v : {a // a ∈ s} → E) :
    restrictSlots A s w v = A (fun a => if h : a ∈ s then v ⟨a, h⟩ else w a) := by
  classical
  simp [restrictSlots]

end Restriction

open Function in
private theorem traceEntries {n l : ℕ} {T : SpinTensor n l}
    (hT : IsSymmetricTraceless T) (v : Fin l → Fin n) {a b : Fin l} (hab : a ≠ b) :
    (∑ k, T (update (update v a k) b k)) = 0 := by
  have hl : 2 ≤ l := by
    have ha := a.isLt
    have hb := b.isLt
    have hv : a.val ≠ b.val := fun h => hab (Fin.ext h)
    omega
  let i : Fin l := ⟨0, by omega⟩
  let j : Fin l := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i, j, Fin.ext_iff]
  let τ := Equiv.swap i a
  have hτ : τ i = a := Equiv.swap_apply_left i a
  have ht : τ j ≠ a := fun h => hij (τ.injective (hτ.trans h.symm))
  let σ := τ.trans (Equiv.swap (τ j) b)
  have hσi : σ i = a := by
    change Equiv.swap (τ j) b (τ i) = a
    rw [hτ, Equiv.swap_apply_of_ne_of_ne ht.symm hab]
  have hσj : σ j = b := Equiv.swap_apply_left (τ j) b
  have hσi' : σ.symm a = i := (σ.symm_apply_eq).2 hσi.symm
  have hσj' : σ.symm b = j := (σ.symm_apply_eq).2 hσj.symm
  refine (sum_congr rfl (fun k _ => (hT.1 σ (update (update v a k) b k)).symm.trans
    ?_)).trans (hT.2 hl (v ∘ σ))
  rw [update_comp_equiv, update_comp_equiv, hσi', hσj']

open Function in
private theorem traceCoordinate {n l : ℕ} (hn : 0 < n) {T : SpinTensor n l}
    (hT : IsSymmetricTraceless T) (v : Fin l → Amb n) {a b : Fin l} (hab : a ≠ b) :
    (∑ k, tensorForm T (update (update v a (EuclideanSpace.single k 1)) b
      (EuclideanSpace.single k 1))) = 0 := by
  classical
  let s : Finset (Fin l) := (univ.erase a).erase b
  let w (k : Fin n) (_ : Fin l) : Amb n := EuclideanSpace.single k 1
  let A := ∑ k, restrictSlots (tensorForm T) s (w k)
  have hmem (i : Fin l) : i ∈ s ↔ i ≠ a ∧ i ≠ b := by
    simp [s, and_comm]
  have hupdate (k : Fin n) (z : Fin l → Amb n) :
      (fun i => if i ∈ s then z i else w k i) = update (update z a (w k a)) b (w k b) := by
    funext i
    simp only [hmem, update_apply, w]
    split_ifs <;> simp_all
  have hA : A.toMultilinearMap = 0 := by
    apply Module.Basis.ext_multilinear (fun _ => (EuclideanSpace.basisFun (Fin n) ℝ).toBasis)
    intro u
    let j (i : Fin l) : Fin n := if h : i ∈ s then u ⟨i, h⟩ else ⟨0, hn⟩
    let z (i : Fin l) : Amb n := EuclideanSpace.single (j i) 1
    have hu (k : Fin n) :
        restrictSlots (tensorForm T) s (w k) (fun i => EuclideanSpace.single (u i) 1) =
          T (update (update j a k) b k) := by
      rw [restrictSlots_apply]
      have h₁ : (fun i => if h : i ∈ s then EuclideanSpace.single (u ⟨i, h⟩) (1 : ℝ)
          else w k i) = fun i => if i ∈ s then z i else w k i := by
        funext i
        by_cases h : i ∈ s <;> simp [h, z, j]
      rw [h₁, hupdate]
      have hcomp := tensorForm_axis T (update (update j a k) b k)
      change tensorForm T ((fun i => EuclideanSpace.single i 1) ∘ _) = _ at hcomp
      rw [comp_update, comp_update] at hcomp
      exact hcomp
    simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply, zero_apply]
    change A (fun i => EuclideanSpace.single (u i) 1) = 0
    simpa only [A, _root_.sum_apply, hu] using traceEntries hT j hab
  have hh := DFunLike.congr_fun hA (fun i : s => v i)
  change A (fun i : s => v i) = (0 : MultilinearMap ℝ (fun _ : s => Amb n) ℝ) _ at hh
  simpa only [A, _root_.sum_apply, restrictSlots_apply, dite_eq_ite, hupdate, zero_apply] using hh

open Function TensorProduct in
/-- Tracelessness contracts any distinct slots in any orthonormal basis. -/
theorem tensorForm_trace {n l : ℕ} (hn : 0 < n) {T : SpinTensor n l}
    (hT : IsSymmetricTraceless T) {κ : Type*} [Fintype κ]
    (B : OrthonormalBasis κ ℝ (Amb n)) (v : Fin l → Amb n) {a b : Fin l} (hab : a ≠ b) :
    (∑ k, tensorForm T (update (update v a (B k)) b (B k))) = 0 := by
  let A := tensorForm T
  let C := LinearMap.mk₂ ℝ (fun x y => A (update (update v a x) b y))
    (fun x₁ x₂ y => by
      simp_rw [update_comm hab]
      exact A.map_update_add _ _ _ _)
    (fun c x y => by
      simp_rw [update_comm hab]
      exact A.map_update_smul _ _ _ _)
    (fun x y₁ y₂ => A.map_update_add _ _ _ _)
    (fun c x y => A.map_update_smul _ _ _ _)
  have h := congrArg (TensorProduct.lift C)
    ((InnerProductSpace.canonicalCovariantTensor_eq_sum (Amb n) B).symm.trans
      (InnerProductSpace.canonicalCovariantTensor_eq_sum (Amb n)
        (EuclideanSpace.basisFun (Fin n) ℝ)))
  simp only [map_sum, TensorProduct.lift.tmul, C, LinearMap.mk₂_apply,
    EuclideanSpace.basisFun_apply, A] at h
  exact h.trans (traceCoordinate hn hT v hab)

theorem harmonic_pairing {n l : ℕ} {P : SpinTensor n l →L[ℝ] SpinTensor n l}
    {c : ℝ} (h : IsSpinHarmonic P c) (v : Amb n) (S : SpinTensor n l) :
    inner ℝ S (spinHarmonic P c v) = c * tensorForm (P S) (fun _ => v) := by
  have orth (X Y : SpinTensor n l) (hY : IsSymmetricTraceless Y) :
      inner ℝ X Y = inner ℝ (P X) Y := by
    have he := (h.2.1 X).2 Y hY
    rwa [inner_sub_left, sub_eq_zero] at he
  rw [spinHarmonic, real_inner_smul_right, tensorForm_diag]
  congr 1
  calc
    _ = inner ℝ (P S) (P (spinPower l v)) := orth S _ (h.2.1 _).1
    _ = inner ℝ (P (spinPower l v)) (P S) := real_inner_comm _ _
    _ = _ := (orth (spinPower l v) (P S) (h.2.1 _).1).symm

end

end SigmaModel.Bg.HarmonicsZonal
