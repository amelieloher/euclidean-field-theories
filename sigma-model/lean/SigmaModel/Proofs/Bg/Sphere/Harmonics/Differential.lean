module

public import SigmaModel.Statements.Bg.Sphere.Harmonics
public import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-!
# Differentiation of the tensor polynomial

The homogeneous extension of L7680 and the first and second rotation
derivatives used in L3381 and L7748.
-/

public section

namespace SigmaModel.Bg.Harmonics

open Finset

theorem spinPower_smooth {n l : ℕ} : ContDiff ℝ ⊤ (spinPower l : Amb n → SpinTensor n l) := by
  have h : ContDiff ℝ ⊤ (fun (v : Amb n) (i : Fin l → Fin n) => ∏ a, v (i a)) :=
    contDiff_pi.mpr fun i => contDiff_prod fun a _ =>
      (EuclideanSpace.proj (𝕜 := ℝ) (i a)).contDiff
  exact PiLp.contDiff_toLp.comp h

theorem harmonic_smooth {n l : ℕ} (P : SpinTensor n l →L[ℝ] SpinTensor n l) (c : ℝ) :
    ContDiff ℝ ⊤ (spinHarmonic P c) :=
  (P.contDiff.comp spinPower_smooth).const_smul c

/-- First rotation derivative in the ambient space. -/
@[expose] noncomputable def rotateDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    (A : Amb n →L[ℝ] Amb n) (F : Amb n → E) (q : Amb n) : E :=
  fderiv ℝ F q (A q)

theorem rotateDeriv_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    (A : Amb n →L[ℝ] Amb n) {F : Amb n → E} (hF : ContDiff ℝ ⊤ F) :
    ContDiff ℝ ⊤ (rotateDeriv A F) :=
  (hF.fderiv_right (m := ⊤) (by simp)).clm_apply A.contDiff

theorem rotateDeriv_comp {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {n : ℕ}
    (A : Amb n →L[ℝ] Amb n) (B : E →L[ℝ] G) {F : Amb n → E}
    (hF : Differentiable ℝ F) (q : Amb n) :
    rotateDeriv A (B ∘ F) q = B (rotateDeriv A F q) := by
  unfold rotateDeriv
  rw [(B.hasFDerivAt.comp q (hF q).hasFDerivAt).fderiv]
  rfl

theorem rotateDeriv_sum {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    (s : Finset ι) (A : Amb n →L[ℝ] Amb n) (F : ι → Amb n → E) (q : Amb n)
    (hF : ∀ i ∈ s, DifferentiableAt ℝ (F i) q) :
    rotateDeriv A (fun x => ∑ i ∈ s, F i x) q = ∑ i ∈ s, rotateDeriv A (F i) q := by
  unfold rotateDeriv
  rw [fderiv_fun_sum hF, _root_.sum_apply]

private theorem prod_first {ι : Type*} [DecidableEq ι] {n : ℕ} (s : Finset ι)
    (L : ι → Amb n →L[ℝ] ℝ) (q w : Amb n) :
    fderiv ℝ (fun x => ∏ a ∈ s, L a x) q w =
      ∑ a ∈ s, (L a w) * ∏ b ∈ s.erase a, L b q := by
  rw [(HasFDerivAt.finsetProd (u := s) (fun a _ => (L a).hasFDerivAt)).fderiv]
  simp [mul_comm]

private theorem prod_smooth {ι : Type*} {n : ℕ} (s : Finset ι)
    (L : ι → Amb n →L[ℝ] ℝ) : ContDiff ℝ ⊤ (fun x => ∏ a ∈ s, L a x) :=
  contDiff_prod fun a _ => (L a).contDiff

private theorem prod_term_second {ι : Type*} [DecidableEq ι] {n : ℕ} (s : Finset ι)
    (L : ι → Amb n →L[ℝ] ℝ) (A : Amb n →L[ℝ] Amb n) (q : Amb n) (a : ι) :
    rotateDeriv A (fun x => L a (A x) * ∏ b ∈ s.erase a, L b x) q =
      L a (A (A q)) * (∏ b ∈ s.erase a, L b q) +
        ∑ b ∈ s.erase a, (L a (A q) * L b (A q)) *
          ∏ d ∈ (s.erase a).erase b, L d q := by
  have hd := (prod_smooth (s.erase a) L).differentiable (by simp) q
  have ha : HasFDerivAt (fun x => L a (A x)) ((L a).comp A) q :=
    ((L a).comp A).hasFDerivAt
  unfold rotateDeriv
  rw [fderiv_fun_mul ha.differentiableAt hd]
  simp only [add_apply, smul_apply, smul_eq_mul,
    ha.fderiv, ContinuousLinearMap.comp_apply]
  rw [prod_first, mul_sum]
  rw [add_comm, mul_comm (∏ b ∈ s.erase a, L b q)]
  congr 1
  exact sum_congr rfl fun b _ => (mul_assoc _ _ _).symm

theorem rotateDeriv_prod_twice {ι : Type*} [DecidableEq ι] {n : ℕ} (s : Finset ι)
    (L : ι → Amb n →L[ℝ] ℝ) (A : Amb n →L[ℝ] Amb n) (q : Amb n) :
    rotateDeriv A (rotateDeriv A (fun x => ∏ a ∈ s, L a x)) q =
      ∑ a ∈ s, (L a (A (A q)) * (∏ b ∈ s.erase a, L b q) +
        ∑ b ∈ s.erase a, (L a (A q) * L b (A q)) *
          ∏ d ∈ (s.erase a).erase b, L d q) := by
  have h : rotateDeriv A (fun x => ∏ a ∈ s, L a x) =
      fun x => ∑ a ∈ s, L a (A x) * ∏ b ∈ s.erase a, L b x :=
    funext fun x => prod_first s L x (A x)
  rw [h, rotateDeriv_sum]
  · exact sum_congr rfl fun a _ => prod_term_second s L A q a
  · intro a _
    exact (((L a).comp A).differentiableAt).mul
      ((prod_smooth (s.erase a) L).differentiable (by simp) q)

end SigmaModel.Bg.Harmonics
