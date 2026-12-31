module

public import SigmaModel.Proofs.Bg.Sphere.Harmonics.Components
public import SigmaModel.Proofs.Bg.Sphere.Harmonics.Differential
public import SigmaModel.Proofs.Bg.Sphere.Harmonics.Frame
public import SigmaModel.Proofs.Bg.Sphere.Harmonics.Trace

/-!
# Spherical Laplacian of the tensor polynomial

The rotation-frame proof of L3381. The second derivatives acting on distinct
tensor indices produce the traces, which vanish in the traceless subspace.
-/

public section

namespace SigmaModel.Bg.Harmonics

open Finset

private noncomputable def monomial {n l : ℕ} (i : Fin l → Fin n) (q : Amb n) : ℝ :=
  ∏ a, q (i a)

private noncomputable def omitted {n l : ℕ} (i : Fin l → Fin n) (q : Amb n)
    (a b : Fin l) : ℝ :=
  ∏ d ∈ (univ.erase a).erase b, q (i d)

private theorem omitted_mul {n l : ℕ} (i : Fin l → Fin n) (q : Amb n)
    {a b : Fin l} (hab : b ∈ univ.erase a) :
    q (i a) * q (i b) * omitted i q a b = monomial i q := by
  rw [mul_assoc]
  unfold omitted monomial
  rw [mul_prod_erase _ (fun d => q (i d)) hab,
    mul_prod_erase _ (fun d => q (i d)) (mem_univ a)]

private theorem monomial_smooth {n l : ℕ} (i : Fin l → Fin n) : ContDiff ℝ ⊤ (monomial i) :=
  contDiff_prod fun a _ => (EuclideanSpace.proj (𝕜 := ℝ) (i a)).contDiff

private theorem sum_single_slot {n l : ℕ} (i : Fin l → Fin n) (q : Amb n) (a : Fin l) :
    (∑ p : RotPlane n, planeGenerator p (planeGenerator p q) (i a) *
      ∏ b ∈ univ.erase a, q (i b)) = -((n : ℝ) - 1) * monomial i q := by
  rw [← sum_mul]
  have h : (∑ p : RotPlane n, planeGenerator p (planeGenerator p q) (i a)) =
      -((n : ℝ) - 1) * q (i a) := by
    simpa using congrArg (EuclideanSpace.proj (i a)) (sum_plane_squares q)
  rw [h, mul_assoc, mul_prod_erase _ (fun d => q (i d)) (mem_univ a)]
  rfl

private theorem sum_two_slots {n l : ℕ} (i : Fin l → Fin n) (q : Sph n)
    {a b : Fin l} (hab : b ∈ univ.erase a) :
    (∑ p : RotPlane n, (planeGenerator p q (i a) * planeGenerator p q (i b)) *
      omitted i q a b) =
      (if i a = i b then omitted i q a b else 0) - monomial i q := by
  rw [← sum_mul, sum_plane_products, sub_mul, omitted_mul i q hab]
  split_ifs <;> simp

private theorem monomial_eigen {n l : ℕ} (i : Fin l → Fin n) (q : Sph n) :
    spinLaplacian (monomial i) q =
      (∑ a, ∑ b ∈ univ.erase a, if i a = i b then omitted i q a b else 0) -
        ((l : ℝ) * ((l : ℝ) + n - 2)) * monomial i q := by
  change (∑ p : RotPlane n, rotateDeriv (planeGenerator p)
    (rotateDeriv (planeGenerator p) (monomial i)) q) = _
  have h (p : RotPlane n) := rotateDeriv_prod_twice univ
    (fun a => EuclideanSpace.proj (i a)) (planeGenerator p) q
  change ∀ p : RotPlane n, rotateDeriv (planeGenerator p)
      (rotateDeriv (planeGenerator p) (monomial i)) q =
      ∑ a, (planeGenerator p (planeGenerator p q) (i a) *
        (∏ b ∈ univ.erase a, q.val (i b)) + ∑ b ∈ univ.erase a,
          (planeGenerator p q (i a) * planeGenerator p q (i b)) * omitted i q a b) at h
  simp_rw [h]
  rw [Finset.sum_comm]
  simp_rw [sum_add_distrib, sum_single_slot]
  have hcross (a : Fin l) :
      (∑ p : RotPlane n, ∑ b ∈ univ.erase a,
        (planeGenerator p q (i a) * planeGenerator p q (i b)) * omitted i q a b) =
        ∑ b ∈ univ.erase a, ((if i a = i b then omitted i q a b else 0) - monomial i q) := by
    rw [Finset.sum_comm]
    exact sum_congr rfl fun b hb => sum_two_slots i q hb
  simp_rw [hcross, sum_sub_distrib]
  have hcard (a : Fin l) : ((univ.erase a).card : ℝ) = (l : ℝ) - 1 := by
    rw [card_erase_of_mem (mem_univ a), card_univ, Fintype.card_fin,
      Nat.cast_sub (by have := a.isLt; omega)]
    norm_num
  simp only [sum_const, nsmul_eq_mul, hcard, card_univ, Fintype.card_fin]
  ring

private theorem laplacian_monomial_sum {n l : ℕ} (T : SpinTensor n l) (q : Amb n) :
    spinLaplacian (fun v => ∑ i, T i * monomial i v) q =
      ∑ i, T i * spinLaplacian (monomial i) q := by
  let F (i : Fin l → Fin n) (v : Amb n) := T i * monomial i v
  have hF (i : Fin l → Fin n) : ContDiff ℝ ⊤ (F i) := (monomial_smooth i).const_smul (T i)
  have hsum (A : Amb n →L[ℝ] Amb n) :
      rotateDeriv A (fun v => ∑ i, F i v) = fun v => ∑ i, rotateDeriv A (F i) v :=
    funext fun v => rotateDeriv_sum _ A F v fun i _ => (hF i).differentiable (by simp) v
  have hmul (A : Amb n →L[ℝ] Amb n) (i : Fin l → Fin n) :
      rotateDeriv A (F i) = fun v => T i * rotateDeriv A (monomial i) v := by
    funext v
    unfold F rotateDeriv
    rw [fderiv_const_mul ((monomial_smooth i).differentiable (by simp) v)]
    rfl
  have htwice (A : Amb n →L[ℝ] Amb n) (i : Fin l → Fin n) :
      rotateDeriv A (rotateDeriv A (F i)) q =
        T i * rotateDeriv A (rotateDeriv A (monomial i)) q := by
    rw [hmul A i]
    change fderiv ℝ (fun v => T i * rotateDeriv A (monomial i) v) q (A q) = _
    rw [fderiv_const_mul ((rotateDeriv_smooth A (monomial_smooth i)).differentiable (by simp) q)]
    rfl
  change (∑ p : RotPlane n, rotateDeriv (planeGenerator p)
    (rotateDeriv (planeGenerator p) (fun v => ∑ i, F i v)) q) = _
  simp_rw [hsum]
  have hd (p : RotPlane n) :=
    rotateDeriv_sum univ (planeGenerator p) (fun i => rotateDeriv (planeGenerator p) (F i)) q
      fun i _ => (rotateDeriv_smooth (planeGenerator p) (hF i)).differentiable (by simp) q
  simp_rw [hd, htwice]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun i _ => (mul_sum _ _ _).symm

private theorem contraction_eigen {n l : ℕ} (T : SpinTensor n l) (hT : T ∈ symTraceless n l)
    (q : Sph n) :
    spinLaplacian (fun v => ∑ i, T i * monomial i v) q =
      -((l : ℝ) * ((l : ℝ) + n - 2)) * ∑ i, T i * monomial i q := by
  rw [laplacian_monomial_sum]
  simp_rw [monomial_eigen, mul_sub, sum_sub_distrib]
  have hzero :
      (∑ i : Fin l → Fin n, T i *
        ∑ a, ∑ b ∈ univ.erase a, if i a = i b then omitted i q a b else 0) = 0 := by
    simp_rw [mul_sum]
    rw [Finset.sum_comm]
    refine sum_eq_zero fun a _ => ?_
    rw [Finset.sum_comm]
    refine sum_eq_zero fun b hb => ?_
    simp only [mul_ite, mul_zero]
    apply sum_eq_zero_of_trace T hT (ne_of_mem_erase hb).symm
    intro i j hij
    refine prod_congr rfl fun d hd => ?_
    rw [hij d (ne_of_mem_erase (mem_of_mem_erase hd)) (ne_of_mem_erase hd)]
  rw [hzero, zero_sub, neg_mul, mul_sum]
  congr 1
  exact sum_congr rfl fun i _ => by ring

theorem harmonic_eigen {n l : ℕ} (P : SpinTensor n l →L[ℝ] SpinTensor n l) (c : ℝ)
    (h : IsSpinHarmonic P c) (q : Sph n) :
    spinLaplacian (spinHarmonic P c) q =
      -((l : ℝ) * ((l : ℝ) + n - 2)) • spinHarmonic P c q := by
  classical
  let H := spinHarmonic P c
  ext i
  let B := EuclideanSpace.proj (𝕜 := ℝ) i
  have hB (p : RotPlane n) :
      rotateDeriv (planeGenerator p) (rotateDeriv (planeGenerator p) (B ∘ H)) q =
        B (rotateDeriv (planeGenerator p) (rotateDeriv (planeGenerator p) H) q) := by
    have hd := (harmonic_smooth P c).differentiable (by simp)
    have hh := funext (rotateDeriv_comp (planeGenerator p) B hd)
    rw [hh]
    exact rotateDeriv_comp (planeGenerator p) B
      ((rotateDeriv_smooth (planeGenerator p) (harmonic_smooth P c)).differentiable (by simp)) q
  obtain ⟨T, hT, he⟩ := HarmonicComponents.proof n l P c h i
  have hform : B ∘ H = fun v => ∑ j, T j * monomial j v := by
    funext v
    change H v i = _
    rw [he]
    simp [PiLp.inner_apply, RCLike.inner_apply, spinPower, monomial, mul_comm]
  have hlap : B (spinLaplacian H q) = spinLaplacian (B ∘ H) q := by
    unfold spinLaplacian
    rw [map_sum]
    exact sum_congr rfl fun p _ => (hB p).symm
  change B (spinLaplacian H q) = -((l : ℝ) * ((l : ℝ) + n - 2)) * (B ∘ H) q
  rw [hlap, hform, contraction_eigen T ((isSymmetricTraceless_iff_mem T).mp hT) q]

end SigmaModel.Bg.Harmonics
