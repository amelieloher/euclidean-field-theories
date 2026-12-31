module

public import Phi44.Defs.S8a.StepObjects
public import Phi44.Defs.S8a.Coords
import Phi44.Proofs.S8a.StepCCont.Symmetry
import Phi44.Proofs.S7b.Mix.Reference

/-! # Permutations and reflections of the Gaussian reference on a torus -/

open Finset Matrix
open scoped ContDiff

namespace Phi44.Proofs

variable {N : ℕ} [NeZero N]

private def permSite (σ : Equiv.Perm (Fin 4)) : Equiv.Perm (TorusSite N) :=
  Equiv.piCongrLeft' (fun _ : Fin 4 => ZMod N) σ.symm

private def flipSite (k : Fin 4) : Equiv.Perm (TorusSite N) where
  toFun x := Function.update x k (-x k)
  invFun x := Function.update x k (-x k)
  left_inv x := by ext i; by_cases h : i = k <;> simp [h, Function.update_of_ne]
  right_inv x := by ext i; by_cases h : i = k <;> simp [h, Function.update_of_ne]

omit [NeZero N] in
private theorem permSite_apply (σ : Equiv.Perm (Fin 4)) (x : TorusSite N) :
    permSite σ x = x ∘ σ := rfl

omit [NeZero N] in
private theorem flipSite_apply (k : Fin 4) (x : TorusSite N) :
    flipSite k x = Function.update x k (-x k) := rfl

omit [NeZero N] in
private theorem permDist (σ : Equiv.Perm (Fin 4)) (x y : TorusSite N) :
    torusDistInf (permSite σ x) (permSite σ y) = torusDistInf x y := by
  simp only [torusDistInf, permSite_apply, Function.comp_apply]
  apply le_antisymm
  · exact Finset.sup_le_iff.mpr fun i _ => le_sup (f := fun j => cdist (x j) (y j)) (mem_univ (σ i))
  · apply Finset.sup_le_iff.mpr
    intro i _
    have h := le_sup
      (f := fun j => cdist (x (σ j)) (y (σ j))) (mem_univ (σ.symm i))
    simpa only [Equiv.apply_symm_apply] using h

omit [NeZero N] in
private theorem flipDist (k : Fin 4) (x y : TorusSite N) :
    torusDistInf (flipSite k x) (flipSite k y) = torusDistInf x y := by
  unfold torusDistInf
  congr 1
  funext i
  simp only [flipSite_apply]
  by_cases h : i = k
  · subst i
    simp only [Function.update_self, cdist, neg_sub_neg, min_comm]
  · simp only [Function.update_of_ne h]

private theorem flipScale (s : ℕ) (k : Fin 4) (x : TorusSite N) :
    flipSite k (scaleSite s x) = scaleSite s (flipSite k x) := by
  ext i
  rw [flipSite_apply, flipSite_apply]
  by_cases h : i = k
  · subst i
    simp only [Function.update_self, scaleSite]
    by_cases hz : x k = 0
    · simp [hz]
    · let _ : NeZero (x k) := ⟨hz⟩
      rw [ZMod.val_neg_of_ne_zero]
      have hN := (x k).val_lt.le
      rw [Nat.sub_mul, Nat.cast_sub (Nat.mul_le_mul_right s hN), Nat.mul_comm N s,
        ZMod.natCast_self, zero_sub]
  · simp only [Function.update_of_ne h, scaleSite]

omit [NeZero N] in
private theorem laplacian_relabel (e : Equiv.Perm (TorusSite N))
    (σ : Equiv.Perm (Fin 4))
    (h : ∀ x k, (e (x + unitSite k) = e x + unitSite (σ k) ∧
                  e (x - unitSite k) = e x - unitSite (σ k)) ∨
                (e (x + unitSite k) = e x - unitSite (σ k) ∧
                  e (x - unitSite k) = e x + unitSite (σ k))) :
    (laplacian N).submatrix e e = laplacian N := by
  ext x y
  unfold laplacian
  simp only [submatrix_apply, of_apply, Equiv.apply_eq_iff_eq]
  congr 1
  rw [← Equiv.sum_comp σ]
  apply sum_congr rfl
  intro i _
  rcases h x i with ⟨hp, hm⟩ | ⟨hp, hm⟩
  · rw [← hp, ← hm]
    simp only [Equiv.apply_eq_iff_eq]
  · rw [← hm, ← hp, add_comm]
    simp only [Equiv.apply_eq_iff_eq]

omit [NeZero N] in
private theorem permLap (σ : Equiv.Perm (Fin 4)) :
    (laplacian N).submatrix (permSite σ) (permSite σ) = laplacian N := by
  refine laplacian_relabel _ σ.symm fun x k => Or.inl ⟨?_, ?_⟩ <;>
    ext i <;> simp [permSite_apply, unitSite, Pi.single_apply, Equiv.eq_symm_apply]

omit [NeZero N] in
private theorem flipLap (k : Fin 4) :
    (laplacian N).submatrix (flipSite k) (flipSite k) = laplacian N := by
  refine laplacian_relabel _ (Equiv.refl _) fun x i => ?_
  by_cases h : i = k
  · subst i
    right
    constructor <;> ext j <;> by_cases hj : j = k <;>
      simp [flipSite_apply, hj, unitSite, sub_eq_add_neg, add_comm]
  · left
    constructor <;> ext j <;> by_cases hj : j = k <;>
      simp [flipSite_apply, hj, unitSite, Pi.single_apply, Ne.symm h]

variable {b m : ℕ} [NeZero b] {ν t : ℝ}

private theorem refCov_relabel
    (e : Equiv.Perm (TorusSite N)) (f : Equiv.Perm (TorusSite (b ^ m * N)))
    (hL : (laplacian (b ^ m * N)).submatrix f f = laplacian (b ^ m * N))
    (hd : ∀ x y, torusDistInf (f x) (scaleSite (b ^ m) (e y)) = torusDistInf x (scaleSite (b ^ m) y)) :
    (refCov b m N ν t).submatrix e e = refCov b m N ν t := by
  let T := blockAvg (b ^ m) N
  let A := refEnergy b m N ν t
  have hT : T.submatrix e f = T := by
    ext y x
    simp only [T, blockAvg, submatrix_apply, of_apply, inBlock, hd]
  have hTt : Tᵀ.submatrix f e = Tᵀ := congrArg transpose hT
  have hS : (smoothing (b ^ m * N)).submatrix f f = smoothing (b ^ m * N) := by
    unfold smoothing
    change (1 : Matrix (TorusSite (b ^ m * N)) (TorusSite (b ^ m * N)) ℝ).submatrix f f +
      (64 : ℝ)⁻¹ • (laplacian (b ^ m * N)).submatrix f f = _
    rw [submatrix_one_equiv, hL]
  have hA : A.submatrix f f = A := by
    unfold A refEnergy
    change ν • ((-laplacian (b ^ m * N) * (smoothing (b ^ m * N))⁻¹).submatrix f f) +
      (t / ((b : ℝ) ^ m)^2) • (1 : Matrix (TorusSite (b ^ m * N)) (TorusSite (b ^ m * N)) ℝ).submatrix f f = _
    rw [← submatrix_mul_equiv _ _ f f f, ← inv_submatrix_equiv, submatrix_one_equiv, hS]
    change ν • (-(laplacian (b ^ m * N)).submatrix f f * (smoothing (b ^ m * N))⁻¹) + _ = _
    rw [hL]
  change (T * A⁻¹ * Tᵀ).submatrix e e + tau b m •
    (1 : Matrix (TorusSite N) (TorusSite N) ℝ).submatrix e e = _
  rw [← submatrix_mul_equiv _ _ e f e, ← submatrix_mul_equiv _ _ e f f,
    ← inv_submatrix_equiv, hA, hT, hTt, submatrix_one_equiv]
  rfl

private theorem covPerm (σ : Equiv.Perm (Fin 4)) :
    (refCov b m N ν t).submatrix (permSite σ) (permSite σ) = refCov b m N ν t :=
  refCov_relabel (permSite σ) (permSite σ) (permLap σ) fun x y =>
    permDist σ x (scaleSite (b ^ m) y)

private theorem covFlip (k : Fin 4) :
    (refCov b m N ν t).submatrix (flipSite k) (flipSite k) = refCov b m N ν t :=
  refCov_relabel (flipSite k) (flipSite k) (flipLap k) fun x y => by
    rw [← flipScale]
    exact flipDist k x (scaleSite (b ^ m) y)

private theorem stepCCont_coordF2_relabel {θ r g : ℝ} {H : TorusField N → ℝ}
    (hc : IsCoords b m N θ t H ν r g) (hC : (refCov b m N ν t).PosDef)
    (e : Equiv.Perm (TorusSite N)) (hs : ∀ z, H (fun x => z (e x)) = H z)
    (hRel : ∀ u, (refCov b m N ν u).submatrix e e = refCov b m N ν u) (x y : TorusSite N) :
    coordF2 b m N t H ν r (e x) (e y) = coordF2 b m N t H ν r x y := by
  have hInv (u : ℝ) : ((refCov b m N ν u)⁻¹).submatrix e e = (refCov b m N ν u)⁻¹ := by
    rw [← inv_submatrix_equiv, hRel u]
  have hT : refInvDerivT b m N ν t (e x) (e y) = refInvDerivT b m N ν t x y :=
    congrArg (fun f : ℝ → ℝ => deriv f t) (funext fun u =>
      congrArg (fun A : Matrix (TorusSite N) (TorusSite N) ℝ => A x y) (hInv u))
  have hh : ContDiff ℝ 2 H := hc.1.2.2.1.of_le (by norm_num)
  have h := stepCCont_avg_relabel e hh hs hC
    (fun x y => congrArg (fun A : Matrix (TorusSite N) (TorusSite N) ℝ => A x y) (hRel t)) ![x, y]
  have hxy : (fun i => e (![x, y] i)) = ![e x, e y] := by ext i; fin_cases i <;> rfl
  rw [hxy] at h
  change refAvgHessian b m N ν t H (e x) (e y) = refAvgHessian b m N ν t H x y at h
  have hi : (refCov b m N ν t)⁻¹ (e x) (e y) = (refCov b m N ν t)⁻¹ x y :=
    congrArg (fun A : Matrix (TorusSite N) (TorusSite N) ℝ => A x y) (hInv t)
  simp only [coordF2, coordB, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, h, hi, hT]

/-- The extra symmetries required for the faster order-two contraction in
Lemma 8.9 (ii) hold for the quadratic coordinate remainder. -/
public theorem stepCCont_coordF2_lattice {θ r g : ℝ} {H : TorusField N → ℝ}
    (hc : IsCoords b m N θ t H ν r g) (hC : (refCov b m N ν t).PosDef) :
    MatrixLatticeSymmetric (coordF2 b m N t H ν r) := by
  constructor
  · intro σ x y
    exact stepCCont_coordF2_relabel hc hC (permSite σ) (hc.1.2.2.2.2.1.2.1 σ)
      (fun _ => covPerm σ) x y
  · intro k x y
    exact stepCCont_coordF2_relabel hc hC (flipSite k) (hc.1.2.2.2.2.1.2.2 k)
      (fun _ => covFlip k) x y

private theorem massQuad_relabel (e : Equiv.Perm (TorusSite N))
    (hRel : ∀ u, (refCov b m N ν u).submatrix e e = refCov b m N ν u) (z : TorusField N) :
    massQuad b m N ν t (fun x => z (e x)) = massQuad b m N ν t z := by
  let T := refInvDerivT b m N ν t
  have hInv (u : ℝ) : ((refCov b m N ν u)⁻¹).submatrix e e = (refCov b m N ν u)⁻¹ := by
    rw [← inv_submatrix_equiv, hRel u]
  have hT (x y : TorusSite N) : T (e x) (e y) = T x y :=
    congrArg (fun f : ℝ → ℝ => deriv f t) (funext fun u =>
      congrArg (fun A : Matrix (TorusSite N) (TorusSite N) ℝ => A x y) (hInv u))
  unfold massQuad
  congr 1
  change (∑ x, z (e x) * ∑ y, T x y * z (e y)) = ∑ x, z x * ∑ y, T x y * z y
  rw [← Equiv.sum_comp e (fun x => z x * ∑ y, T x y * z y)]
  apply sum_congr rfl
  intro x _
  rw [← Equiv.sum_comp e (fun y => T (e x) y * z y)]
  simp only [hT]

/-- Subtracting the trial mass preserves the lattice symmetries of the
energy used in Lemma 8.5. -/
public theorem stepCCont_massQuad_lattice :
    IsLatticeSymmetric (massQuad b m N ν t) := by
  refine ⟨fun a z => ?_, fun σ z => massQuad_relabel (permSite σ) (fun _ => covPerm σ) z,
    fun k z => massQuad_relabel (flipSite k) (fun _ => covFlip k) z⟩
  let e := Equiv.addRight a
  let T := refInvDerivT b m N ν t
  have hT (x y : TorusSite N) : T (e x) (e y) = T x y :=
    congrArg (fun f : ℝ → ℝ => deriv f t) (funext fun u =>
      mix_refPrecision_isConvolution b m ν u a x y)
  unfold massQuad
  congr 1
  change (∑ x, z (e x) * ∑ y, T x y * z (e y)) = ∑ x, z x * ∑ y, T x y * z y
  rw [← Equiv.sum_comp e (fun x => z x * ∑ y, T x y * z y)]
  apply sum_congr rfl
  intro x _
  rw [← Equiv.sum_comp e (fun y => T (e x) y * z y)]
  simp only [hT]

end Phi44.Proofs
