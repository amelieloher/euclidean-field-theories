module

public import Phi44.Defs.S7.FirstEnergy
public import Phi44.Defs.S7.Admissible
import Phi44.Proofs.Foundations.S7.RefMat.ReferenceInvertible
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Geometry of the level-zero precision and the first energy.
The level-zero compression follows the proof in `Phi44.Proofs.S7.Ref.MassDerivative`. -/

open Matrix
open scoped Matrix

namespace Phi44.Proofs.Entry

private def refSiteEquiv {P Q : ℕ} (h : P = Q) : TorusSite P ≃ TorusSite Q := by
  subst Q
  exact Equiv.refl _

private theorem refSiteEquiv_apply_cast {P Q : ℕ} [NeZero P] (h : P = Q)
    (y : TorusSite P) (k : Fin 4) :
    refSiteEquiv h y k = ((y k).val : ZMod Q) := by
  subst Q
  exact (ZMod.natCast_zmod_val (y k)).symm

private theorem cdist_eq_zero {P : ℕ} {a b : ZMod P} : cdist a b = 0 ↔ a = b := by
  simp only [cdist, min_eq_zero, ZMod.val_eq_zero, sub_eq_zero, eq_comm (a := b), or_self]

private theorem blockAvg_one (N : ℕ) [NeZero N] :
    blockAvg 1 N = (1 : Matrix (TorusSite (1 * N)) (TorusSite (1 * N)) ℝ).submatrix
      (refSiteEquiv (Nat.one_mul N).symm) id := by
  classical
  ext y x
  have hs : scaleSite 1 y = refSiteEquiv (Nat.one_mul N).symm y := by
    funext k
    simp only [scaleSite, Nat.mul_one, refSiteEquiv_apply_cast]
  have hb : inBlock 1 y x ↔ x = scaleSite 1 y := by
    unfold inBlock torusDistInf
    norm_num only [Nat.cast_one]
    have hzero (n : ℕ) : (n : ℝ) < 1 / 2 ↔ n = 0 := by
      rcases n with _ | n
      · norm_num
      · have : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
        simp only [Nat.succ_ne_zero, iff_false]
        linarith
    rw [hzero]
    change Finset.univ.sup _ = ⊥ ↔ _
    rw [Finset.sup_eq_bot_iff]
    simp only [Finset.mem_univ, true_implies, Nat.bot_eq_zero, cdist_eq_zero, funext_iff]
  simp only [blockAvg, Matrix.of_apply, hb, hs, Nat.cast_one, one_pow, inv_one,
    Matrix.submatrix_apply, Matrix.one_apply, id_eq, eq_comm]

private theorem compress_one (s K : ℕ) [NeZero s] [NeZero K] (hs : s = 1) (ν u : ℝ) :
    blockAvg s K * (ν • (-laplacian (s * K) * (smoothing (s * K))⁻¹) +
      u • (1 : Matrix (TorusSite (s * K)) (TorusSite (s * K)) ℝ))⁻¹ * (blockAvg s K)ᵀ =
      (ν • (-laplacian K * (smoothing K)⁻¹) +
        u • (1 : Matrix (TorusSite K) (TorusSite K) ℝ))⁻¹ := by
  subst s
  let e := refSiteEquiv (Nat.one_mul K).symm
  have henergy (P Q : ℕ) [NeZero P] [NeZero Q] (h : P = Q) :
      (ν • (-laplacian Q * (smoothing Q)⁻¹) +
        u • (1 : Matrix (TorusSite Q) (TorusSite Q) ℝ)).submatrix
          (refSiteEquiv h) (refSiteEquiv h) =
        ν • (-laplacian P * (smoothing P)⁻¹) + u • 1 := by
    subst Q
    rfl
  rw [blockAvg_one, Matrix.transpose_submatrix, Matrix.transpose_one]
  let G := (ν • (-laplacian (1 * K) * (smoothing (1 * K))⁻¹) +
    u • (1 : Matrix (TorusSite (1 * K)) (TorusSite (1 * K)) ℝ))⁻¹
  change ((1 : Matrix (TorusSite (1 * K)) (TorusSite (1 * K)) ℝ).submatrix e id) * G *
    ((1 : Matrix (TorusSite (1 * K)) (TorusSite (1 * K)) ℝ).submatrix id e) = _
  have hleft := Matrix.one_submatrix_mul e (Equiv.refl _) G
  have hright := Matrix.mul_submatrix_one (Equiv.refl _) e (G.submatrix e id)
  simp only [Equiv.refl_symm, Equiv.coe_refl, Function.id_comp] at hleft hright
  rw [hleft, hright]
  simp only [Matrix.submatrix_submatrix, Function.comp_id, Function.id_comp]
  dsimp only [G]
  rw [← Matrix.inv_submatrix_equiv, henergy]

private theorem refCov_zero_eq (b K : ℕ) [NeZero b] [NeZero K] (ν u : ℝ) :
    refCov b 0 K ν u =
      (ν • (-laplacian K * (smoothing K)⁻¹) +
        u • (1 : Matrix (TorusSite K) (TorusSite K) ℝ))⁻¹ := by
  unfold refCov refEnergy
  simp only [pow_zero, one_pow, div_one, tau, Finset.range_zero, Finset.sum_empty, zero_smul, add_zero]
  exact compress_one (b ^ 0) K (pow_zero b) ν u

@[expose] public noncomputable def entryPrecision (L : ℕ) [NeZero L] :
    Matrix (TorusSite L) (TorusSite L) ℝ := -laplacian L * (smoothing L)⁻¹

public theorem refPrecision_zero (b L : ℕ) [NeZero b] [NeZero L] {t : ℝ} (ht : 0 < t) :
    (refCov b 0 L 1 t)⁻¹ = entryPrecision L + t • 1 := by
  rw [refCov_zero_eq, one_smul]
  have h := (referenceMatricesPosDef L).2 b 0 1 t zero_lt_one ht
  have hp := h.2
  rw [refCov_zero_eq, one_smul] at hp
  have hm : IsUnit (entryPrecision L + t • (1 : Matrix (TorusSite L) (TorusSite L) ℝ)) := by
    exact (Matrix.isUnit_nonsing_inv_iff).mp hp.isUnit
  exact nonsing_inv_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hm)

public theorem entryPrecision_symm (L : ℕ) [NeZero L] : (entryPrecision L)ᵀ = entryPrecision L := by
  have hS := (referenceMatricesPosDef L).1
  have hunit := (isUnit_iff_isUnit_det _).mp hS.isUnit
  have he : entryPrecision L = (64 : ℝ) • ((smoothing L)⁻¹ - 1) := by
    have hh : -laplacian L = (64 : ℝ) • (1 - smoothing L) := by
      unfold smoothing
      rw [sub_add_cancel_left, smul_neg, smul_smul, mul_inv_cancel₀ (by norm_num : (64 : ℝ) ≠ 0), one_smul]
    unfold entryPrecision
    rw [hh, Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_nonsing_inv _ hunit]
  rw [he, Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_one,
    Matrix.transpose_nonsing_inv, Matrix.isHermitian_iff_isSymm.mp hS.isHermitian]

private theorem laplacian_equiv {L : ℕ} [NeZero L] (e : Equiv.Perm (TorusSite L))
    (p : Equiv.Perm (Fin 4))
    (h : ∀ (x : TorusSite L) (k : Fin 4),
      (e (x + unitSite k) = e x + unitSite (p k) ∧ e (x - unitSite k) = e x - unitSite (p k)) ∨
      (e (x + unitSite k) = e x - unitSite (p k) ∧ e (x - unitSite k) = e x + unitSite (p k))) :
    (laplacian L).submatrix e e = laplacian L := by
  classical
  ext x y
  simp only [Matrix.submatrix_apply, laplacian, Matrix.of_apply, e.injective.eq_iff]
  congr 1
  calc
    _ = ∑ k, ((if e y = e x + (unitSite (p k) : TorusSite L) then (1 : ℝ) else 0) +
        (if e y = e x - unitSite (p k) then 1 else 0)) :=
      (Equiv.sum_comp p _).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      rcases h x k with ⟨hp, hm⟩ | ⟨hp, hm⟩
      · simp only [← hp, ← hm, e.injective.eq_iff]
      · simp only [← hp, ← hm, e.injective.eq_iff, add_comm]

private theorem precision_equiv {L : ℕ} [NeZero L] (e : Equiv.Perm (TorusSite L))
    (h : (laplacian L).submatrix e e = laplacian L) :
    (entryPrecision L).submatrix e e = entryPrecision L := by
  have hs : (smoothing L).submatrix e e = smoothing L := by
    unfold smoothing
    change (1 : Matrix (TorusSite L) (TorusSite L) ℝ).submatrix e e +
      (64 : ℝ)⁻¹ • (laplacian L).submatrix e e = _
    rw [Matrix.submatrix_one_equiv, h]
  rw [entryPrecision, ← Matrix.submatrix_mul_equiv _ _ e e e, ← Matrix.inv_submatrix_equiv]
  change (-(laplacian L).submatrix e e) * ((smoothing L).submatrix e e)⁻¹ = _
  rw [h, hs]

private theorem energy_equiv {L : ℕ} [NeZero L] (e : Equiv.Perm (TorusSite L))
    (h : (laplacian L).submatrix e e = laplacian L)
    (mass g : ℝ) (φ : TorusField L) :
    firstEnergy L mass g (fun x => φ (e x)) = firstEnergy L mass g φ := by
  unfold firstEnergy
  change (1 / 2) * (φ ∘ e) ⬝ᵥ (entryPrecision L *ᵥ (φ ∘ e)) +
      ∑ x, singleSitePotential mass g (φ (e x)) = _
  rw [Equiv.sum_comp e (fun x => singleSitePotential mass g (φ x))]
  have hh : (entryPrecision L *ᵥ (φ ∘ e)) = (entryPrecision L *ᵥ φ) ∘ e := by
    conv_lhs => rw [← precision_equiv e h]
    rw [Matrix.submatrix_mulVec_equiv]
    simp only [Function.comp_def, e.apply_symm_apply]
  rw [hh]
  have hdot : (φ ∘ e) ⬝ᵥ ((entryPrecision L *ᵥ φ) ∘ e) = φ ⬝ᵥ (entryPrecision L *ᵥ φ) :=
    Equiv.sum_comp e (fun x => φ x * (entryPrecision L *ᵥ φ) x)
  rw [hdot]
  rfl

public theorem firstEnergy_latticeSymmetric (L : ℕ) [NeZero L] (mass g : ℝ) :
    IsLatticeSymmetric (firstEnergy L mass g) := by
  refine ⟨fun a φ => ?_, fun p φ => ?_, fun j φ => ?_⟩
  · let e : Equiv.Perm (TorusSite L) := Equiv.addRight a
    refine energy_equiv e (laplacian_equiv e (Equiv.refl _) fun x k => Or.inl ⟨?_, ?_⟩) mass g φ
    · change x + unitSite k + a = x + a + unitSite k
      abel
    · change x - unitSite k + a = x + a - unitSite k
      abel
  · let e : Equiv.Perm (TorusSite L) :=
      ⟨fun x => x ∘ p, fun x => x ∘ p.symm,
        fun x => funext (fun k => by simp), fun x => funext (fun k => by simp)⟩
    refine energy_equiv e (laplacian_equiv e p.symm fun x k => Or.inl ⟨?_, ?_⟩) mass g φ
    · ext i
      change x (p i) + unitSite k (p i) = x (p i) + unitSite (p.symm k) i
      simp only [unitSite, Pi.single_apply, ← p.eq_symm_apply]
    · ext i
      change x (p i) - unitSite k (p i) = x (p i) - unitSite (p.symm k) i
      simp only [unitSite, Pi.single_apply, ← p.eq_symm_apply]
  · let e : Equiv.Perm (TorusSite L) :=
      Equiv.piCongrRight (fun i => if i = j then Equiv.neg (ZMod L) else Equiv.refl (ZMod L))
    have he (x : TorusSite L) (i : Fin 4) :
        e x i = if i = j then -x i else x i := by
      by_cases hi : i = j <;> simp [e, hi]
    have he' (x : TorusSite L) : e x = Function.update x j (-x j) := by
      funext i
      by_cases hi : i = j
      · subst i
        simp [he]
      · simp [he, hi, Function.update_of_ne]
    simp_rw [← he']
    refine energy_equiv e (laplacian_equiv e (Equiv.refl _) fun x k => ?_) mass g φ
    by_cases hj : k = j
    · subst k
      right
      constructor <;> funext i <;> by_cases hi : i = j <;>
        simp [he, hi, unitSite, neg_add_rev, sub_eq_add_neg, add_comm]
    · left
      constructor <;> funext i <;> by_cases hi : i = j <;>
        simp [he, hi, unitSite, Ne.symm hj]

end Phi44.Proofs.Entry
