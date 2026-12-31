module

public import SigmaModel.Proofs.Bg.Kernels.Resolvent.Coercive
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Positivity from the longitudinal entry and the curl correction (EdgeLift, L871)
-/

@[expose] public section

namespace SigmaModel.ObsEdgeLift

open Bg Bg.Resolvent
open scoped Matrix

private noncomputable def reBilin (A : Matrix (Fin 2) (Fin 2) ℂ)
    (u v : Fin 2 → ℂ) : ℝ := (∑ i, ∑ j, star (u i) * A i j * v j).re

private theorem reBilin_diag (A : Matrix (Fin 2) (Fin 2) ℂ) (u : Fin 2 → ℂ) :
    reBilin A u u = reQuad A u := by
  simp only [reBilin, reQuad, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]

private theorem reQuad_decompose (A : Matrix (Fin 2) (Fin 2) ℂ) (u v : Fin 2 → ℂ) :
    reQuad A (u + v) = reQuad A u + reBilin A u v + reBilin A v u + reQuad A v := by
  rw [← reBilin_diag, ← reBilin_diag, ← reBilin_diag]
  simp only [reBilin, Pi.add_apply, star_add, add_mul, mul_add, Finset.sum_add_distrib,
    Complex.add_re]
  ring

private theorem reBilin_lower {A : Matrix (Fin 2) (Fin 2) ℂ} {M ε : ℝ}
    (_hM : 0 ≤ M) (hε : 0 < ε) (hA : ∀ i j, ‖A i j‖ ≤ M) (u v : Fin 2 → ℂ) :
    -(ε * sqNorm u + (M ^ 2 / ε) * sqNorm v) ≤ reBilin A u v := by
  have hb (i j : Fin 2) :
      |(star (u i) * A i j * v j).re| ≤
        ε / 2 * ‖u i‖ ^ 2 + M ^ 2 / (2 * ε) * ‖v j‖ ^ 2 := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, norm_mul, norm_star]
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hA i j) (norm_nonneg _)) (norm_nonneg _)).trans ?_
    apply (mul_le_mul_iff_left₀ (show 0 < 2 * ε by positivity)).mp
    calc
      ‖u i‖ * M * ‖v j‖ * (2 * ε) ≤ (ε * ‖u i‖) ^ 2 + (M * ‖v j‖) ^ 2 := by
        nlinarith [sq_nonneg (ε * ‖u i‖ - M * ‖v j‖)]
      _ = (ε / 2 * ‖u i‖ ^ 2 + M ^ 2 / (2 * ε) * ‖v j‖ ^ 2) * (2 * ε) := by
        field_simp
  have hs : (∑ i, ∑ j, -(ε / 2 * ‖u i‖ ^ 2 + M ^ 2 / (2 * ε) * ‖v j‖ ^ 2)) ≤
      reBilin A u v := by
    simp only [reBilin, Complex.re_sum]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      (neg_le_neg (hb i j)).trans (neg_abs_le _)
  have he : (∑ i : Fin 2, ∑ j : Fin 2,
      -(ε / 2 * ‖u i‖ ^ 2 + M ^ 2 / (2 * ε) * ‖v j‖ ^ 2)) =
      -(ε * sqNorm u + (M ^ 2 / ε) * sqNorm v) := by
    simp only [sqNorm, Fin.sum_univ_two]
    field_simp
    ring
  exact he ▸ hs

private theorem reQuad_smul_vec (A : Matrix (Fin 2) (Fin 2) ℂ) (z : ℂ) (v : Fin 2 → ℂ) :
    reQuad A (z • v) = ‖z‖ ^ 2 * reQuad A v := by
  simp only [← reBilin_diag, reBilin, Pi.smul_apply, smul_eq_mul, star_mul]
  have h (i j : Fin 2) :
      star (v i) * star z * A i j * (z * v j) =
        ((‖z‖ ^ 2 : ℝ) : ℂ) * (star (v i) * A i j * v j) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, ← Complex.star_def]
    ring
  have he : (∑ i, ∑ j, star (v i) * star z * A i j * (z * v j)) =
      ((‖z‖ ^ 2 : ℝ) : ℂ) * (∑ i, ∑ j, star (v i) * A i j * v j) := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => h i j
  rw [he, Complex.re_ofReal_mul]

private theorem sqNorm_smul_vec (z : ℂ) (v : Fin 2 → ℂ) :
    sqNorm (z • v) = ‖z‖ ^ 2 * sqNorm v := by
  simp only [sqNorm, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

noncomputable def transverse (d : Fin 2 → ℂ) : Fin 2 → ℂ := ![-star (d 1), star (d 0)]

noncomputable def curlMatrix (d : Fin 2 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j => transverse d i * star (transverse d j)

private theorem transverse_norm (d : Fin 2 → ℂ) : sqNorm (transverse d) = sqNorm d := by
  simp [sqNorm, transverse, Fin.sum_univ_two, add_comm]

private theorem norm_transverse_decomp (d : Fin 2 → ℂ) (z w : ℂ) :
    sqNorm (z • d + w • transverse d) = sqNorm (z • d) + sqNorm (w • transverse d) := by
  simp only [sqNorm, Fin.sum_univ_two, transverse, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.neg_re, Complex.neg_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

private theorem conj_transverse_dot (d : Fin 2 → ℂ) (z w : ℂ) :
    (∑ i, star (transverse d i) * (z • d + w • transverse d) i) =
      w * ((sqNorm d : ℝ) : ℂ) := by
  simp only [Fin.sum_univ_two, transverse, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, star_neg, star_star, sqNorm,
    Complex.ofReal_add, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self,
    ← Complex.star_def]
  ring

private theorem curl_eval (d : Fin 2 → ℂ) (z w : ℂ) :
    reQuad (curlMatrix d) (z • d + w • transverse d) =
      sqNorm d * sqNorm (w • transverse d) := by
  let v := z • d + w • transverse d
  let k := ∑ i, star (transverse d i) * v i
  have he : reQuad (curlMatrix d) v = ‖k‖ ^ 2 := by
    rw [← reBilin_diag]
    have h : (∑ i, ∑ j, star (v i) * curlMatrix d i j * v j) = star k * k := by
      simp only [k, star_sum, star_mul, star_star, curlMatrix, Matrix.of_apply,
        Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [reBilin, h, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
      Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  change reQuad (curlMatrix d) v = _
  rw [he, show k = w * (sqNorm d : ℂ) from conj_transverse_dot d z w,
    norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sqNorm_nonneg d),
    sqNorm_smul_vec, transverse_norm]
  ring

theorem curl_nonneg (d v : Fin 2 → ℂ) : 0 ≤ reQuad (curlMatrix d) v := by
  rw [← reBilin_diag]
  let k := ∑ i, star (transverse d i) * v i
  have h : (∑ i, ∑ j, star (v i) * curlMatrix d i j * v j) = star k * k := by
    simp only [k, star_sum, star_mul, star_star, curlMatrix, Matrix.of_apply,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [reBilin, h, Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
  exact Complex.normSq_nonneg _

private theorem transverse_span {d : Fin 2 → ℂ} (hd : 0 < sqNorm d) (v : Fin 2 → ℂ) :
    ∃ z w : ℂ, v = z • d + w • transverse d := by
  let z := (star (d 0) * v 0 + star (d 1) * v 1) / (sqNorm d : ℂ)
  let w := (-d 1 * v 0 + d 0 * v 1) / (sqNorm d : ℂ)
  have hne : (sqNorm d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd.ne'
  refine ⟨z, w, ?_⟩
  funext i
  revert i
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;>
    simp only [z, w, transverse, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    field_simp [hne] <;>
    simp only [sqNorm, Fin.sum_univ_two, Complex.ofReal_add, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_conj_mul_self, ← Complex.star_def] <;>
    ring

theorem reQuad_real_smul (A : Matrix (Fin 2) (Fin 2) ℂ) (t : ℝ) (v : Fin 2 → ℂ) :
    reQuad ((t : ℂ) • A) v = t * reQuad A v := by
  rw [← reBilin_diag, ← reBilin_diag]
  simp only [reBilin, Matrix.smul_apply, smul_eq_mul, ← Complex.re_ofReal_mul, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem coercive_add_curl {A : Matrix (Fin 2) (Fin 2) ℂ} {M γ δ L : ℝ}
    {d : Fin 2 → ℂ} (hM : 0 ≤ M) (hγ : 0 < γ) (hδ : 0 < δ) (hδd : δ ≤ sqNorm d)
    (hA : ∀ i j, ‖A i j‖ ≤ M) (hLong : γ * sqNorm d ≤ reQuad A d)
    (hL : 0 ≤ L) (hlarge : 2 * M + 8 * M ^ 2 / γ + γ / 2 ≤ L * δ) :
    IsKernelCoercive (A + (L : ℂ) • curlMatrix d) (γ / 2) := by
  intro v
  obtain ⟨z, w, rfl⟩ := transverse_span (hδ.trans_le hδd) v
  let u := z • d
  let r := w • transverse d
  have hlong : γ * sqNorm u ≤ reQuad A u := by
    rw [sqNorm_smul_vec, reQuad_smul_vec, mul_left_comm]
    exact mul_le_mul_of_nonneg_left hLong (sq_nonneg _)
  -- Use Hermitian symmetry only in the bound, by applying it to the adjoint.
  have hadj (i j : Fin 2) : ‖(Aᴴ) i j‖ ≤ M := by
    simpa only [Matrix.conjTranspose_apply, norm_star] using hA j i
  have adj_swap : reBilin (Aᴴ) u r = reBilin A r u := by
    have hh : (∑ i, ∑ j, star (u i) * Aᴴ i j * r j) =
        star (∑ i, ∑ j, star (r i) * A i j * u j) := by
      simp only [star_sum, star_mul, star_star, Matrix.conjTranspose_apply]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    unfold reBilin
    rw [hh, Complex.star_def, Complex.conj_re]
  have hrow : ∀ i : Fin 2, ∑ _j : Fin 2, M ≤ 2 * M := by simp
  have hright := reQuad_ge_of_entry_bound A (fun _ _ => M) hA hrow hrow r
  have hc := mul_le_mul_of_nonneg_right
    (hlarge.trans (mul_le_mul_of_nonneg_left hδd hL)) (sqNorm_nonneg r)
  change (γ / 2) * sqNorm (u + r) ≤ reQuad _ (u + r)
  rw [norm_transverse_decomp, reQuad_add, reQuad_real_smul, curl_eval, reQuad_decompose]
  change (γ / 2) * (sqNorm u + sqNorm r) ≤
    reQuad A u + reBilin A u r + reBilin A r u + reQuad A r + L * (sqNorm d * sqNorm r)
  -- Pick ε = γ/4 for each of the two mixed terms.
  have h₁' := reBilin_lower hM (show 0 < γ / 4 by positivity) hA u r
  have h₂' := reBilin_lower hM (show 0 < γ / 4 by positivity) hadj u r
  rw [adj_swap] at h₂'
  have hratio : M ^ 2 / (γ / 4) = 4 * M ^ 2 / γ := by ring
  rw [hratio] at h₁' h₂'
  have hratio' : 8 * M ^ 2 / γ = 2 * (4 * M ^ 2 / γ) := by ring
  rw [hratio'] at hc
  nlinarith only [h₁', h₂', hright, hc, hlong]

end SigmaModel.ObsEdgeLift
