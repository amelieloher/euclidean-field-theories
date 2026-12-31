module

public import SigmaModel.Statements.Drift.Microscopic
public import SigmaModel.Statements.Drift.MeanDirection
public import SigmaModel.Proofs.Bg.Lattice.Green.TorusGreen
public import SigmaModel.Proofs.Obs.Gaussian.Coordinates
import Mathlib.Tactic.FieldSimp

/-! # Mean-zero coordinates for DriftMicroscopicDensity, L2507–L2513 -/

public section

open Finset Matrix
open scoped Matrix Kronecker
open SigmaModel.Bg SigmaModel.Bg.TorusGreenLemmas
open SigmaModel.GaussianCoordinates

namespace SigmaModel.DriftMicroDensity

noncomputable section

variable {s d : ℕ} [NeZero s]

abbrev Free (s d : ℕ) := ({x : Site s s // x ≠ 0} × Fin d) → ℝ

local notation "T" => Site s s
abbrev FreeSite (s : ℕ) := {x : Site s s // x ≠ 0}

local notation "I" => FreeSite s

@[expose] def center (s : ℕ) [NeZero s] : Matrix (FreeSite s) (Site s s) ℝ :=
  fun x y => (if (x : Site s s) = y then 1 else 0) - (if y = 0 then 1 else 0)

@[expose] def gaugeMatrix (s : ℕ) [NeZero s] : Matrix (Site s s) (FreeSite s) ℝ :=
  fun x y => (if x = (y : Site s s) then 1 else 0) - ((s : ℝ) ^ 2)⁻¹

private def Q (s : ℕ) [NeZero s] : Matrix (Site s s) (Site s s) ℝ :=
  1 - Matrix.of fun _ _ => ((s : ℝ) ^ 2)⁻¹

private theorem card_sites : (Fintype.card T : ℝ) = (s : ℝ) ^ 2 := by
  rw [site_card, pow_two]

private theorem sum_free (f : T → ℝ) :
    (∑ x : I, f x) = (∑ x : T, f x) - f 0 := by
  rw [← sum_erase_eq_sub (mem_univ (0 : T))]
  exact (sum_subtype (univ.erase (0 : T)) (by simp) f).symm

theorem gaugeMatrix_apply_vec (z : I → ℝ) (x : T) :
    (gaugeMatrix s *ᵥ z) x =
      (if hx : x ≠ 0 then z ⟨x, hx⟩ else 0) - ((s : ℝ) ^ 2)⁻¹ * ∑ y, z y := by
  classical
  unfold gaugeMatrix Matrix.mulVec dotProduct
  simp only [sub_mul, sum_sub_distrib, ← mul_sum, ite_mul, one_mul, zero_mul]
  congr 1
  by_cases hx : x = 0
  · subst x
    simp only [ne_eq, not_true_eq_false, dite_false]
    exact sum_eq_zero fun y _ => ite_eq_right (Ne.symm y.property)
  · rw [dite_eq_left hx, sum_eq_single ⟨x, hx⟩]
    · simp
    · intro y _ hy
      have hn : x ≠ (y : T) := fun h => hy (Subtype.ext h.symm)
      exact ite_eq_right hn
    · simp

private theorem center_apply_vec (z : T → ℝ) (x : I) :
    (center s *ᵥ z) x = z x - z 0 := by
  classical
  simp [center, Matrix.mulVec, dotProduct, sub_mul, sum_sub_distrib, ite_mul]

private theorem center_gauge : center s * gaugeMatrix s = (1 : Matrix I I ℝ) := by
  apply Matrix.mulVec_injective
  funext z x
  rw [← mulVec_mulVec, center_apply_vec, gaugeMatrix_apply_vec, gaugeMatrix_apply_vec,
    one_mulVec]
  simp [x.property]

private theorem gauge_center : gaugeMatrix s * center s = Q s := by
  classical
  apply Matrix.mulVec_injective
  funext z x
  rw [← mulVec_mulVec, gaugeMatrix_apply_vec, Q, sub_mulVec, one_mulVec]
  simp only [Pi.sub_apply]
  simp only [center_apply_vec, sum_sub_distrib, sum_free, sum_const, card_univ, nsmul_eq_mul]
  have hx : (if h : x ≠ 0 then z x - z 0 else 0) = z x - z 0 := by
    split <;> simp_all
  rw [hx]
  have hs : (s : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne s
  have hc : (Fintype.card I : ℝ) = (s : ℝ) ^ 2 - 1 := by
    have h := sum_free (s := s) fun _ => (1 : ℝ)
    simpa [pow_two] using h
  rw [hc]
  change _ = z x - ∑ y : T, ((s : ℝ) ^ 2)⁻¹ * z y
  rw [← mul_sum]
  field_simp
  ring

private theorem Q_mul_gauge : Q s * gaugeMatrix s = gaugeMatrix s := by
  rw [← gauge_center, Matrix.mul_assoc, center_gauge, Matrix.mul_one]

private theorem Q_green : Q s * greenMatrix = greenMatrix := by
  have h (y : T) : ∑ x : T, torusGreen (y - x) = 0 := by
    rw [show (∑ x : T, torusGreen (y - x)) = ∑ x : T, torusGreen x from
      (Equiv.subLeft y).sum_comp torusGreen]
    exact green_mean
  rw [Q, Matrix.sub_mul, Matrix.one_mul, sub_eq_self]
  ext x y
  simp [Matrix.mul_apply, greenMatrix, ← mul_sum, h]

@[expose] def sitePrecision (s : ℕ) [NeZero s] : Matrix (FreeSite s) (FreeSite s) ℝ :=
  (siteGradient s s * gaugeMatrix s)ᵀ * (siteGradient s s * gaugeMatrix s)

theorem sitePrecision_posDef : (sitePrecision s).PosDef := by
  let B := siteGradient s s * gaugeMatrix s
  change (Bᵀ * B).PosDef
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun z hz => ?_⟩
  · rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial,
      transpose_mul, transpose_transpose]
  · rw [← mulVec_mulVec, ← dotProduct_transpose_mulVec]
    simp only [star_trivial]
    have hB : B *ᵥ z ≠ 0 := by
      intro h
      have e := congrArg (fun v => (greenMatrix * (siteGradient s s)ᵀ) *ᵥ v) h
      rw [Matrix.mulVec_zero, mulVec_mulVec] at e
      have hm : (greenMatrix * (siteGradient s s)ᵀ) * B = gaugeMatrix s := by
        change _ * (siteGradient s s * gaugeMatrix s) = _
        rw [← Matrix.mul_assoc, Matrix.mul_assoc greenMatrix,
          greenMatrix_laplacian]
        simpa only [Q, pow_two] using (Q_mul_gauge (s := s))
      rw [hm] at e
      apply hz
      have h' := congrArg (center s *ᵥ ·) e
      simpa only [mulVec_mulVec, center_gauge, one_mulVec, Matrix.mulVec_zero] using h'
    obtain ⟨i, hi⟩ : ∃ i, (B *ᵥ z) i ≠ 0 := by
      by_contra! hn
      exact hB (funext hn)
    exact sum_pos' (fun j _ => mul_self_nonneg _) ⟨i, mem_univ _, mul_self_pos.mpr hi⟩

theorem sitePrecision_inv :
    (sitePrecision s)⁻¹ = center s * greenMatrix * (center s)ᵀ := by
  apply Matrix.inv_eq_right_inv
  have hQ : Q s * (center s)ᵀ = (center s)ᵀ := by
    have h := congrArg Matrix.transpose (show center s * Q s = center s by
      rw [← gauge_center, ← Matrix.mul_assoc, center_gauge, Matrix.one_mul])
    simpa only [Matrix.transpose_mul, show (Q s)ᵀ = Q s by
      simp [Q, Matrix.transpose_sub, Matrix.transpose_one]; rfl] using h
  have hK :
      (siteGradient s s)ᵀ * siteGradient s s * greenMatrix = Q s := by
    simpa only [Q, pow_two] using laplacian_greenMatrix (t := s) (w := s)
  calc
    _ = (gaugeMatrix s)ᵀ * (((siteGradient s s)ᵀ * siteGradient s s) *
        ((gaugeMatrix s * center s) * greenMatrix)) * (center s)ᵀ := by
      simp only [sitePrecision, transpose_mul, Matrix.mul_assoc]
    _ = (gaugeMatrix s)ᵀ * (Q s * (center s)ᵀ) := by
      rw [gauge_center, Q_green, hK, Matrix.mul_assoc]
    _ = 1 := by
      rw [hQ, ← transpose_mul, center_gauge, transpose_one]

@[expose] def gauge (z : Free s d) : T × Fin d → ℝ :=
  componentwise d (gaugeMatrix s) *ᵥ z

@[expose] def precision (s d : ℕ) [NeZero s] :
    Matrix (FreeSite s × Fin d) (FreeSite s × Fin d) ℝ :=
  componentwise d (sitePrecision s)

theorem precision_posDef : (precision s d).PosDef :=
  componentwise_posDef sitePrecision_posDef

theorem gauge_covariance :
    componentwise d (gaugeMatrix s) * (precision s d)⁻¹ *
      (componentwise d (gaugeMatrix s))ᵀ = driftMicroscopicCov d s := by
  have he : gaugeMatrix s * (sitePrecision s)⁻¹ * (gaugeMatrix s)ᵀ = greenMatrix := by
    have hQ : (Q s)ᵀ = Q s := by
      simp [Q, transpose_sub, transpose_one]
      rfl
    have h := congrArg Matrix.transpose (Q_green (s := s))
    rw [transpose_mul, greenMatrix_transpose, hQ] at h
    calc
      _ = (gaugeMatrix s * center s) * greenMatrix * (gaugeMatrix s * center s)ᵀ := by
        simp only [sitePrecision_inv, transpose_mul, Matrix.mul_assoc]
      _ = _ := by rw [gauge_center, Q_green, hQ, h]
  rw [precision, componentwise_inv, componentwise_transpose]
  simp only [componentwise, ← Matrix.mul_kronecker_mul, Matrix.one_mul, he]
  ext ⟨x, a⟩ ⟨y, b⟩
  by_cases h : a = b <;>
    simp [Matrix.kroneckerMap_apply, driftMicroscopicCov, greenMatrix, h]

theorem gauge_apply (z : Free s d) (x : T) (a : Fin d) :
    gauge z (x, a) = (gaugeMatrix s *ᵥ fun y => z (y, a)) x := by
  classical
  simp [gauge, componentwise, Matrix.kroneckerMap_apply, Matrix.mulVec, dotProduct,
    Fintype.sum_prod_type, Matrix.one_apply, mul_ite, ite_mul]

private theorem sum_extension (z : Free s d) (a : Fin d) :
    (∑ y : T, if hy : y ≠ 0 then z (⟨y, hy⟩, a) else 0) = ∑ y : I, z (y, a) := by
  classical
  let f (y : T) := if hy : y ≠ 0 then z (⟨y, hy⟩, a) else 0
  have h : f 0 = 0 := by simp [f]
  calc
    _ = ∑ y : I, f y := by rw [sum_free, h, sub_zero]
    _ = _ := sum_congr rfl fun y _ => dite_eq_left y.property

theorem gauge_unflatten (z : Free s d) (x : T) :
    unflatten (gauge z) x = driftMeanGauge z x := by
  apply WithLp.ofLp_injective
  funext a
  change gauge z (x, a) = _
  rw [gauge_apply, gaugeMatrix_apply_vec, driftMeanGauge]
  change _ - _ * (∑ y : I, z (y, a)) =
    _ - _ * (∑ y : T, if hy : y ≠ 0 then z (⟨y, hy⟩, a) else 0)
  rw [sum_extension]

theorem gauge_sum_zero (z : Free s d) (a : Fin d) : ∑ x : T, gauge z (x, a) = 0 := by
  classical
  simp_rw [gauge_apply, gaugeMatrix_apply_vec]
  rw [sum_sub_distrib]
  rw [sum_extension, sum_const, card_univ, nsmul_eq_mul, card_sites, ← mul_assoc]
  have hs : (s : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne s
  rw [mul_inv_cancel₀ (pow_ne_zero _ hs), one_mul, sub_self]

omit [NeZero s] in
theorem radius_unflatten (z : T × Fin d → ℝ) (x : T) :
    ‖unflatten z x‖ ^ 2 = driftRadiusSq z x := by
  simp only [EuclideanSpace.norm_sq_eq, unflatten, Real.norm_eq_abs, sq_abs, driftRadiusSq]

theorem gauge_smul (t : ℝ) (z : Free s d) : gauge (t • z) = t • gauge z :=
  Matrix.mulVec_smul _ _ _

theorem continuous_gauge : Continuous (gauge (s := s) (d := d)) := by
  unfold gauge Matrix.mulVec dotProduct
  fun_prop

@[expose] def quadratic (z : Free s d) : ℝ := (z ⬝ᵥ (precision s d *ᵥ z)) / 2

theorem continuous_quadratic : Continuous (quadratic (s := s) (d := d)) := by
  unfold quadratic Matrix.mulVec dotProduct
  fun_prop

theorem quadratic_pos {z : Free s d} (hz : z ≠ 0) : 0 < quadratic z := by
  exact div_pos (by simpa only [star_trivial] using
    (precision_posDef (s := s) (d := d)).dotProduct_mulVec_pos hz) (by norm_num)

theorem quadratic_smul (a : ℝ) (z : Free s d) : quadratic (a • z) = a ^ 2 * quadratic z := by
  rw [quadratic, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, quadratic]
  simp only [smul_eq_mul]
  ring

theorem quadratic_edges (z : Free s d) :
    quadratic z = (∑ x : T, ∑ i : Fin 2,
      ‖unflatten (gauge z) (x + step s s i) - unflatten (gauge z) x‖ ^ 2) / 2 := by
  let B := componentwise d (siteGradient s s * gaugeMatrix s)
  have hP : precision s d = Bᵀ * B := (componentwise_gram _).symm
  have hB : B = componentwise d (siteGradient s s) * componentwise d (gaugeMatrix s) := by
    simp only [B, componentwise, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  have he (e : T × Fin 2) (a : Fin d) :
      (B *ᵥ z) (e, a) = gauge z (e.1 + step s s e.2, a) - gauge z (e.1, a) := by
    rw [hB, ← mulVec_mulVec]
    change (componentwise d (siteGradient s s) *ᵥ gauge z) (e, a) = _
    have h := componentwise_action (siteGradient s s) (unflatten (gauge z)) e
    have h := congrArg (fun u : Amb d => u.ofLp a) h
    calc
      _ = (siteGradient s s *ᵥ fun x => gauge z (x, a)) e := by
        simpa [Matrix.mulVec_apply, dotProduct, unflatten, WithLp.ofLp_sum] using h
      _ = _ := gradient_apply _ _
  rw [quadratic, hP, ← mulVec_mulVec, dotProduct_transpose_mulVec B z (B *ᵥ z)]
  simp only [dotProduct, Fintype.sum_prod_type, he]
  simp_rw [EuclideanSpace.norm_sq_eq]
  simp only [unflatten, WithLp.ofLp_sub, Pi.sub_apply, Real.norm_eq_abs, pow_two, abs_mul_abs_self]

end

end SigmaModel.DriftMicroDensity
