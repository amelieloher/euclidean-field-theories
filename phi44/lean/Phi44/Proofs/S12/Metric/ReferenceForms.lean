module

public import Phi44.Statements.S7.GaussianReference
public import Phi44.Statements.S7.ReferenceAlias
import Phi44.Proofs.S12.Metric.GaussianForms
import Phi44.Proofs.S12.Metric.ReferenceProfile
import Phi44.Proofs.S7.Coercive.Geometry
import Phi44.Proofs.S7.Convex.Laplacian
import Phi44.Proofs.S7.Levels.Geometry
import Phi44.Proofs.S7.Ref.TorusDistance
import Phi44.Proofs.S7b.Contract.Growth

/-!
# Gaussian form comparisons at one step

The two Gaussian matrices of paper lines 3992–4001 are Gram matrices.
For both, the entry profile and the constant mode yield the comparison
with the coarse Laplacian through the weighted Dirichlet form.
-/

open Finset
open scoped Matrix

namespace Phi44.Proofs

variable {b N : ℕ} [NeZero b] [NeZero N]

private theorem metric_scaled_gram_bound {r K : ℝ} (hr : 0 < r) (hK : 0 ≤ K) (hb : 1 ≤ (b : ℝ))
    (A : Matrix (TorusSite (b * N)) (TorusSite N) ℝ)
    (hA : ∀ x y, |A x y| ≤ (K / (b : ℝ) ^ 2) * Real.exp (-r * torusDist x (scaleSite b y) / b))
    (y z : TorusSite N) :
    |(Aᵀ * A) y z| ≤ (K ^ 2 * (2 * (1 + (r / 4)⁻¹)) ^ 4) * Real.exp (-(r / 4) * torusDist y z) := by
  let L := (2 * (1 + (r / 4)⁻¹)) ^ 4
  have hb₀ : (0 : ℝ) < b := zero_lt_one.trans_le hb
  have ha (x : TorusSite (b * N)) : Real.exp (-r * torusDist x (scaleSite b y) / b) *
      Real.exp (-r * torusDist x (scaleSite b z) / b) ≤
      Real.exp (-(r / 4) * torusDist y z) *
        Real.exp (-(r / 4) * torusDist1 (scaleSite b y) x / b) := by
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h₁ := contract_scaled_dist_le (b := b) y z
    have h₂ := coercive_dist_triangle (scaleSite b y) x (scaleSite b z)
    have h₃ := torusDist1_le_two_dist (scaleSite b y) x
    rw [coercive_dist_comm (scaleSite b y) x] at h₂ h₃
    apply le_of_mul_le_mul_right _ hb₀
    field_simp [hb₀.ne']
    linarith only [h₁, h₂, h₃, coercive_dist_nonneg x (scaleSite b z)]
  have hsum : ∑ x : TorusSite (b * N),
      Real.exp (-(r / 4) * torusDist1 (scaleSite b y) x / b) ≤ L * (b : ℝ) ^ 4 :=
    levels_sum_exp_dist1_mesh (r / 4) b (by positivity) hb _
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  calc
    _ ≤ ∑ x, |A x y * A x z| := abs_sum_le_sum_abs _ _
    _ ≤ (K / (b : ℝ) ^ 2) ^ 2 * Real.exp (-(r / 4) * torusDist y z) *
        ∑ x : TorusSite (b * N), Real.exp (-(r / 4) * torusDist1 (scaleSite b y) x / b) := by
      rw [mul_sum]
      refine sum_le_sum fun x _ => ?_
      rw [abs_mul]
      have h := mul_le_mul (hA x y) (hA x z) (abs_nonneg _) (by positivity)
      refine h.trans ?_
      calc
        _ = (K / (b : ℝ) ^ 2) ^ 2 * (Real.exp (-r * torusDist x (scaleSite b y) / b) *
          Real.exp (-r * torusDist x (scaleSite b z) / b)) := by ring
        _ ≤ _ := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (ha x) (sq_nonneg _)
    _ ≤ (K / (b : ℝ) ^ 2) ^ 2 * Real.exp (-(r / 4) * torusDist y z) * (L * (b : ℝ) ^ 4) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by change _ = (K ^ 2 * L) * _; field_simp [hb₀.ne']

private theorem metric_gram_eq (A : Matrix (TorusSite (b * N)) (TorusSite N) ℝ)
    (v : TorusField N) : v ⬝ᵥ ((Aᵀ * A) *ᵥ v) = ∑ x, (A *ᵥ v) x ^ 2 := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_transpose_mulVec]
  simp only [dotProduct, sq]

private theorem metric_gram_form {r hLconst : ℝ}
    (hL : ∀ (P : Matrix (TorusSite N) (TorusSite N) ℝ) (A s : ℝ), 0 ≤ A → P.IsSymm →
      (∀ x, ∑ y, P x y = s) → (∀ x y, |P x y| ≤ A * Real.exp (-r * torusDist x y)) →
      ∀ v : TorusField N, v ⬝ᵥ (P *ᵥ v) ≤ s * (∑ x, v x ^ 2) +
        A * hLconst * (v ⬝ᵥ (-laplacian N *ᵥ v)))
    (A : Matrix (TorusSite (b * N)) (TorusSite N) ℝ) (s B : ℝ) (hB : 0 ≤ B)
    (hRow : (Aᵀ * A) *ᵥ (fun _ => 1) = fun _ => s)
    (hEnv : ∀ x y, |(Aᵀ * A) x y| ≤ B * Real.exp (-r * torusDist x y))
    (v : TorusField N) :
    (∑ x, (A *ᵥ v) x ^ 2) ≤ s * (∑ x, v x ^ 2) + B * hLconst * (v ⬝ᵥ (-laplacian N *ᵥ v)) := by
  have hSym : (Aᵀ * A).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hRow' (x : TorusSite N) : ∑ y, (Aᵀ * A) x y = s := by
    simpa only [Matrix.mulVec, dotProduct, mul_one] using congrFun hRow x
  have h := hL _ B s hB hSym hRow' hEnv v
  rwa [metric_gram_eq] at h

/-- Step 5 of l.metric. Both form comparisons use constants chosen before b. -/
public theorem metric_reference_forms (hRef : GaussianReference.Stmt) (hAlias : GaussianReference.alias.Stmt) :
    ∃ B > (0 : ℝ), ∀ (b N : ℕ) [NeZero b] [NeZero N], 3 ≤ b → Odd b → Even N →
      ∀ (j : ℕ) (ν t : ℝ), ν ∈ Set.Icc (1 / 2 : ℝ) 2 → 0 < t → (b : ℝ) ^ 2 * t ≤ 1 →
      let J := refJ b j N ν t
      FormLE (((b : ℝ) ^ 2)⁻¹ • (Jᵀ * J)) (1 + B • (-laplacian N)) ∧
        FormLE (Jᵀ * (-laplacian (b * N)) * J) (B • (-laplacian N)) := by
  obtain ⟨r, hr, K, hK, hprof⟩ := metric_reference_profile hRef
  obtain ⟨L, hL, hform⟩ := transfer_kernel_form_bound (r / 4) (by positivity)
  let C := K ^ 2 * (2 * (1 + (r / 4)⁻¹)) ^ 4
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨4 * (C * L), by positivity, ?_⟩
  intro b N _ _ hb hodd hN j ν t hν ht ht'
  let J := refJ b j N ν t
  let E := ((b : ℝ)⁻¹) • J
  let D := fun k : Fin 4 => Matrix.of fun (x : TorusSite (b * N)) (y : TorusSite N) =>
    J (x + unitSite k) y - J x y
  have hb₀ : (0 : ℝ) < b := Nat.cast_pos.mpr (NeZero.pos b)
  have hb₁ : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have hJ (x y) := hprof b N hb hodd hN j ν t hν ht ht' x y
  have hE (x y) : |E x y| ≤ (K / (b : ℝ) ^ 2) * Real.exp (-r * torusDist x (scaleSite b y) / b) := by
    simp only [E, Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr hb₀.le)]
    have h := (le_add_of_nonneg_right (a := |J x y|)
      (mul_nonneg hb₀.le (sum_nonneg fun k _ => abs_nonneg (D k x y)))).trans (hJ x y)
    exact (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hb₀.le)).trans_eq (by field_simp)
  have hD (k x y) : |D k x y| ≤ (K / (b : ℝ) ^ 2) * Real.exp (-r * torusDist x (scaleSite b y) / b) := by
    have h₀ : |D k x y| ≤ ∑ j : Fin 4, |D j x y| :=
      single_le_sum (fun j _ => abs_nonneg (D j x y)) (mem_univ k)
    have h₁ := mul_le_mul_of_nonneg_left h₀ hb₀.le
    have h₂ := (le_add_of_nonneg_left (a := (b : ℝ) * ∑ j : Fin 4, |D j x y|)
      (abs_nonneg (J x y))).trans (hJ x y)
    have h := h₁.trans h₂
    calc
      _ ≤ (K / b * Real.exp (-r * torusDist x (scaleSite b y) / b)) / b :=
        (le_div_iff₀ hb₀).mpr (by rwa [mul_comm])
      _ = _ := by field_simp
  obtain ⟨a, ha, ha', hJ₁, hJt₁⟩ := metric_reference_constant hAlias hb hodd hN j hν ht
  have hErow : (Eᵀ * E) *ᵥ (fun _ => 1) = fun _ => ((b : ℝ) * a) ^ 2 := by
    simp only [E, Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]
    rw [hJ₁, show (fun _ : TorusSite (b * N) => a) = a • (fun _ => 1) from
      funext fun _ => (mul_one _).symm, Matrix.mulVec_smul, hJt₁]
    funext y
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp
  have hDmul (k : Fin 4) (v : TorusField N) (x : TorusSite (b * N)) :
      (D k *ᵥ v) x = (J *ᵥ v) (x + unitSite k) - (J *ᵥ v) x := by
    simp only [D, Matrix.mulVec, dotProduct, Matrix.of_apply, sub_mul, sum_sub_distrib]
  have hDrow (k : Fin 4) : ((D k)ᵀ * D k) *ᵥ (fun _ => 1) = fun _ => 0 := by
    have he : D k *ᵥ (fun _ => 1) = 0 := by
      funext x
      rw [hDmul, hJ₁]
      exact sub_self _
    rw [← Matrix.mulVec_mulVec, he, Matrix.mulVec_zero]
    rfl
  have hEform (v : TorusField N) := metric_gram_form (hform N) E _ C hC.le hErow
    (metric_scaled_gram_bound hr hK.le hb₁ E hE) v
  have hDform (k : Fin 4) (v : TorusField N) := metric_gram_form (hform N) (D k) 0 C hC.le (hDrow k)
    (metric_scaled_gram_bound hr hK.le hb₁ _ (hD k)) v
  have hnorm : ((b : ℝ) * a) ^ 2 ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left ha' hb₀.le
    rw [mul_inv_cancel₀ hb₀.ne'] at h
    simpa only [one_pow] using pow_le_pow_left₀ (mul_nonneg hb₀.le ha) h 2
  have hLap (v : TorusField N) : 0 ≤ v ⬝ᵥ (-laplacian N *ᵥ v) := by
    rw [convex_laplacian_energy]
    positivity
  refine ⟨fun v => ?_, fun v => ?_⟩
  · have he : (∑ x, (E *ᵥ v) x ^ 2) = v ⬝ᵥ ((((b : ℝ) ^ 2)⁻¹ • (Jᵀ * J)) *ᵥ v) := by
      rw [← metric_gram_eq]
      simp only [E, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← mul_inv, sq]
    change v ⬝ᵥ ((((b : ℝ) ^ 2)⁻¹ • (Jᵀ * J)) *ᵥ v) ≤
      v ⬝ᵥ ((1 + (4 * (C * L)) • (-laplacian N)) *ᵥ v)
    rw [← he]
    simp only [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul, show v ⬝ᵥ v = ∑ x, v x ^ 2 by simp only [dotProduct, sq]]
    have h₁ := mul_le_mul_of_nonneg_right hnorm (sum_nonneg (s := univ) fun x _ => sq_nonneg (v x))
    have h₂ := mul_nonneg (mul_nonneg hC.le hL.le) (hLap v)
    linarith only [hEform v, h₁, h₂]
  · change v ⬝ᵥ ((Jᵀ * (-laplacian (b * N)) * J) *ᵥ v) ≤
      v ⬝ᵥ (((4 * (C * L)) • (-laplacian N)) *ᵥ v)
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_transpose_mulVec, dotProduct_comm (-laplacian (b * N) *ᵥ (J *ᵥ v)),
      convex_laplacian_energy]
    simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    simp_rw [← hDmul]
    calc
      _ ≤ ∑ _ : Fin 4, C * L * (v ⬝ᵥ (-laplacian N *ᵥ v)) :=
        sum_le_sum fun k _ => by simpa only [zero_mul, zero_add] using hDform k v
      _ = _ := by simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]; ring

end Phi44.Proofs
