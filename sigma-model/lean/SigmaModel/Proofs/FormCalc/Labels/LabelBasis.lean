module

public import SigmaModel.Proofs.FormCalc.Labels.PinProjections
public import SigmaModel.Proofs.Bg.Sphere.Harmonics.Frame

/-! # LabelBasis
The coordinate-plane basis and its squared rotation lengths at L3849–L3854 and L4763.
-/

public section

open scoped Matrix

namespace SigmaModel.FormCalc

open Finset Matrix

private theorem skew_entry {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.transpose = -A) (i j : Fin n) : A j i = -A i j :=
  congrArg (fun B : Matrix (Fin n) (Fin n) ℝ => B i j) hA

private theorem trace_square_entries {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    soNormSq A = (∑ p : Fin n × Fin n, A p.2 p.1 ^ 2) / 2 := by
  rw [Fintype.sum_prod_type]
  simp only [soNormSq, trace, Matrix.diag, mul_apply, transpose_apply, pow_two]

private theorem skew_norm_planes {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.transpose = -A) : soNormSq A = ∑ p : Bg.RotPlane n, A p.1.1 p.1.2 ^ 2 := by
  let f : Fin n × Fin n → ℝ := fun p => A p.1 p.2 ^ 2
  have hs (p : Fin n × Fin n) : f p.swap = f p := by
    simp [f, skew_entry hA p.1 p.2]
  have hz (i : Fin n) : f (i, i) = 0 := by
    have hd := skew_entry hA i i
    have : A i i = 0 := by linarith
    simp [f, this]
  have hsum : ∑ p with ¬p.1 < p.2, f p = ∑ p ∈ planes n, f p := by
    simp only [planes, sum_filter]
    refine Fintype.sum_equiv (Equiv.prodComm _ _) _ _ (fun p => ?_)
    by_cases hlt : p.2 < p.1
    · by_cases h' : p.1 < p.2
      · exact (lt_asymm hlt h').elim
      · simp [hlt, h', hs]
    · by_cases he : p.1 = p.2
      · obtain ⟨i, j⟩ := p
        change i = j at he
        subst j
        simp [hz]
      · have h' : p.1 < p.2 := lt_of_le_of_ne (le_of_not_gt hlt) he
        simp [hlt, h']
  have hpart := sum_filter_add_sum_filter_not univ (fun p : Fin n × Fin n => p.1 < p.2) f
  change (∑ p ∈ planes n, f p) + (∑ p with ¬p.1 < p.2, f p) = _ at hpart
  rw [hsum] at hpart
  rw [trace_square_entries]
  have hall : (∑ p : Fin n × Fin n, A p.2 p.1 ^ 2) = ∑ p, f p :=
    sum_congr rfl fun p _ => hs p
  rw [hall, ← hpart]
  have hsub : (∑ p : Bg.RotPlane n, f p) = ∑ p ∈ planes n, f p := by
    simpa [planes] using (sum_subtype_eq_sum_filter (s := univ) (p := fun p => p.1 < p.2) f)
  rw [hsub]
  ring

private theorem gen_entry {n : ℕ} (p : Fin n × Fin n) (i j : Fin n) :
    planeGen p.1 p.2 i j =
      (if p = (i, j) then 1 else 0) - (if p = (j, i) then 1 else 0) := by
  simp [planeGen, Matrix.single_apply, Prod.ext_iff, and_comm, eq_comm]

private theorem sum_plane_entry {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    (∑ p : Bg.RotPlane n, A p.1.1 p.1.2 * planeGen p.1.1 p.1.2 i j) =
      (if i < j then A i j else 0) - (if j < i then A j i else 0) := by
  simp only [gen_entry, mul_sub, sum_sub_distrib]
  have h (a b : Fin n) :
      (∑ p : Bg.RotPlane n, A p.1.1 p.1.2 * if (p : Fin n × Fin n) = (a, b)
        then (1 : ℝ) else 0) = if a < b then A a b else 0 := by
    have hs := sum_subtype_eq_sum_filter (s := (univ : Finset (Fin n × Fin n)))
      (p := fun p => p.1 < p.2)
      (fun p => A p.1 p.2 * if p = (a, b) then (1 : ℝ) else 0)
    simpa using hs
  rw [h, h]

private theorem label_expansion {X : Type} [Fintype X] {n : ℕ}
    (A : X → Matrix (Fin n) (Fin n) ℝ) (hA : ∀ x, (A x).transpose = -A x) (x : X) :
    A x = ∑ α : RotLabel X n, labelCoeff A α • unitRot α x := by
  classical
  ext i j
  rw [Fintype.sum_prod_type]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, labelCoeff, unitRot]
  rw [sum_eq_single x]
  · simp only [ite_true]
    rw [sum_plane_entry]
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [hij, lt_asymm hij]
    · simp
      linarith [skew_entry (hA x) i i]
    · simp [hji, lt_asymm hji, skew_entry (hA x) i j]
  · intro y _ hy
    simp [Ne.symm hy]
  · simp

private theorem label_coeff_unit {X : Type} {n : ℕ}
    (α η : RotLabel X n) [Decidable (α = η)] :
    labelCoeff (unitRot α) η = if α = η then 1 else 0 := by
  classical
  obtain ⟨x, ⟨⟨i, j⟩, hij⟩⟩ := α
  obtain ⟨y, ⟨⟨a, b⟩, hab⟩⟩ := η
  have hn : (i, j) ≠ (b, a) := by
    intro h
    injection h with h₁ h₂
    subst i
    subst j
    exact lt_asymm hab hij
  simp only [labelCoeff, unitRot]
  split
  · rename_i hy
    subst y
    rw [show planeGen i j a b = _ from gen_entry (i, j) a b, ite_eq_right hn, sub_zero]
    congr 1
    simp
  · rename_i hxy
    simp [Prod.mk.injEq, Ne.symm hxy]

private theorem plane_orientation {n : ℕ} (p : Bg.RotPlane n) (v : Amb n) :
    Matrix.toEuclideanLin (planeGen p.1.1 p.1.2) v = -Bg.planeGenerator p v := by
  ext i
  change ((planeGen p.1.1 p.1.2) *ᵥ v.ofLp) i = (-Bg.planeGenerator p v) i
  simp only [planeGen, sub_mulVec, Pi.sub_apply, single_mulVec, one_mul, Bg.planeGenerator,
    Bg.spinGenerator, _root_.sub_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, EuclideanSpace.inner_single_left, RCLike.conj_to_real,
    PiLp.neg_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]
  by_cases hi : i = p.1.1 <;> by_cases hj : i = p.1.2 <;>
    simp [Function.update_apply, hi, hj, eq_comm]

private theorem sum_rotation_lengths {n : ℕ} (q : Sph n) :
    (∑ p ∈ planes n, ‖Matrix.toEuclideanLin (planeGen p.1 p.2) (q : Amb n)‖ ^ 2) =
      (n : ℝ) - 1 := by
  have hsub : (∑ p : Bg.RotPlane n,
      ‖Matrix.toEuclideanLin (planeGen p.1.1 p.1.2) (q : Amb n)‖ ^ 2) =
      ∑ p ∈ planes n, ‖Matrix.toEuclideanLin (planeGen p.1 p.2) (q : Amb n)‖ ^ 2 := by
    simpa [planes] using (sum_subtype_eq_sum_filter (s := (univ : Finset (Fin n × Fin n)))
      (p := fun p => p.1 < p.2)
      (fun p => ‖Matrix.toEuclideanLin (planeGen p.1 p.2) (q : Amb n)‖ ^ 2))
  rw [← hsub]
  simp only [plane_orientation, norm_neg, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  rw [sum_comm]
  have h (i : Fin n) :
      (∑ p : Bg.RotPlane n, (Bg.planeGenerator p q i) ^ 2) = 1 - q.val i ^ 2 := by
    simpa only [pow_two, ite_true] using Bg.Harmonics.sum_plane_products q i i
  rw [sum_congr rfl (fun i _ => h i), sum_sub_distrib]
  have hq : (∑ i, q.val i ^ 2) = 1 := by
    have hn : ‖(q : Amb n)‖ = 1 := mem_sphere_zero_iff_norm.mp q.property
    have hs : ‖(q : Amb n)‖ ^ 2 = 1 := by rw [hn, one_pow]
    rwa [EuclideanSpace.norm_sq_eq, show (∑ i, ‖(q : Amb n).ofLp i‖ ^ 2) =
      (∑ i, q.val i ^ 2) by simp only [Real.norm_eq_abs, sq_abs]] at hs
  simp [hq]

private theorem skew_apply_bound {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (v : Amb n)
    (hA : A.transpose = -A) : ‖Matrix.toEuclideanLin A v‖ ^ 2 ≤ soNormSq A * ‖v‖ ^ 2 := by
  by_cases hv : v = 0
  · simp [hv]
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let e : Sph n := ⟨‖v‖⁻¹ • v, mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hn.le), inv_mul_cancel₀ hn.ne'])⟩
  have h := (PinProjections.proof n e A hA).2.2.2.2.2
  have hnonneg : 0 ≤ soNormSq (verticalPart e A) := by
    rw [trace_square_entries]
    positivity
  have hunit : ‖Matrix.toEuclideanLin A (e : Amb n)‖ ^ 2 ≤ soNormSq A := by
    rw [← h.1, h.2.1]
    exact le_add_of_nonneg_right hnonneg
  have hv' : v = ‖v‖ • (e : Amb n) := by
    change v = ‖v‖ • ‖v‖⁻¹ • v
    rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
  calc
    ‖Matrix.toEuclideanLin A v‖ ^ 2 =
        ‖Matrix.toEuclideanLin A (e : Amb n)‖ ^ 2 * ‖v‖ ^ 2 := by
      conv_lhs => rw [hv']
      rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hn.le]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hunit (sq_nonneg _)

theorem LabelBasis.proof : LabelBasis.Stmt := by
  classical
  intro X _ n
  refine ⟨?_, fun α η => label_coeff_unit α η, sum_rotation_lengths, skew_apply_bound⟩
  intro A hA
  refine ⟨label_expansion A hA, ?_⟩
  rw [Fintype.sum_prod_type]
  exact sum_congr rfl fun x _ => skew_norm_planes (hA x)

end SigmaModel.FormCalc


