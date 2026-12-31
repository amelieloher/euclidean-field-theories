module

public import SigmaModel.Proofs.FormCalc.Labels.LabelBasis
public import Mathlib.Tactic.Linarith
public import SigmaModel.Proofs.Cost.PathLength.Rotations

/-! Finite quadratic-form comparison for MobMatrix, L5373–L5377. -/

public section

open scoped InnerProductSpace

namespace SigmaModel.MobMatrix

/-- A nonnegative symmetric form on the span of a finite family is bounded by
its diagonal sum times the counting norm, with a factor equal to the family size. -/
theorem trace_bound {ι V : Type*} [Fintype ι] [AddCommGroup V] [Module ℝ V]
    (K : LinearMap.BilinForm ℝ V) (hs : K.IsSymm) (b : ι → V)
    (hpos : ∀ x : ι → ℝ, 0 ≤ K (∑ i, x i • b i) (∑ i, x i • b i))
    (x : ι → ℝ) :
    K (∑ i, x i • b i) (∑ i, x i • b i) ≤
      (Fintype.card ι : ℝ) * (∑ i, K (b i) (b i)) * ∑ i, x i ^ 2 := by
  classical
  have hb (i : ι) : 0 ≤ K (b i) (b i) := by
    simpa using hpos (Pi.single i 1)
  have hsingle (i : ι) (c : ℝ) : (∑ j, (Pi.single i c : ι → ℝ) j • b j) =
      c • b i := by simp
  have hpair (i j : ι) :
      2 * K (x i • b i) (x j • b j) ≤
        x i ^ 2 * K (b i) (b i) + x j ^ 2 * K (b j) (b j) := by
    have h := hpos (Pi.single i (x i) - Pi.single j (x j))
    simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, hsingle] at h
    simp only [map_sub, LinearMap.sub_apply] at h
    rw [hs.eq (x j • b j) (x i • b i)] at h
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at h ⊢
    nlinarith
  have hsum : (∑ i, ∑ j, K (x i • b i) (x j • b j)) ≤
      (Fintype.card ι : ℝ) * ∑ i, x i ^ 2 * K (b i) (b i) := by
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset ι))
      fun i _ => Finset.sum_le_sum (s := (Finset.univ : Finset ι)) fun j _ => hpair i j
    simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul] at h
    have he : (∑ i, x i ^ 2 * ((Fintype.card ι : ℝ) * K (b i) (b i))) =
        (Fintype.card ι : ℝ) * ∑ i, x i ^ 2 * K (b i) (b i) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [he] at h
    linarith
  simp only [map_sum, LinearMap.sum_apply]
  rw [Finset.sum_comm]
  refine hsum.trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ =>
    by
      rw [mul_comm (∑ j, K (b j) (b j))]
      exact mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (fun j _ => hb j) (Finset.mem_univ i)) (sq_nonneg _)

open FormCalc CostPathLength

private theorem plane_expansion {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.transpose = -A) :
    A = ∑ p ∈ planes n, A p.1 p.2 • planeGen p.1 p.2 := by
  classical
  have h := ((LabelBasis.proof Unit n).1 (fun _ => A) (fun _ => hA)).1 ()
  rw [Fintype.sum_prod_type] at h
  simp [unitRot, labelCoeff] at h
  exact h.trans (Finset.sum_subtype (p := fun p : Fin n × Fin n => p.1 < p.2)
    (planes n) (by intro p; simp [planes])
    (fun p => A p.1 p.2 • planeGen p.1 p.2)).symm

private theorem plane_normSq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.transpose = -A) :
    soNormSq A = ∑ p ∈ planes n, A p.1 p.2 ^ 2 := by
  classical
  have h := ((LabelBasis.proof Unit n).1 (fun _ => A) (fun _ => hA)).2
  rw [Fintype.sum_prod_type] at h
  simp only [Fintype.sum_unique, labelCoeff] at h
  exact h.trans (Finset.sum_subtype (p := fun p : Fin n × Fin n => p.1 < p.2)
    (planes n) (by intro p; simp [planes]) (fun p => A p.1 p.2 ^ 2)).symm

private noncomputable def shiftForm {n : ℕ}
    (K : LinearMap.BilinForm ℝ (Matrix (Fin n) (Fin n) ℝ)) (e : Amb n) (t ξ : ℝ) :
    LinearMap.BilinForm ℝ (Matrix (Fin n) (Fin n) ℝ) :=
  LinearMap.mk₂ ℝ (fun A B => K A B / t -
    inner ℝ (Matrix.toEuclideanLin A e) (Matrix.toEuclideanLin B e) +
      ξ * ∑ p ∈ planes n, A p.1 p.2 * B p.1 p.2)
    (by intros; simp only [map_add, LinearMap.add_apply, inner_add_left, Matrix.add_apply,
      add_mul, Finset.sum_add_distrib]; ring)
    (by intros; simp only [map_smul, LinearMap.smul_apply, real_inner_smul_left,
      Matrix.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]; ring)
    (by intros; simp only [map_add, LinearMap.add_apply, inner_add_right, Matrix.add_apply,
      mul_add, Finset.sum_add_distrib]; ring)
    (by intros; simp only [map_smul, LinearMap.smul_apply, real_inner_smul_right,
      Matrix.smul_apply, smul_eq_mul, mul_left_comm, ← Finset.mul_sum]; ring)

private theorem shiftForm_diag {n : ℕ}
    (K : LinearMap.BilinForm ℝ (Matrix (Fin n) (Fin n) ℝ)) (e : Amb n) (t ξ : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.transpose = -A) :
    shiftForm K e t ξ A A = K A A / t - ‖Matrix.toEuclideanLin A e‖ ^ 2 +
      ξ * soNormSq A := by
  change K A A / t - inner ℝ (Matrix.toEuclideanLin A e) (Matrix.toEuclideanLin A e) +
    ξ * ∑ p ∈ planes n, A p.1 p.2 * A p.1 p.2 = _
  rw [real_inner_self_eq_norm_sq, plane_normSq A hA]
  simp [pow_two]

/-- Trace and a simultaneous lower bound control the skew quadratic-form error. -/
theorem skew_comparison {n : ℕ} (K : LinearMap.BilinForm ℝ (Matrix (Fin n) (Fin n) ℝ))
    (hK : K.IsSymm) (e : Amb n) (he : ‖e‖ = 1) {t ξ E : ℝ}
    (hξ : 0 ≤ ξ) (hE : 0 ≤ E)
    (hlow : ∀ A, A.transpose = -A →
      ‖Matrix.toEuclideanLin A e‖ ^ 2 - ξ * soNormSq A ≤ K A A / t)
    (htrace : (∑ p ∈ planes n, K (planeGen p.1 p.2) (planeGen p.1 p.2) / t) -
      ((n : ℝ) - 1) ≤ E)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.transpose = -A) :
    |K A A / t - ‖Matrix.toEuclideanLin A e‖ ^ 2| ≤
      (E * (planes n).card + ((planes n).card ^ 2 + 1 : ℕ) * ξ) * soNormSq A := by
  classical
  let P := ↥(planes n)
  let b (p : P) := planeGen p.val.1 p.val.2
  let x (p : P) := A p.val.1 p.val.2
  let S := shiftForm K e t ξ
  have hsk (p : P) : (b p).transpose = -b p := plane_skew _ _
  have hS : S.IsSymm := by
    constructor
    intro A B
    change K A B / t - inner ℝ (Matrix.toEuclideanLin A e) (Matrix.toEuclideanLin B e) +
      ξ * ∑ p ∈ planes n, A p.1 p.2 * B p.1 p.2 = _
    change _ = K B A / t -
      inner ℝ (Matrix.toEuclideanLin B e) (Matrix.toEuclideanLin A e) +
      ξ * ∑ p ∈ planes n, B p.1 p.2 * A p.1 p.2
    rw [hK.eq A B, real_inner_comm]
    simp only [mul_comm (A _ _) (B _ _)]
  have hpos (z : P → ℝ) :
      0 ≤ S (∑ i, z i • b i) (∑ i, z i • b i) := by
    have hskew : (∑ i, z i • b i).transpose = -(∑ i, z i • b i) := by
      simp only [Matrix.transpose_sum, Matrix.transpose_smul, hsk, smul_neg, Finset.sum_neg_distrib]
    rw [shiftForm_diag K e t ξ _ hskew]
    linarith [hlow _ hskew]
  have hb := trace_bound S hS b hpos x
  have hex : (∑ i, x i • b i) = A := by
    exact (Finset.sum_coe_sort (planes n) _).trans (plane_expansion A hA).symm
  have hnorm : (∑ i, x i ^ 2) = soNormSq A :=
    (Finset.sum_coe_sort (planes n) _).trans (plane_normSq A hA).symm
  have htr : (∑ i, S (b i) (b i)) ≤ E + (planes n).card * ξ := by
    have hdiag (p : P) := shiftForm_diag K e t ξ (b p) (hsk p)
    change (∑ i, shiftForm K e t ξ (b i) (b i)) ≤ _
    simp_rw [hdiag]
    have hunit (p : P) : soNormSq (b p) = 1 :=
      plane_norm _ _ (by simpa [planes] using p.property)
    simp only [hunit, mul_one, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [show Fintype.card P = (planes n).card from Fintype.card_coe _]
    rw [show (∑ p : P, ‖Matrix.toEuclideanLin (b p) e‖ ^ 2) = (n : ℝ) - 1 by
      rw [Finset.sum_coe_sort (planes n) (fun p => ‖Matrix.toEuclideanLin
        (planeGen p.1 p.2) e‖ ^ 2)]
      exact (LabelBasis.proof Unit n).2.2.1
        ⟨e, by simpa [Metric.mem_sphere, dist_zero_right] using he⟩]
    rw [show (∑ p : P, K (b p) (b p) / t) =
      ∑ p ∈ planes n, K (planeGen p.1 p.2) (planeGen p.1 p.2) / t from
      Finset.sum_coe_sort (planes n)
        (fun p => K (planeGen p.1 p.2) (planeGen p.1 p.2) / t)]
    linarith
  rw [hex, hnorm, Fintype.card_coe, shiftForm_diag K e t ξ A hA] at hb
  have hu := hb.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left htr (by positivity)) (soNormSq_nonneg A))
  have hn := soNormSq_nonneg A
  have hC : ξ ≤ E * (planes n).card + ((planes n).card ^ 2 + 1 : ℕ) * ξ := by
    push_cast
    nlinarith [mul_nonneg hE (show 0 ≤ ((planes n).card : ℝ) by positivity),
      mul_nonneg (sq_nonneg ((planes n).card : ℝ)) hξ]
  apply abs_le.mpr
  constructor
  · linarith [hlow A hA, mul_le_mul_of_nonneg_right hC hn]
  · push_cast
    nlinarith only [hu, mul_nonneg hξ hn]

end SigmaModel.MobMatrix
