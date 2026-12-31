module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# The Cayley path of an orthogonal matrix, for `GapSmallRotation` (P2:L6213–6215)

For an orthogonal `M` with `1 + M` invertible the matrix `A = (1 - M)(1 + M)⁻¹` is skew, and
`t ↦ (1 - tA)(1 + tA)⁻¹` is a path of rotations from `1` to `M`. Its speed is at most `2δ`
when `M` moves every vector `v` by at most `δ‖v‖` and `δ ≤ 1/2`.
-/

public section

open Matrix

namespace SigmaModel.GapSmallRotation

variable {n : ℕ}

/-- The Cayley transform `(1 - A)(1 + A)⁻¹`. -/
@[expose] noncomputable def cayley (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (1 - A) * (1 + A)⁻¹

/-- The action of a matrix on Euclidean vectors. -/
noncomputable abbrev op (A : Matrix (Fin n) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) A

private theorem op_mul_apply (A B : Matrix (Fin n) (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    op (A * B) v = op A (op B v) := by
  simp only [op, map_mul]
  rfl

private theorem op_one_apply (v : EuclideanSpace ℝ (Fin n)) :
    op (1 : Matrix (Fin n) (Fin n) ℝ) v = v := by
  simp only [op, map_one]
  rfl

/-- A skew matrix gives a vector orthogonal to its argument. -/
private theorem inner_skew {A : Matrix (Fin n) (Fin n) ℝ} (hA : Aᵀ = -A)
    (v : EuclideanSpace ℝ (Fin n)) : inner ℝ v (op A v) = (0 : ℝ) := by
  have h : v.ofLp ⬝ᵥ A *ᵥ v.ofLp = 0 := by
    have h1 : v.ofLp ⬝ᵥ A *ᵥ v.ofLp = v.ofLp ⬝ᵥ Aᵀ *ᵥ v.ofLp := by
      rw [dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]
    rw [hA, neg_mulVec, dotProduct_neg] at h1
    linarith
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simpa [op, dotProduct_comm] using h

private theorem norm_le_one_add {A : Matrix (Fin n) (Fin n) ℝ} (hA : Aᵀ = -A)
    (v : EuclideanSpace ℝ (Fin n)) : ‖v‖ ≤ ‖op (1 + A) v‖ := by
  have h : op (1 + A) v = v + op A v := by
    simp only [op, map_add, map_one]
    rfl
  have hs : ‖v‖ ^ 2 ≤ ‖op (1 + A) v‖ ^ 2 := by
    rw [h, norm_add_sq_real, inner_skew hA]
    nlinarith [sq_nonneg ‖op A v‖]
  exact le_of_sq_le_sq hs (norm_nonneg _)

private theorem det_ne_zero_of_norm (B : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) (hc : 0 < c)
    (h : ∀ v, c * ‖v‖ ≤ ‖op B v‖) : B.det ≠ 0 := by
  intro h0
  obtain ⟨v, hv, hBv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  have h1 := h (WithLp.toLp 2 v)
  have h2 : op B (WithLp.toLp 2 v) = 0 := by
    simp [op, hBv]
  rw [h2, norm_zero] at h1
  have h3 : ‖WithLp.toLp 2 v‖ = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right h1 hc) (norm_nonneg _)
  exact hv (by simpa using h3)

private theorem isUnit_one_add {A : Matrix (Fin n) (Fin n) ℝ} (hA : Aᵀ = -A) :
    IsUnit (1 + A).det :=
  (det_ne_zero_of_norm _ 1 one_pos fun v => by simpa using norm_le_one_add hA v).isUnit

/-- The Cayley transform of a skew matrix is a rotation. -/
theorem cayley_mem {A : Matrix (Fin n) (Fin n) ℝ} (hA : Aᵀ = -A) :
    cayley A ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ := by
  have hu := isUnit_one_add hA
  have htr : (1 - A) = (1 + A)ᵀ := by
    rw [transpose_add, transpose_one, hA, sub_eq_add_neg]
  have hu' : IsUnit (1 - A).det := by rwa [htr, det_transpose]
  have hcomm : (1 + A) * (1 - A) = (1 - A) * (1 + A) := by noncomm_ring
  rw [Matrix.mem_specialOrthogonalGroup_iff]
  constructor
  · rw [Matrix.mem_orthogonalGroup_iff']
    have h1 : (cayley A)ᵀ = (1 - A)⁻¹ * (1 + A) := by
      rw [cayley, transpose_mul, transpose_nonsing_inv, ← htr, transpose_sub, transpose_one,
        hA, sub_neg_eq_add]
    change (cayley A)ᵀ * cayley A = 1
    rw [h1, cayley, Matrix.mul_assoc, ← Matrix.mul_assoc (1 + A), hcomm,
      Matrix.mul_assoc (1 - A), mul_nonsing_inv _ hu, Matrix.mul_one,
      nonsing_inv_mul _ hu']
  · rw [cayley, det_mul, det_nonsing_inv, htr, det_transpose, Ring.mul_inverse_cancel _ hu]

/-- The skew matrix whose Cayley transform is `M`. -/
@[expose] noncomputable def generator (M : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (1 - M) * (1 + M)⁻¹

/-- `M` moves every vector by at most `δ` times its length. -/
@[expose] def Near (δ : ℝ) (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ‖op (M - 1)‖ ≤ δ

private theorem norm_sub_one_le {δ : ℝ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : Near δ M)
    (w : EuclideanSpace ℝ (Fin n)) : ‖op (M - 1) w‖ ≤ δ * ‖w‖ :=
  (op (M - 1)).le_of_opNorm_le hM w

private theorem norm_one_add_ge {δ : ℝ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : Near δ M)
    (w : EuclideanSpace ℝ (Fin n)) : (2 - δ) * ‖w‖ ≤ ‖op (1 + M) w‖ := by
  have h : op (1 + M) w = (2 : ℝ) • w + op (M - 1) w := by
    simp only [op, map_add, map_sub, map_one, _root_.add_apply, _root_.sub_apply,
      one_apply_eq_self]
    rw [two_smul]
    abel
  have h1 := norm_sub_le_norm_add ((2 : ℝ) • w) (op (M - 1) w)
  rw [← h, norm_smul, Real.norm_ofNat] at h1
  linarith [norm_sub_one_le hM w]

private theorem isUnit_of_near {δ : ℝ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : Near δ M)
    (hδ : δ ≤ 1 / 2) : IsUnit (1 + M).det := by
  refine (det_ne_zero_of_norm _ 1 one_pos fun w => ?_).isUnit
  have := norm_one_add_ge hM w
  nlinarith [norm_nonneg w]

private theorem norm_generator_le {δ : ℝ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : Near δ M)
    (h0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2) (u : EuclideanSpace ℝ (Fin n)) :
    ‖op (generator M) u‖ ≤ δ * ‖u‖ := by
  set w := op (1 + M)⁻¹ u with hw
  have hu : op (1 + M) w = u := by
    rw [hw, ← op_mul_apply, mul_nonsing_inv _ (isUnit_of_near hM hδ), op_one_apply]
  have hwu : ‖w‖ ≤ ‖u‖ := by
    have := norm_one_add_ge hM w
    rw [hu] at this
    nlinarith [norm_nonneg w]
  have hg : op (generator M) u = -(op (M - 1) w) := by
    rw [generator, op_mul_apply, ← hw]
    simp only [op, map_sub, map_one, _root_.sub_apply, one_apply_eq_self, neg_sub]
  rw [hg, norm_neg]
  exact (norm_sub_one_le hM w).trans (mul_le_mul_of_nonneg_left hwu h0)

private theorem generator_skew {δ : ℝ} {M : Matrix (Fin n) (Fin n) ℝ}
    (ho : M ∈ Matrix.orthogonalGroup (Fin n) ℝ) (hM : Near δ M) (hδ : δ ≤ 1 / 2) :
    (generator M)ᵀ = -generator M := by
  have hu := isUnit_of_near hM hδ
  have h1 : Mᵀ * M = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).1 ho
  have hu' : IsUnit (1 + Mᵀ).det := by
    rwa [← transpose_one (n := Fin n) (α := ℝ), ← transpose_add, det_transpose]
  have key : (1 - Mᵀ) * (1 + M) = (1 + Mᵀ) * (M - 1) := by
    simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.one_mul,
      Matrix.mul_one, h1]
    abel
  have h2 : (generator M)ᵀ = (1 + Mᵀ)⁻¹ * (1 - Mᵀ) := by
    rw [generator, transpose_mul, transpose_nonsing_inv, transpose_add, transpose_sub,
      transpose_one]
  have h3 : -generator M = (M - 1) * (1 + M)⁻¹ := by
    rw [generator, ← Matrix.neg_mul, neg_sub]
  rw [h2, h3]
  have h4 := congrArg (fun X => (1 + Mᵀ)⁻¹ * X * (1 + M)⁻¹) key
  simpa only [Matrix.mul_assoc, mul_nonsing_inv _ hu, Matrix.mul_one,
    nonsing_inv_mul_cancel_left _ _ hu'] using h4

private theorem cayley_generator {δ : ℝ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : Near δ M)
    (hδ : δ ≤ 1 / 2) : cayley (generator M) = M := by
  have hu := isUnit_of_near hM hδ
  have h1 : 1 + generator M = (2 : ℝ) • (1 + M)⁻¹ := by
    conv_lhs => arg 1; rw [← mul_nonsing_inv _ hu]
    rw [generator, ← Matrix.add_mul, show 1 + M + (1 - M) = (2 : ℝ) • (1 : Matrix _ _ ℝ) by
      rw [two_smul]; abel, Matrix.smul_mul, Matrix.one_mul]
  have h2 : 1 - generator M = (2 : ℝ) • (M * (1 + M)⁻¹) := by
    conv_lhs => arg 1; rw [← mul_nonsing_inv _ hu]
    rw [generator, ← Matrix.sub_mul, show 1 + M - (1 - M) = (2 : ℝ) • M by
      rw [two_smul]; abel, Matrix.smul_mul]
  have h3 : (1 + generator M)⁻¹ = (1 / 2 : ℝ) • (1 + M) := by
    apply inv_eq_right_inv
    rw [h1, Matrix.smul_mul, Matrix.mul_smul, smul_smul, nonsing_inv_mul _ hu]
    norm_num
  rw [cayley, h2, h3, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc,
    nonsing_inv_mul _ hu, Matrix.mul_one]
  norm_num

private theorem cayley_eq_two {A : Matrix (Fin n) (Fin n) ℝ} (hA : Aᵀ = -A) :
    cayley A = (2 : ℝ) • (1 + A)⁻¹ - 1 := by
  have h : (1 - A) = (2 : ℝ) • 1 - (1 + A) := by rw [two_smul]; abel
  rw [cayley, h, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul,
    mul_nonsing_inv _ (isUnit_one_add hA)]

private theorem norm_inv_le {A : Matrix (Fin n) (Fin n) ℝ} (hA : Aᵀ = -A)
    (u : EuclideanSpace ℝ (Fin n)) : ‖op (1 + A)⁻¹ u‖ ≤ ‖u‖ := by
  have h := norm_le_one_add hA (op (1 + A)⁻¹ u)
  rwa [← op_mul_apply, mul_nonsing_inv _ (isUnit_one_add hA), op_one_apply] at h

private theorem skew_smul {A : Matrix (Fin n) (Fin n) ℝ} (hA : Aᵀ = -A) (t : ℝ) :
    (t • A)ᵀ = -(t • A) := by
  rw [transpose_smul, hA, smul_neg]

/-- The Cayley path `t ↦ C(tA)` of a skew `A` with `‖Au‖ ≤ δ‖u‖` has speed at most `2δ`. -/
private theorem norm_path_sub_le {A : Matrix (Fin n) (Fin n) ℝ} (hA : Aᵀ = -A) {δ : ℝ}
    (h0 : 0 ≤ δ) (hb : ∀ u, ‖op A u‖ ≤ δ * ‖u‖) (s t : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    ‖op (cayley (s • A)) v - op (cayley (t • A)) v‖ ≤ 2 * δ * |s - t| * ‖v‖ := by
  have hs := isUnit_one_add (skew_smul hA s)
  have ht := isUnit_one_add (skew_smul hA t)
  have hres : (1 + s • A)⁻¹ - (1 + t • A)⁻¹ =
      (1 + s • A)⁻¹ * ((t - s) • A) * (1 + t • A)⁻¹ := by
    have : (t - s) • A = (1 + t • A) - (1 + s • A) := by rw [sub_smul]; abel
    rw [this, Matrix.mul_sub, nonsing_inv_mul _ hs, Matrix.sub_mul, Matrix.one_mul,
      Matrix.mul_assoc, mul_nonsing_inv _ ht, Matrix.mul_one]
  have hd : op (cayley (s • A)) v - op (cayley (t • A)) v =
      (2 : ℝ) • op ((1 + s • A)⁻¹ - (1 + t • A)⁻¹) v := by
    rw [cayley_eq_two (skew_smul hA s), cayley_eq_two (skew_smul hA t)]
    simp only [op, map_sub, map_smul, map_one, _root_.sub_apply, _root_.smul_apply, smul_sub]
    abel
  set w := op (1 + t • A)⁻¹ v with hw
  have hw' : ‖w‖ ≤ ‖v‖ := norm_inv_le (skew_smul hA t) v
  have hm : ‖op ((t - s) • A) w‖ ≤ |s - t| * (δ * ‖v‖) := by
    have : op ((t - s) • A) w = (t - s) • op A w := by
      simp only [op, map_smul, _root_.smul_apply]
    rw [this, norm_smul, Real.norm_eq_abs, abs_sub_comm]
    exact mul_le_mul_of_nonneg_left
      ((hb w).trans (mul_le_mul_of_nonneg_left hw' h0)) (abs_nonneg _)
  rw [hd, hres, norm_smul, Real.norm_ofNat, op_mul_apply, op_mul_apply, ← hw]
  have := (norm_inv_le (skew_smul hA s) (op ((t - s) • A) w)).trans hm
  nlinarith

/-- The path of rotations from the identity to `M`. -/
@[expose] noncomputable def path (t : ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  cayley (t • generator M)

theorem path_zero (M : Matrix (Fin n) (Fin n) ℝ) : path 0 M = 1 := by
  simp [path, cayley]

theorem path_one {δ : ℝ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : Near δ M) (hδ : δ ≤ 1 / 2) :
    path 1 M = M := by
  rw [path, one_smul, cayley_generator hM hδ]

theorem path_mem {δ : ℝ} {M : Matrix (Fin n) (Fin n) ℝ}
    (ho : M ∈ Matrix.orthogonalGroup (Fin n) ℝ) (hM : Near δ M) (hδ : δ ≤ 1 / 2) (t : ℝ) :
    path t M ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ :=
  cayley_mem (skew_smul (generator_skew ho hM hδ) t)

theorem norm_path_sub {δ : ℝ} {M : Matrix (Fin n) (Fin n) ℝ}
    (ho : M ∈ Matrix.orthogonalGroup (Fin n) ℝ) (hM : Near δ M) (h0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2)
    (s t : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    ‖op (path s M) v - op (path t M) v‖ ≤ 2 * δ * |s - t| * ‖v‖ :=
  norm_path_sub_le (generator_skew ho hM hδ) h0 (norm_generator_le hM h0 hδ) s t v

end SigmaModel.GapSmallRotation
