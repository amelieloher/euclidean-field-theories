module

public import SigmaModel.Statements.Bg.Lattice.MatrixLipschitz
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Matrix comparison at a common positive spectral bound

`MatrixLipschitz.proof` supplies entrywise bounds for L7073 and L7082–L7087.
`MatrixLogLipschitz.proof` supplies the logarithm estimate for L7073.
-/

public section

open Matrix
open scoped BigOperators Matrix

namespace SigmaModel.Bg

private theorem abs_log_sub_le {c x y : ℝ} (hc : 0 < c) (hx : c ≤ x) (hy : c ≤ y) :
    |Real.log x - Real.log y| ≤ c⁻¹ * |x - y| := by
  have hx' := hc.trans_le hx
  have hy' := hc.trans_le hy
  have bound {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hct : c ≤ t) :
      Real.log s - Real.log t ≤ c⁻¹ * |s - t| := calc
    _ = Real.log (s / t) := (Real.log_div hs.ne' ht.ne').symm
    _ ≤ s / t - 1 := Real.log_le_sub_one_of_pos (div_pos hs ht)
    _ = t⁻¹ * (s - t) := by rw [div_eq_mul_inv, mul_sub, inv_mul_cancel₀ ht.ne', mul_comm s]
    _ ≤ t⁻¹ * |s - t| := mul_le_mul_of_nonneg_left (le_abs_self _) (inv_nonneg.mpr ht.le)
    _ ≤ c⁻¹ * |s - t| := mul_le_mul_of_nonneg_right ((inv_le_inv₀ ht hc).2 hct) (abs_nonneg _)
  refine abs_le.mpr ⟨?_, bound hx' hy' hy⟩
  have h := bound hy' hx' hx
  rw [abs_sub_comm y x] at h
  linarith only [h]

section MatrixLog

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private theorem sum_sq_eq_trace (M : Matrix ι ι ℝ) :
    (∑ i, ∑ j, M i j ^ 2) = (M * Mᵀ).trace := by
  simp [Matrix.trace, Matrix.mul_apply, pow_two]

private theorem sum_sq_orthogonal (U V M : Matrix ι ι ℝ)
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) :
    (∑ i, ∑ j, (Uᵀ * M * V) i j ^ 2) = ∑ i, ∑ j, M i j ^ 2 := by
  have hU' : U * Uᵀ = 1 := mul_eq_one_comm.mp hU
  have hV' : V * Vᵀ = 1 := mul_eq_one_comm.mp hV
  rw [sum_sq_eq_trace, sum_sq_eq_trace]
  simp only [transpose_mul, transpose_transpose, ← Matrix.mul_assoc]
  rw [Matrix.mul_assoc (Uᵀ * M) V Vᵀ, hV', mul_one, Matrix.mul_assoc Uᵀ M Mᵀ,
    trace_mul_cycle, hU', one_mul]

private theorem mixed_basis_entry (U V : Matrix ι ι ℝ) (a b : ι → ℝ)
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (i j : ι) :
    (Uᵀ * (U * diagonal a * Uᵀ - V * diagonal b * Vᵀ) * V) i j =
      (a i - b j) * (Uᵀ * V) i j := by
  have left : Uᵀ * (U * diagonal a * Uᵀ) * V = diagonal a * (Uᵀ * V) := by
    simp only [← Matrix.mul_assoc, hU, one_mul]
  have right : Uᵀ * (V * diagonal b * Vᵀ) * V = (Uᵀ * V) * diagonal b := by
    simp only [Matrix.mul_assoc, hV, mul_one]
  rw [mul_sub, sub_mul, left, right, Matrix.sub_apply, diagonal_mul, mul_diagonal]
  ring

theorem MatrixLogLipschitz.proof : MatrixLogLipschitz.Stmt := by
  intro ι _ _ c hc U V a b hU hV hab A D P Q
  change (∑ i, ∑ j, (P - Q) i j ^ 2) ≤ (c⁻¹) ^ 2 * ∑ i, ∑ j, (A - D) i j ^ 2
  rw [← sum_sq_orthogonal U V (P - Q) hU hV, ← sum_sq_orthogonal U V (A - D) hU hV,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  dsimp only [P, Q, A, D]
  rw [mixed_basis_entry U V _ _ hU hV, mixed_basis_entry U V a b hU hV]
  simp only [Function.comp_apply, mul_pow, ← mul_assoc]
  have h := abs_log_sub_le hc (hab i).1 (hab j).2
  have hsq := (sq_le_sq₀ (abs_nonneg _) (by positivity)).2 h
  rw [sq_abs, mul_pow, sq_abs] at hsq
  exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)

end MatrixLog

section MatrixBounds

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem det_lower_bound {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {c : ℝ} (hc : 0 < c)
    (hquad : ∀ x : ι → ℝ, c * (∑ i, x i ^ 2) ≤ ∑ i, x i * (A *ᵥ x) i) :
    c ^ Fintype.card ι ≤ A.det := by
  have heigen (i : ι) : c ≤ hA.eigenvalues i := by
    let v := hA.eigenvectorBasis i
    have hv : (∑ j, v.ofLp j ^ 2) = 1 := by
      simpa only [v, Real.norm_eq_abs, sq_abs, hA.eigenvectorBasis.orthonormal.1 i, one_pow]
        using (EuclideanSpace.norm_sq_eq v).symm
    have h := hquad v.ofLp
    rw [hv, mul_one] at h
    rw [hA.eigenvalues_eq i]
    simpa [v, dotProduct] using h
  rw [hA.det_eq_prod_eigenvalues]
  simpa [RCLike.ofReal_real_eq_id] using
    (Finset.prod_le_prod₀ (s := (Finset.univ : Finset ι)) (f := fun _ => c)
      (g := hA.eigenvalues) (fun _ _ => hc.le) (fun i _ => heigen i))

private theorem inverse_entry_bound {A : Matrix ι ι ℝ} (hdet : 0 < A.det) {c : ℝ}
    (hc : 0 < c) (hquad : ∀ x : ι → ℝ, c * (∑ i, x i ^ 2) ≤ ∑ i, x i * (A *ᵥ x) i)
    (i j : ι) : |A⁻¹ i j| ≤ c⁻¹ := by
  let x : ι → ℝ := fun k => A⁻¹ k j
  have Ax : A *ᵥ x = Pi.single j 1 := by
    change A *ᵥ (A⁻¹).col j = _
    rw [← mulVec_single_one, mulVec_mulVec, mul_nonsing_inv A hdet.ne'.isUnit, one_mulVec]
  have hx : c * (∑ k, x k ^ 2) ≤ x j := by
    simpa [Ax, Pi.single_apply, mul_ite] using hquad x
  have hcoord (k : ι) : c * x k ^ 2 ≤ x j :=
    (mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun k _ => sq_nonneg (x k)) (Finset.mem_univ k)) hc.le).trans hx
  have hj : c * x j ≤ 1 := by
    by_contra! h
    have hp : 0 < x j := pos_of_mul_pos_right (zero_lt_one.trans h) hc.le
    have hh := mul_lt_mul_of_pos_right h hp
    nlinarith only [hh, hcoord j]
  have hi : (c * |x i|) ^ 2 ≤ 1 ^ 2 := calc
    _ = c * (c * x i ^ 2) := by rw [mul_pow, sq_abs]; ring
    _ ≤ c * x j := mul_le_mul_of_nonneg_left (hcoord i) hc.le
    _ ≤ 1 ^ 2 := by simpa using hj
  have h := (sq_le_sq₀ (mul_nonneg hc.le (abs_nonneg _)) zero_le_one).mp hi
  change |x i| ≤ c⁻¹
  rw [← one_div]
  exact (le_div_iff₀ hc).2 (by rwa [mul_comm])

private theorem abs_prod_sub_le {α : Type*} (s : Finset α) (f g : α → ℝ) {M ε : ℝ}
    (hM : 1 ≤ M) (hε : 0 ≤ ε) (hf : ∀ i, |f i| ≤ M) (hg : ∀ i, |g i| ≤ M)
    (hfg : ∀ i, |f i - g i| ≤ ε) :
    |(∏ i ∈ s, f i) - (∏ i ∈ s, g i)| ≤ (s.card : ℝ) * M ^ s.card * ε := by
  classical
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfprod : |∏ i ∈ s, f i| ≤ M ^ s.card := by
      rw [Finset.abs_prod]
      simpa using Finset.prod_le_prod₀ (s := s) (fun i _ => abs_nonneg (f i)) (fun i _ => hf i)
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    push_cast
    rw [pow_succ]
    calc
      _ = |(f a - g a) * (∏ i ∈ s, f i) + g a * ((∏ i ∈ s, f i) - ∏ i ∈ s, g i)| := by
        congr 1
        ring
      _ ≤ |(f a - g a) * (∏ i ∈ s, f i)| + |g a * ((∏ i ∈ s, f i) - ∏ i ∈ s, g i)| :=
        abs_add_le _ _
      _ ≤ ε * M ^ s.card + M * ((s.card : ℝ) * M ^ s.card * ε) := by
        rw [abs_mul, abs_mul]
        exact add_le_add (mul_le_mul (hfg a) hfprod (abs_nonneg _) hε)
          (mul_le_mul (hg a) ih (abs_nonneg _) hM0)
      _ ≤ ε * (M ^ s.card * M) + M * ((s.card : ℝ) * M ^ s.card * ε) := by
        exact add_le_add_left
          (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (pow_nonneg hM0 _) hM) hε) _
      _ = _ := by ring

private theorem det_sub_bound (A D : Matrix ι ι ℝ) {M ε : ℝ} (hM : 1 ≤ M) (hε : 0 ≤ ε)
    (hA : ∀ i j, |A i j| ≤ M) (hD : ∀ i j, |D i j| ≤ M)
    (hAD : ∀ i j, |A i j - D i j| ≤ ε) :
    |A.det - D.det| ≤
      (Fintype.card (Equiv.Perm ι) * ((Fintype.card ι : ℝ) * M ^ Fintype.card ι)) * ε := by
  rw [det_apply', det_apply', ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : Equiv.Perm ι, (Fintype.card ι : ℝ) * M ^ Fintype.card ι * ε := by
      refine Finset.sum_le_sum fun σ _ => ?_
      simp only [← mul_sub, abs_mul, abs_unit_intCast, one_mul]
      simpa only [Finset.card_univ] using abs_prod_sub_le Finset.univ
        (fun i => A (σ i) i) (fun i => D (σ i) i) hM hε
        (fun i => hA (σ i) i) (fun i => hD (σ i) i) (fun i => hAD (σ i) i)
    _ = _ := by simp [nsmul_eq_mul, mul_assoc]

omit [DecidableEq ι] in
private theorem mul_entry_bound (X Y : Matrix ι ι ℝ) {R S : ℝ} (hR : 0 ≤ R)
    (hX : ∀ i j, |X i j| ≤ R) (hY : ∀ i j, |Y i j| ≤ S) (i j : ι) :
    |(X * Y) i j| ≤ (Fintype.card ι : ℝ) * (R * S) := by
  rw [Matrix.mul_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : ι, R * S := by
      refine Finset.sum_le_sum fun k _ => ?_
      rw [abs_mul]
      exact mul_le_mul (hX i k) (hY k j) (abs_nonneg _) hR
    _ = _ := by simp [nsmul_eq_mul]

private theorem inverse_sub_bound {A D : Matrix ι ι ℝ} (hA : 0 < A.det) (hD : 0 < D.det)
    {c ε : ℝ} (hc : 0 < c) (hε : 0 ≤ ε) (hAD : ∀ i j, |A i j - D i j| ≤ ε)
    (hAi : ∀ i j, |A⁻¹ i j| ≤ c⁻¹) (hDi : ∀ i j, |D⁻¹ i j| ≤ c⁻¹) (i j : ι) :
    |A⁻¹ i j - D⁻¹ i j| ≤ ((Fintype.card ι : ℝ) ^ 2 * (c⁻¹) ^ 2) * ε := by
  have hdiff : A⁻¹ - D⁻¹ = A⁻¹ * (D - A) * D⁻¹ := by
    rw [mul_sub, sub_mul, Matrix.mul_assoc A⁻¹ D D⁻¹, mul_nonsing_inv D hD.ne'.isUnit,
      mul_one, nonsing_inv_mul A hA.ne'.isUnit, one_mul]
  have hDA (i j : ι) : |(D - A) i j| ≤ ε := by
    simpa only [Matrix.sub_apply, abs_sub_comm] using hAD i j
  have hleft := mul_entry_bound A⁻¹ (D - A) (inv_nonneg.mpr hc.le) hAi hDA
  have h := mul_entry_bound (A⁻¹ * (D - A)) D⁻¹ (by positivity) hleft hDi i j
  change |(A⁻¹ - D⁻¹) i j| ≤ _
  rw [hdiff]
  exact h.trans_eq (by ring)

private theorem abs_inv_sqrt_sub_le {c x y : ℝ} (hc : 0 < c) (hx : c ≤ x) (hy : c ≤ y) :
    |(Real.sqrt x)⁻¹ - (Real.sqrt y)⁻¹| ≤ ((Real.sqrt c) ^ 3)⁻¹ * |x - y| := by
  let s := Real.sqrt x
  let t := Real.sqrt y
  let d := s * t * (s + t)
  have hs : Real.sqrt c ≤ s := Real.sqrt_le_sqrt hx
  have ht : Real.sqrt c ≤ t := Real.sqrt_le_sqrt hy
  have hc' := Real.sqrt_pos.2 hc
  have hs' := hc'.trans_le hs
  have ht' := hc'.trans_le ht
  have hd' : 0 < d := mul_pos (mul_pos hs' ht') (add_pos hs' ht')
  have hd : (Real.sqrt c) ^ 3 ≤ d := calc
    _ = Real.sqrt c * Real.sqrt c * Real.sqrt c := by ring
    _ ≤ s * t * (s + t) := by
      exact mul_le_mul (mul_le_mul hs ht hc'.le hs'.le)
        (hs.trans (le_add_of_nonneg_right ht'.le)) hc'.le (mul_nonneg hs'.le ht'.le)
  have hdiff : s⁻¹ - t⁻¹ = (y - x) / d := by
    apply (eq_div_iff hd'.ne').2
    have hs_sq : s ^ 2 = x := Real.sq_sqrt (hc.le.trans hx)
    have ht_sq : t ^ 2 = y := Real.sq_sqrt (hc.le.trans hy)
    rw [← hs_sq, ← ht_sq]
    dsimp only [d]
    field_simp [hs'.ne', ht'.ne']
    ring
  change |s⁻¹ - t⁻¹| ≤ _
  rw [hdiff, abs_div, abs_of_pos hd', div_eq_inv_mul, abs_sub_comm y x]
  exact mul_le_mul_of_nonneg_right ((inv_le_inv₀ hd' (pow_pos hc' _)).2 hd) (abs_nonneg _)

theorem MatrixLipschitz.proof : MatrixLipschitz.Stmt := by
  intro ι _ _ c B hc _
  let n := Fintype.card ι
  let M := max 1 B
  let δ := c ^ n
  let inverseBound := (n : ℝ) ^ 2 * (c⁻¹) ^ 2
  let detBound := (Fintype.card (Equiv.Perm ι) : ℝ) * ((n : ℝ) * M ^ n)
  let logBound := δ⁻¹ * detBound
  let invSqrtBound := ((Real.sqrt δ) ^ 3)⁻¹ * detBound
  let C := 1 + inverseBound + detBound + logBound + invSqrtBound
  have hδ : 0 < δ := pow_pos hc n
  have hM : 1 ≤ M := le_max_left _ _
  have hI : 0 ≤ inverseBound := by dsimp only [inverseBound]; positivity
  have hK : 0 ≤ detBound := by
    have : 0 ≤ M := zero_le_one.trans hM
    dsimp only [detBound]
    positivity
  have hL : 0 ≤ logBound := mul_nonneg (inv_nonneg.mpr hδ.le) hK
  have hS : 0 ≤ invSqrtBound := by dsimp only [invSqrtBound]; positivity
  refine ⟨C, by dsimp only [C]; linarith only [hI, hK, hL, hS], ?_⟩
  intro A D hA hD hAquad hDquad hB
  have hAdet : δ ≤ A.det := det_lower_bound hA hc hAquad
  have hDdet : δ ≤ D.det := det_lower_bound hD hc hDquad
  have hAp := hδ.trans_le hAdet
  have hDp := hδ.trans_le hDdet
  refine ⟨hAp, hDp, ?_⟩
  intro ε hε hAD
  have hdet : |A.det - D.det| ≤ detBound * ε :=
    det_sub_bound A D hM hε (fun i j => (hB i j).1.trans (le_max_right _ _))
      (fun i j => (hB i j).2.trans (le_max_right _ _)) hAD
  have widen {b : ℝ} (hb : b ≤ C) : b * ε ≤ C * ε := mul_le_mul_of_nonneg_right hb hε
  have hdetBound : detBound ≤ C := by dsimp only [C]; linarith only [hI, hL, hS]
  refine ⟨?_, hdet.trans (widen hdetBound), ?_, ?_⟩
  · intro i j
    have hi : |A⁻¹ i j - D⁻¹ i j| ≤ inverseBound * ε :=
      inverse_sub_bound hAp hDp hc hε hAD (inverse_entry_bound hAp hc hAquad)
        (inverse_entry_bound hDp hc hDquad) i j
    exact hi.trans (widen (by dsimp only [C]; linarith only [hK, hL, hS]))
  · calc
      _ ≤ δ⁻¹ * |A.det - D.det| := abs_log_sub_le hδ hAdet hDdet
      _ ≤ δ⁻¹ * (detBound * ε) := mul_le_mul_of_nonneg_left hdet (inv_nonneg.mpr hδ.le)
      _ = logBound * ε := (mul_assoc _ _ _).symm
      _ ≤ C * ε := widen (by dsimp only [C]; linarith only [hI, hK, hS])
  · calc
      _ ≤ ((Real.sqrt δ) ^ 3)⁻¹ * |A.det - D.det| := abs_inv_sqrt_sub_le hδ hAdet hDdet
      _ ≤ ((Real.sqrt δ) ^ 3)⁻¹ * (detBound * ε) := mul_le_mul_of_nonneg_left hdet (by positivity)
      _ = invSqrtBound * ε := (mul_assoc _ _ _).symm
      _ ≤ C * ε := widen (by dsimp only [C]; linarith only [hI, hK, hL])

end MatrixBounds

end SigmaModel.Bg
