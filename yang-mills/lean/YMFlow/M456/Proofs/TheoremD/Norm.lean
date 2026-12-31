module

public import YMFlow.M456.Statements.Typical
public import YMFlow.M456.Proofs.TheoremD.Mat
public import YMFlow.M456.Proofs.TheoremD.Hess
public import YMFlow.M456.Proofs.TheoremD.Kern
public import YMFlow.M456.Proofs.TheoremD.Plaq
import YMFlow.Lib.Misc.XR3

/-!
# Theorem D: the norm outside the events (13:72-74)

Schur's test for the restricted matrix `[ā_m⁻¹ cgm_m(U) - K_m[U]]_Y`, and the bound of its rows by
Lemma 13.1, the entries of `Hess (H_m - S_m)` and the rows of `K_m`.
-/

public section

noncomputable section

namespace YMFlow.M456.Proofs.TheoremD

open YMFlow

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-- The matrix in (t.typical): `[ā⁻¹ cgm_m(U) - K_m[U]]` on the links in `S`. -/
@[expose] def typMat (F : Flow K) (m : ℕ) (hm : F.Def m) (S : Set (Link (Torus (F.side m))))
    (U : Field (Torus (F.side m)) (SU N)) : Matrix (LinkIdx (F.side m) N) (LinkIdx (F.side m) N) ℝ :=
  restrictLinks S ((F.abar m hm)⁻¹ • formMat (F.cgm m hm U) - F.Ktransported m U)

/-- Rows of the entries of a matrix by the norms of its blocks. -/
theorem sum_abs_le_blocks {L : ℕ+} (M : Matrix (LinkIdx L N) (LinkIdx L N) ℝ) (i : LinkIdx L N) :
    ∑ j, |M i j| ≤ Fintype.card (LieIdx N) * ∑ f, matOpNorm (M456.blockOf M i.1 f) := by
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_le_sum fun f _ => ?_
  refine (Finset.sum_le_card_nsmul _ _ (matOpNorm (M456.blockOf M i.1 f)) fun b _ => ?_).trans
    (by rw [nsmul_eq_mul, Finset.card_univ])
  exact abs_entry_le_matOpNorm (M456.blockOf M i.1 f) i.2 b

theorem typMat_symm (F : Flow K) (m : ℕ) (hm : F.Def m) (S : Set (Link (Torus (F.side m))))
    (U : Field (Torus (F.side m)) (SU N)) (hS : (Kseq K.params m).IsSymm) (hT : (Kseq K.params m).TransInv)
    (hcgm : F.cgm m hm U = vHess (F.energyAt m hm) U) (i j : LinkIdx (F.side m) N) :
    typMat F m hm S U i j = typMat F m hm S U j i := by
  have h1 := formMat_energy_symm F m hm U i j
  have h2 : F.Ktransported m U i j = F.Ktransported m U j i := transportedKern_symm hS hT U i j
  unfold typMat restrictLinks
  simp only [Matrix.sub_apply, Matrix.smul_apply, hcgm, h1, h2]
  by_cases h : i.1 ∈ S ∧ j.1 ∈ S
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg fun h' => h h'.symm]

theorem continuous_matOpNorm_typMat (F : Flow K) (m : ℕ) (hm : F.Def m)
    (S : Set (Link (Torus (F.side m)))) (hcgm : ∀ U, F.cgm m hm U = vHess (F.energyAt m hm) U) :
    Continuous fun U => matOpNorm (typMat F m hm S U) := by
  refine Lib.Misc.continuous_matOpNorm.comp (continuous_pi fun i => continuous_pi fun j => ?_)
  unfold typMat restrictLinks
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hcgm]
  split_ifs
  · exact (continuous_const.mul (continuous_formMat_energy F m hm i j)).sub (continuous_transportedKern _ i j)
  · exact continuous_const

open Classical in
/-- The rows of `[ā⁻¹ cgm_m(U) - K_m[U]]_Y` (13:72-74). -/
theorem row_le (F : Flow K) (m : ℕ) (hm : F.Def m) (U : Field (Torus (F.side m)) (SU N))
    {S : Set (Link (Torus (F.side m)))} {s0 v R C0 X : ℝ}
    (hgap : IsCk 6 (SmoothEnergy.gap F m hm) Finset.univ)
    (hcgm : F.cgm m hm U = vHess (F.energyAt m hm) U) (ha : 0 < F.abar m hm)
    (hab : |F.abar m hm - F.βs m| ≤ C0) (hR : YMFlow.Lib.Misc.RowB (Kseq K.params m) R) (hs0 : 0 ≤ s0)
    (hv : ((Finset.univ.filter fun i : LinkIdx (F.side m) N => i.1 ∈ S).card : ℝ) ≤ v)
    (hG : ∀ i j : LinkIdx (F.side m) N, i.1 ∈ S → j.1 ∈ S →
      |secondD (SmoothEnergy.gap F m hm) U i j| ≤ s0)
    (i : LinkIdx (F.side m) N) (hi : i.1 ∈ S)
    (hX : ∑ f, matOpNorm (M456.blockOf (formMat (vHess (F.S m hm) U) - F.βs m • F.Ktransported m U)
      i.1 f) ≤ X) :
    ∑ j, |typMat F m hm S U i j| ≤
      (F.abar m hm)⁻¹ * (Fintype.card (LieIdx N) * X + v * s0 + C0 * (Fintype.card (LieIdx N) * R)) := by
  set a := F.abar m hm with ha'
  set M1 := formMat (vHess (F.S m hm) U) - F.βs m • F.Ktransported m U with hM1
  have h1 : ∀ j, |typMat F m hm S U i j| ≤ a⁻¹ * (|M1 i j| + (if j.1 ∈ S then s0 else 0) +
      C0 * |F.Ktransported m U i j|) := by
    intro j
    by_cases hj : j.1 ∈ S
    · have e : typMat F m hm S U i j = a⁻¹ * (M1 i j + secondD (SmoothEnergy.gap F m hm) U i j +
          (F.βs m - a) * F.Ktransported m U i j) := by
        unfold typMat restrictLinks
        rw [if_pos ⟨hi, hj⟩, hM1]
        simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hcgm,
          formMat_energy F m hm hgap U i j, ← ha']
        field_simp
        ring
      rw [e, abs_mul, abs_of_pos (inv_pos.2 ha), if_pos hj]
      refine mul_le_mul_of_nonneg_left ?_ (inv_pos.2 ha).le
      refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
        (add_le_add le_rfl (hG i j hi hj))) ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (by rwa [abs_sub_comm]) (abs_nonneg _)
    · have e : typMat F m hm S U i j = 0 := by
        unfold typMat restrictLinks
        rw [if_neg fun h => hj h.2]
      have hC0 : 0 ≤ C0 := (abs_nonneg _).trans hab
      rw [e, abs_zero, if_neg hj]
      positivity
  refine (Finset.sum_le_sum fun j _ => h1 j).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (add_le_add (add_le_add ?_ ?_) ?_) (inv_pos.2 ha).le
  · exact (sum_abs_le_blocks M1 i).trans (mul_le_mul_of_nonneg_left hX (Nat.cast_nonneg _))
  · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hv hs0
  · exact mul_le_mul_of_nonneg_left (sum_abs_transportedKern_le hR U i) ((abs_nonneg _).trans hab)

/-- Schur's test for the restricted matrix (13:74): by symmetry the rows suffice. -/
theorem matOpNorm_typMat_le (F : Flow K) (m : ℕ) (hm : F.Def m) (S : Set (Link (Torus (F.side m))))
    (U : Field (Torus (F.side m)) (SU N)) (hS : (Kseq K.params m).IsSymm) (hT : (Kseq K.params m).TransInv)
    (hcgm : F.cgm m hm U = vHess (F.energyAt m hm) U) {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ i : LinkIdx (F.side m) N, i.1 ∈ S → ∑ j, |typMat F m hm S U i j| ≤ R) :
    matOpNorm (typMat F m hm S U) ≤ R := by
  have hrow : ∀ i, ∑ j, |typMat F m hm S U i j| ≤ R := by
    intro i
    by_cases hi : i.1 ∈ S
    · exact h i hi
    · refine le_trans (le_of_eq (Finset.sum_eq_zero fun j _ => ?_)) hR
      unfold typMat restrictLinks
      rw [if_neg fun h => hi h.1, abs_zero]
  refine matOpNorm_le_of_sums hR hrow fun j => ?_
  simp_rw [typMat_symm F m hm S U hS hT hcgm _ j]
  exact hrow j

end YMFlow.M456.Proofs.TheoremD
