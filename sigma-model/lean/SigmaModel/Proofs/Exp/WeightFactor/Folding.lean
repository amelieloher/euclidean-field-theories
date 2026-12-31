module

public import SigmaModel.Proofs.Tools.Kernels.Folding

/-! # Perturbation of truncated and folded kernels (L7073–L7078) -/

public section

namespace SigmaModel.WeightFactor

/-- A weighted row bound implies the corresponding absolute row bound. -/
theorem absolute_row {I J : Type*} {d : I → J → ℝ} {K : I → J → ℝ} {a B C : ℝ}
    (ha : 0 ≤ a) (hd : ∀ i j, 0 ≤ d i j) (h : KernelLe d a K B C) (i : I) :
    Summable (fun j => |K i j|) ∧ (∑' j, |K i j|) ≤ B := by
  have hle (j : J) : |K i j| ≤ Real.exp (a * d i j) * ‖K i j‖ := by
    rw [Real.norm_eq_abs]
    exact le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_exp (mul_nonneg ha (hd i j)))
  have hs := (h.1 i).1.of_nonneg_of_le (fun j => abs_nonneg _) hle
  exact ⟨hs, (hs.tsum_le_tsum hle (h.1 i).1).trans (h.1 i).2⟩

/-- In a common truncation, folding contracts the absolute row distance. -/
theorem fold_cut_difference {I J I' J' : Type*}
    (lift : I' → I) (proj : J → J') (K L : I → J → ℝ)
    (keep : I → J → Prop) [DecidableRel keep] (i : I') {t : ℝ}
    (hK : Summable fun j => |K (lift i) j|)
    (hL : Summable fun j => |L (lift i) j|)
    (ht : (∑' j, |K (lift i) j - L (lift i) j|) ≤ t) :
    let cut (A : I → J → ℝ) := fun x y => if keep x y then A x y else 0
    let A := foldKernel lift proj (cut K)
    let B := foldKernel lift proj (cut L)
    Summable (fun y => |A i y - B i y|) ∧ (∑' y, |A i y - B i y|) ≤ t := by
  intro cut A B
  have hcut (f : I → J → ℝ) (hf : Summable fun j => |f (lift i) j|) :
      Summable fun j => |cut f (lift i) j| := by
    refine hf.of_nonneg_of_le (fun _ => abs_nonneg _) fun j => ?_
    dsimp [cut]
    split <;> simp
  let D := fun x y => K x y - L x y
  have hd : Summable (fun j => |D (lift i) j|) :=
    (hK.add hL).of_nonneg_of_le (fun _ => abs_nonneg _) fun j => abs_sub _ _
  have hle (j : J) : |cut D (lift i) j| ≤ |D (lift i) j| := by
    dsimp [cut]
    split <;> simp
  have hnorm : Summable (fun j => ‖cut D (lift i) j‖) ∧
      (∑' j, ‖cut D (lift i) j‖) ≤ t := by
    simp only [Real.norm_eq_abs]
    exact ⟨hcut D hd, ((hcut D hd).tsum_le_tsum hle hd).trans ht⟩
  have he (y : J') : A i y - B i y = foldKernel lift proj (cut D) i y := by
    unfold A B foldKernel
    have ha := ((hcut K hK).subtype (fun j => proj j = y)).of_norm_bounded
      fun j => (Real.norm_eq_abs _).le
    have hb := ((hcut L hL).subtype (fun j => proj j = y)).of_norm_bounded
      fun j => (Real.norm_eq_abs _).le
    rw [← ha.tsum_sub hb]
    apply tsum_congr
    intro j
    dsimp [cut, D]
    split <;> simp
  simp_rw [he]
  simpa only [Real.norm_eq_abs] using Tools.fold_abs_row_bound lift proj (cut D) i hnorm

end SigmaModel.WeightFactor
