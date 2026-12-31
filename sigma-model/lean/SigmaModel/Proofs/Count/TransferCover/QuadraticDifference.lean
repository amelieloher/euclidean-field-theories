module

public import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! Absolute summation of differences of quadratic coefficients (L7023–L7027). -/

public section

namespace SigmaModel

/-- The absolute sum of differences of two product families is controlled by
the absolute difference of the factors. -/
theorem tsum_norm_mul_sub_mul_le {ι : Type} (f g : ι → ℝ)
    (hf : Summable fun i => ‖f i‖) (hg : Summable fun i => ‖g i‖) :
    let d := fun i => ‖f i - g i‖
    Summable (fun p : ι × ι => ‖f p.1 * f p.2 - g p.1 * g p.2‖) ∧
      (∑' p : ι × ι, ‖f p.1 * f p.2 - g p.1 * g p.2‖) ≤
        (∑' i, d i) * ((∑' i, ‖f i‖) + (∑' i, ‖g i‖)) := by
  intro d
  have hd : Summable d := (hf.add hg).of_nonneg_of_le
    (fun _ => norm_nonneg _) (fun i => norm_sub_le _ _)
  let F := fun p : ι × ι => d p.1 * ‖f p.2‖
  let G := fun p : ι × ι => ‖g p.1‖ * d p.2
  have hF : Summable F := hd.mul_of_nonneg hf (fun _ => norm_nonneg _)
    (fun _ => norm_nonneg _)
  have hG : Summable G := hg.mul_of_nonneg hd (fun _ => norm_nonneg _)
    (fun _ => norm_nonneg _)
  have he (p : ι × ι) : ‖f p.1 * f p.2 - g p.1 * g p.2‖ ≤ F p + G p := by
    have hh : f p.1 * f p.2 - g p.1 * g p.2 =
        (f p.1 - g p.1) * f p.2 + g p.1 * (f p.2 - g p.2) := by ring
    rw [hh]
    simpa [F, G, d, norm_mul] using
      (norm_add_le ((f p.1 - g p.1) * f p.2) (g p.1 * (f p.2 - g p.2)))
  have h := (hF.add hG).of_nonneg_of_le (fun p => norm_nonneg _) he
  refine ⟨h, (h.tsum_le_tsum he (hF.add hG)).trans_eq ?_⟩
  rw [hF.tsum_add hG, hF.tsum_prod, hG.tsum_prod]
  simp only [F, G, hf.tsum_mul_left, hg.tsum_mul_right, hd.tsum_mul_left, hd.tsum_mul_right]
  ring

/-- A common bound on nonnegative row sums bounds the sum against a
summable nonnegative row weight. -/
theorem tsum_weighted_rows_le {ι κ : Type} (w : ι → ℝ) (a : ι → κ → ℝ)
    (hw : Summable w) (hw0 : ∀ i, 0 ≤ w i) (ha0 : ∀ i j, 0 ≤ a i j)
    (ha : ∀ i, Summable (a i)) (B : ℝ) (hB : 0 ≤ B)
    (hb : ∀ i, (∑' j, a i j) ≤ B) :
    (Summable fun p : ι × κ => w p.1 * a p.1 p.2) ∧
      (∑' p : ι × κ, w p.1 * a p.1 p.2) ≤ (∑' i, w i) * B := by
  classical
  let f : ι × κ → ℝ := fun p => w p.1 * a p.1 p.2
  have hf0 (p : ι × κ) : 0 ≤ f p := mul_nonneg (hw0 p.1) (ha0 p.1 p.2)
  have hfin (S : Finset (ι × κ)) : ∑ p ∈ S, f p ≤ (∑' i, w i) * B := by
    let I := S.image Prod.fst
    let J := S.image Prod.snd
    have hsub : S ⊆ I ×ˢ J := fun p hp =>
      Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩
    calc
      _ ≤ ∑ p ∈ I ×ˢ J, f p :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => hf0 p)
      _ = ∑ i ∈ I, w i * ∑ j ∈ J, a i j := by
        rw [Finset.sum_product]
        simp only [f, Finset.mul_sum]
      _ ≤ ∑ i ∈ I, w i * B := by
        apply Finset.sum_le_sum
        intro i _
        exact mul_le_mul_of_nonneg_left (((ha i).sum_le_tsum J
          (fun j _ => ha0 i j)).trans (hb i)) (hw0 i)
      _ ≤ _ := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (hw.sum_le_tsum I (fun i _ => hw0 i)) hB
  exact ⟨summable_of_sum_le hf0 hfin, Real.tsum_le_of_sum_le hf0 hfin⟩

end SigmaModel
