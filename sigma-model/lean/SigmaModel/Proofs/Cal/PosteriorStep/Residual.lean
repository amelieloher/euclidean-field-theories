module

public import SigmaModel.Proofs.Cal.PosteriorStep.History
public import SigmaModel.Proofs.Cal.ReverseMGF.Facts

/-!
# Covariance of the residual field, for `CalPosteriorStep` (P2:L4691)

Conditioning outside a neighbourhood of the first test makes the second test a constant, and the
conditional mean of the first test hardly depends on the values outside (e.cal.exterior). So the
covariance of the two tests is at most the oscillation of this conditional mean.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.CalPosteriorStep

open Compact Cal CalReverseMGF

/-- A test of the blocks `A` and a test of blocks outside `B` have covariance at most `2δ` under a
field law whose pinned kernel outside the free blocks `B` moves the sites of `A` by at most `δ` in
total variation. -/
theorem abs_residual_cov_le {g : Grid} {n : ℕ} (res : Measure (Config g.X n))
    [IsProbabilityMeasure res] (c : Config g.X n) (σ : ℝ) (hadm : ∀ᵐ q ∂res, Admissible c σ q)
    (B : Finset g.Y) (K : Kernel (Config (fixedSites g B) n) (Config g.X n)) [IsMarkovKernel K]
    (hdis : res.map (fun q => (fixedRead B q, q)) = (res.map (fixedRead B)) ⊗ₘ K)
    (hsupp : ∀ a, AdmissibleAt B c σ a → ∀ᵐ q ∂K a, fixedRead B q = a)
    (A' B' : Finset g.Y) (hB' : ∀ y ∈ B', y ∉ B) {δ : ℝ}
    (htv : ∀ a a', AdmissibleAt B c σ a → AdmissibleAt B c σ a' →
      (Bg.tv ((K a).map fun q => fun x : freeSites g A' => q x.val)
        ((K a').map fun q => fun x : freeSites g A' => q x.val)).toReal ≤ δ)
    (F G : Config g.X n → ℝ) (hF : Measurable F) (hF1 : ∀ q, |F q| ≤ 1) (hG : Measurable G)
    (hG1 : ∀ q, |G q| ≤ 1) (hFl : ∀ q q', (∀ x, g.index x ∈ A' → q x = q' x) → F q = F q')
    (hGl : ∀ q q', (∀ x, g.index x ∈ B' → q x = q' x) → G q = G q') :
    |(∫ q, F q * G q ∂res) - (∫ q, F q ∂res) * ∫ q, G q ∂res| ≤ 2*δ := by
  have hfree : Measurable fun q : Config g.X n => fun x : freeSites g A' => q x.val :=
    Measurable.of_eval fun x : freeSites g A' => measurable_pi_apply x.val
  set G' : Config (fixedSites g B) n → ℝ := fun a => G (glue (fixedSites g B) c a) with hG'
  set H : Config (freeSites g A') n → ℝ := fun u => F (glue (freeSites g A') c u) with hH
  have hGG : ∀ q, G q = G' (fixedRead B q) := fun q => by
    refine hGl _ _ fun x hx => ?_
    have h : x ∈ fixedSites g B := mem_fixedSites.mpr (hB' _ hx)
    rw [glue_of_mem c _ h]
    rfl
  have hFH : ∀ q : Config g.X n, F q = H fun x => q x.val := fun q => by
    refine hFl _ _ fun x hx => ?_
    have h : x ∈ freeSites g A' := by simp [freeSites, hx]
    rw [glue_of_mem c _ h]
  have hHm : Measurable H := hF.comp (measurable_glue _ _)
  have hH1 : ∀ u, |H u| ≤ 1 := fun u => hF1 _
  have hP : ∀ᵐ a ∂res.map (fixedRead B), AdmissibleAt B c σ a := by
    have hm : MeasurableSet {a : Config (fixedSites g B) n | AdmissibleAt B c σ a} := by
      have h : {a : Config (fixedSites g B) n | AdmissibleAt B c σ a} =
          ⋂ x : fixedSites g B, {a | ‖(a x : Amb n) - (c x.val : Amb n)‖ ≤ 2*σ} := by
        ext a
        simp [AdmissibleAt]
      rw [h]
      refine MeasurableSet.iInter fun x => IsClosed.measurableSet
        (isClosed_le ?_ continuous_const)
      fun_prop
    rw [ae_map_iff (measurable_fixedRead B).aemeasurable hm]
    exact hadm.mono fun q hq x => hq x.val
  have key := abs_cov_le_of_disintegration res (fixedRead B) (measurable_fixedRead B) K hdis F hF
    hF1 G' (hG.comp (measurable_glue _ _)) (fun a => hG1 _) (P := AdmissibleAt B c σ) hP hsupp
    (η := 2*δ) fun a a' ha ha' => by
      have hI : ∀ b, ∫ q, F q ∂K b =
          ∫ u, H u ∂(K b).map (fun q => fun x : freeSites g A' => q x.val) := fun b => by
        rw [integral_map hfree.aemeasurable hHm.aestronglyMeasurable]
        exact integral_congr_ae (ae_of_all _ hFH)
      have h1 : ∀ b, IsProbabilityMeasure
          ((K b).map fun q => fun x : freeSites g A' => q x.val) := fun b =>
        (Measure.isProbabilityMeasure_map_iff hfree.aemeasurable).mpr inferInstance
      rw [hI a, hI a']
      exact (abs_integral_sub_le_tv _ _ H hHm hH1).trans
        (mul_le_mul_of_nonneg_left (htv a a' ha ha') zero_le_two)
  simpa only [← hGG] using key

end SigmaModel.CalPosteriorStep
