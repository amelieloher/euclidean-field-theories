module

public import SigmaModel.Proofs.Exp.TorusWeights.MarkedState

/-! Normalization and chart cutoff products for the compulsory factor (L1499–L1505, L2112). -/

public section

open scoped Matrix Classical

namespace SigmaModel.TorusWeightsProof

open Bg.Polymer

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G']
variable {X : StepOn 𝕜 n G G'} {Y : StepOn 𝕜 n Lattice Lattice}
    {C : Finset (StepLabel Lattice Lattice)} {w₀ w : ℝ}
    {V : Config G' n} {q : Config Lattice n} {q' : Config G n}
    {A₀ : Lattice → Option Lattice} {A : G' → Option Lattice}
    (h : MatchedState (X := X) (Y := Y) (C := C) (w₀ := w₀) (w := w) V q q' A₀ A)

local notation "f" => projLabel X.T X.T'
local notation "P" => supportUnion Y.supp C
local notation "P'" => supportUnion X.supp (C.image f)
local notation "m" => StepOn.patternOf C
local notation "m'" => StepOn.patternOf (C.image f)
local notation "V₀" V => (fun o => V (X.T'.proj o))

include h

theorem MatchedState.fixed_card_eq : (X.fixed P' m').card = (Y.fixed P m).card := by
  simpa using (Fintype.card_congr h.region.fixedEquiv).symm

/-- Loss of reference diagonals at the fixed sites is identical. -/
theorem MatchedState.fixed_log_eq :
    (∑ x ∈ X.fixed P' m', X.nuFree n (X.T.lift x)) =
      ∑ x ∈ Y.fixed P m, Y.nuFree n (Y.T.lift x) := by
  rw [← Finset.sum_attach (X.fixed P' m'), ← Finset.sum_attach (Y.fixed P m)]
  symm
  apply Fintype.sum_equiv h.region.fixedEquiv
  intro x
  have hl (a : Lattice) : Y.T.lift a = a := by rw [h.region.folded.plane.1]; rfl
  change Y.nuFree n (Y.T.lift x) = X.nuFree n (X.T.lift (X.T.proj x))
  rw [hl]
  exact (h.region.nuFree_eq h.integration.toKernelData.toPrecisionData x).symm

/-- The changed-window diagonal correction on the free sites is identical. -/
theorem MatchedState.free_log_eq :
    (∑ x ∈ X.free P' m', X.within m' 4 (X.T.sitePlace x)
      (X.nu P' m' x - X.nuFree n (X.T.lift x))) =
      ∑ x ∈ Y.free P m, Y.within m 4 (Y.T.sitePlace x)
        (Y.nu P m x - Y.nuFree n (Y.T.lift x)) := by
  rw [← Finset.sum_attach (X.free P' m'), ← Finset.sum_attach (Y.free P m)]
  symm
  apply Fintype.sum_equiv h.region.freeEquiv
  intro x
  have hx := x.property
  simp only [StepOn.free, Finset.mem_filter] at hx
  symm
  unfold StepOn.within
  apply if_congr (h.region.near_site hx.1 (by norm_num)) ?_ rfl
  have hl (a : Lattice) : Y.T.lift a = a := by rw [h.region.folded.plane.1]; rfl
  rw [hl]
  exact congrArg₂ (· - ·) (h.region.nu_eq h.integration.toKernelData.toPrecisionData x)
    (h.region.nuFree_eq h.integration.toKernelData.toPrecisionData x)

theorem MatchedState.first_cutoff_eq :
    (∏ x ∈ (X.free P' m').filter (fun x => X.Near m' 14 (X.T.sitePlace x)),
      X.cutA (X.turnSq V q' x) * (inner ℝ (X.parent V x : Amb n) (q' x))⁻¹) =
    ∏ x ∈ (Y.free P m).filter (fun x => Y.Near m 14 (Y.T.sitePlace x)),
      Y.cutA (Y.turnSq (V₀ V) q x) * (inner ℝ (Y.parent (V₀ V) x : Amb n) (q x))⁻¹ := by
  simp only [Finset.prod_filter]
  rw [← Finset.prod_attach (X.free P' m'), ← Finset.prod_attach (Y.free P m)]
  symm
  apply Fintype.prod_equiv h.region.freeEquiv
  intro x
  have hx := x.property
  simp only [StepOn.free, Finset.mem_filter] at hx
  have ht : X.Near m' 14 (X.T.sitePlace (h.region.freeEquiv x)) ↔
      Y.Near m 14 (Y.T.sitePlace x) := h.region.near_site hx.1 (by norm_num)
  by_cases hn : Y.Near m 14 (Y.T.sitePlace x)
  · rw [ite_eq_left hn, ite_eq_left (ht.mpr hn)]
    change Y.cutA (Y.turnSq (V₀ V) q x) * (inner ℝ (Y.parent (V₀ V) x : Amb n) (q x))⁻¹ =
      X.cutA (X.turnSq V q' (X.T.proj x)) *
        (inner ℝ (X.parent V (X.T.proj x) : Amb n) (q' (X.T.proj x)))⁻¹
    rw [h.region.turnSq_eq h.spin.toSpinAgreement V hx.1, h.region.cutA_eq,
      h.region.parent_eq V x, h.spin.sites x hx.1]
  · rw [ite_eq_right hn, ite_eq_right (mt ht.mp hn)]

theorem MatchedState.second_cutoff_eq :
    (∏ x ∈ (X.free P' m').filter (fun x => X.Near m' 20 (X.T.sitePlace x)),
      X.cutB (X.turnSq V q' x)) =
    ∏ x ∈ (Y.free P m).filter (fun x => Y.Near m 20 (Y.T.sitePlace x)),
      Y.cutB (Y.turnSq (V₀ V) q x) := by
  simp only [Finset.prod_filter]
  rw [← Finset.prod_attach (X.free P' m'), ← Finset.prod_attach (Y.free P m)]
  symm
  apply Fintype.prod_equiv h.region.freeEquiv
  intro x
  have hx := x.property
  simp only [StepOn.free, Finset.mem_filter] at hx
  have ht : X.Near m' 20 (X.T.sitePlace (h.region.freeEquiv x)) ↔
      Y.Near m 20 (Y.T.sitePlace x) := h.region.near_site hx.1 (by norm_num)
  by_cases hn : Y.Near m 20 (Y.T.sitePlace x)
  · rw [ite_eq_left hn, ite_eq_left (ht.mpr hn)]
    change Y.cutB (Y.turnSq (V₀ V) q x) = X.cutB (X.turnSq V q' (X.T.proj x))
    rw [h.region.turnSq_eq h.spin.toSpinAgreement V hx.1, h.region.cutB_eq]
  · rw [ite_eq_right hn, ite_eq_right (mt ht.mp hn)]

end SigmaModel.TorusWeightsProof
