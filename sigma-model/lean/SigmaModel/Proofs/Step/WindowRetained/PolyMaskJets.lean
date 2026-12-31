module

public import SigmaModel.Proofs.Step.WindowRetained.PolynomialPath
public import SigmaModel.Proofs.Step.WindowRetained.AttachmentJets
public import SigmaModel.Proofs.Loc.Score.PolySites

/-! Tail jets of a polynomial's retained graph mask and its local template,
LowWindowRetainedBound, L2028–L2034. -/

public section

namespace SigmaModel.WindowRetained

open Classical LiftFlatScore

variable {𝕜 G G' D : Type} [RCLike 𝕜] [AddCommGroup G] [AddCommGroup G']
  [NormedAddCommGroup D] [NormedSpace ℝ D] {n : ℕ}

/-- The graph mask has a polynomial path estimate in the number of bonds.
Each squared chord reads only its two endpoint spins. -/
theorem graphMask_path_jet : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {𝕜 G G' D : Type} [RCLike 𝕜] [AddCommGroup G] [AddCommGroup G']
      [NormedAddCommGroup D] [NormedSpace ℝ D] {n : ℕ}
      (X : StepOn 𝕜 n G G') (B : Finset G') (V : D → Config G' n)
      (q : D → Config G n) (a : D) (E : Finset (EdgeOf G)) (R t : ℝ),
      1 ≤ R → 0 < t → t ≤ 1 → t ≤ X.u ^ 2 - (X.u / 2) ^ 2 →
      (∀ x ∈ X.T.sites E, LiftFlatScore.JetAt 8 (fun z => (q z x : Amb n)) a R) →
      LiftFlatScore.JetAt 8 (fun z => X.graphMask ⟨B, ∅, V z, q z⟩ E) a
        (((1 + (E.card : ℝ)) * (C * t⁻¹ ^ 8 * R ^ 16)) ^ 8) := by
  obtain ⟨C,hC,hcut⟩ := cutoff_difference_path_jet
  refine ⟨C,hC,?_⟩
  intro 𝕜 G G' D _ _ _ _ _ n X B V q a E R t hR ht ht₁ hgap hq
  let S := C * t⁻¹ ^ 8 * R ^ 16
  have hS : 1 ≤ S :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ ((one_le_inv₀ ht).mpr ht₁)))
      (one_le_pow₀ hR)
  have he (e : EdgeOf G) (he : e ∈ E) :
      LiftFlatScore.JetAt 8 (fun z => Bg.descendingCutoff ((X.u / 2) ^ 2)
        (X.u ^ 2) (‖X.T.diff (q z) e‖ ^ 2)) a S ∧
        ‖Bg.descendingCutoff ((X.u / 2) ^ 2) (X.u ^ 2) (‖X.T.diff (q a) e‖ ^ 2)‖ ≤ 1 := by
    have hbase := hq e.1 (Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst he))
    have htip := hq (X.T.tip e)
      (Finset.mem_union_right _ (Finset.mem_image_of_mem X.T.tip he))
    exact hcut (fun z => (q z (X.T.tip e) : Amb n)) (fun z => (q z e.1 : Amb n))
      a R t _ _ hR ht ht₁ hgap htip hbase
  have H := StepTail.cutoff_product_budget E a S hS
    (fun e z => Bg.descendingCutoff ((X.u / 2) ^ 2) (X.u ^ 2)
      (‖X.T.diff (q z) e‖ ^ 2)) he
  simpa [StepOn.graphMask, StepOn.Near, IsNear, S] using H

/-- Agreement on the graph vertices suffices to preserve a polynomial template. -/
theorem template_eq_on_sites {h : ℕ} (sym : Finset (Bool × Bool × Bool))
    (r : Fin h → Site 0 0 × Site 0 0) (o : Site 0 0) (q q' : Config (Site 0 0) n)
    (hq : ∀ y ∈ bondSites (polyGraphOn sym r o), q y = q' y) :
    polyTermOn sym r o q = polyTermOn sym r o q' := by
  have ho := hq o (LocScore.polyAnchor_mem sym r o)
  unfold polyTermOn
  congr 1
  · congr 1
    apply Finset.sum_congr rfl
    intro g hg
    apply Finset.prod_congr rfl
    intro i _
    have hm := LocScore.polyOffsets_mem sym r o hg i
    simp [tangAt, ho, hq _ hm.1, hq _ hm.2]
  · split
    · congr 1
      unfold unitSquare
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      have hm := LocScore.polyUnit_mem sym r o i
      simp [tangAt, ho, hq _ hm.1, hq _ hm.2]
    · rfl

/-- The template path bound only needs the spin jets on the graph's finite read set. -/
theorem template_local_path_jet (q : D → Config (Site 0 0) n) (a : D) (R : ℝ)
    (hR : 1 ≤ R) (sym : Finset (Bool × Bool × Bool)) (o : Site 0 0)
    {h : ℕ} (hh : h ≤ 3) (r : Fin h → Site 0 0 × Site 0 0)
    (hq : ∀ y ∈ bondSites (polyGraphOn sym r o),
      LiftFlatScore.JetAt 8 (fun t => (q t y : Amb n)) a R) :
    LiftFlatScore.JetAt 8 (fun t => polyTermOn sym r o (q t)) a
      (3 ^ 8 * (2 ^ 8 * ((1 + 2 ^ 16) * R ^ 3) ^ 2) ^ 3 *
        (1 + ∑ i, |dispInner (r i).1 (r i).2|)) := by
  let S := bondSites (polyGraphOn sym r o)
  let q' (t : D) (y : Site 0 0) := if y ∈ S then q t y else q a y
  have hq' (y : Site 0 0) : LiftFlatScore.JetAt 8 (fun t => (q' t y : Amb n)) a R := by
    by_cases hy : y ∈ S
    · simpa [q',hy] using hq y hy
    · simp only [q',hy,ite_false]
      exact (LiftFlatScore.JetAt.const 8 (q a y : Amb n) a).mono (by simpa)
  have he : (fun t => polyTermOn sym r o (q t)) =
      fun t => polyTermOn sym r o (q' t) := by
    funext t
    apply template_eq_on_sites
    intro y hy
    simp [q',S,hy]
  rw [he]
  exact template_path_jet q' a R hR sym o hh r hq'

end SigmaModel.WindowRetained
