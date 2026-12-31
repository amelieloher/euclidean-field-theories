module

public import SigmaModel.Proofs.Step.Orbit.ChartSegment
public import SigmaModel.Proofs.Step.Orbit.ChartBudget

/-! A uniform old-term chart budget on a relative-coordinate segment (L1842–L1859). -/

public section

namespace SigmaModel.Orbit

open LiftFlatScore Set

open Classical in
theorem anchored_segment_budget (n r : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {G 𝕜 : Type} [AddCommGroup G] [RCLike 𝕜]
      (T : Periods G) (x : G) (Q : Finset G) (E : Finset (EdgeOf G))
      (f : Config G n → 𝕜) (e : Sph n) (u N : ℝ),
      0 < u → T.IsTermAt r u x Q E f N →
      let I := T.sites E
      let w := fun y => min 1 (u * (1 + (T.graphDist y x : ℝ)) ^ 8)
      ∀ p q : I → Amb n,
      (∀ i : I, ‖w i • tang (e : Amb n) (p i)‖ ≤ 1 / 2) →
      (∀ i : I, ‖w i • tang (e : Amb n) (q i)‖ ≤ 1 / 2) →
      (∀ b, ∀ hb : b ∈ E,
        let i : I := ⟨b.1, Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst hb)⟩
        let i' : I := ⟨T.tip b, Finset.mem_union_right _
          (Finset.mem_image_of_mem T.tip hb)⟩
        ‖w i' • tang (e : Amb n) (p i') - w i • tang (e : Amb n) (p i)‖ ≤ u / 2) →
      (∀ b, ∀ hb : b ∈ E,
        let i : I := ⟨b.1, Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst hb)⟩
        let i' : I := ⟨T.tip b, Finset.mem_union_right _
          (Finset.mem_image_of_mem T.tip hb)⟩
        ‖w i' • tang (e : Amb n) (q i') - w i • tang (e : Amb n) (q i)‖ ≤ u / 2) →
      ∀ z ∈ segment ℝ p q,
        LiftFlatScore.JetAt r (fun z => f (anchoredChart I e w z)) z (C * N) := by
  classical
  obtain ⟨C, hC, h⟩ := anchored_chart_budget n r
  refine ⟨C, hC, ?_⟩
  intro G 𝕜 _ _ T x Q E f e u N hu hf I w p q hp hq hcp hcq z hz
  let a (y : G) := if hy : y ∈ I then w y • tang (e : Amb n) (p ⟨y, hy⟩) else 0
  let b (y : G) := if hy : y ∈ I then w y • tang (e : Amb n) (q ⟨y, hy⟩) else 0
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hz
  have hs' : s = 1 - t := by linarith
  have ht' : t ≤ 1 := by linarith
  have ha (y : G) (hy : y ∈ I) : ‖a y‖ ≤ 1 / 2 ∧ inner ℝ (e : Amb n) (a y) = 0 := by
    dsimp [a]
    rw [dite_eq_left hy]
    exact ⟨hp ⟨y, hy⟩, by simp [tang, inner_smul_right, inner_sub_right]⟩
  have hb (y : G) (hy : y ∈ I) : ‖b y‖ ≤ 1 / 2 ∧ inner ℝ (e : Amb n) (b y) = 0 := by
    dsimp [b]
    rw [dite_eq_left hy]
    exact ⟨hq ⟨y, hy⟩, by simp [tang, inner_smul_right, inner_sub_right]⟩
  have hEq (i : I) :
      w i • tang (e : Amb n) ((s • p + t • q) i) = s • a i + t • b i := by
    change w i • tangL (e : Amb n) (s • p i + t • q i) = _
    rw [map_add, map_smul, map_smul, smul_add, smul_smul, smul_smul]
    simp only [a, b, i.property, dite_eq_left]
    rw [smul_smul, smul_smul, mul_comm s, mul_comm t]
    rfl
  have hzsmall (i : I) : ‖w i • tang (e : Amb n) ((s • p + t • q) i)‖ ≤ 1 / 2 := by
    rw [hEq]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hs,
      abs_of_nonneg ht]
    nlinarith only [mul_le_mul_of_nonneg_left (ha i i.property).1 hs,
      mul_le_mul_of_nonneg_left (hb i i.property).1 ht, hst]
  refine h T x Q E f e u N hu hf _ hzsmall ?_
  have hca (k : EdgeOf G) (hk : k ∈ E) : ‖a (T.tip k) - a k.1‖ ≤ u / 2 := by
    have hi : k.1 ∈ I := Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst hk)
    have hi' : T.tip k ∈ I := Finset.mem_union_right _ (Finset.mem_image_of_mem T.tip hk)
    simpa only [a, hi, hi', dite_eq_left] using hcp k hk
  have hcb (k : EdgeOf G) (hk : k ∈ E) : ‖b (T.tip k) - b k.1‖ ≤ u / 2 := by
    have hi : k.1 ∈ I := Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst hk)
    have hi' : T.tip k ∈ I := Finset.mem_union_right _ (Finset.mem_image_of_mem T.tip hk)
    simpa only [b, hi, hi', dite_eq_left] using hcq k hk
  have hchart := chart_segment_chord T e a b u E hu ha hb hca hcb t ht ht'
  have hread (y : G) (hy : y ∈ I) :
      anchoredChart I e w (s • p + t • q) y = chartSpin e ((1 - t) • a y + t • b y) := by
    unfold anchoredChart
    rw [dite_eq_left hy, hEq ⟨y, hy⟩, hs']
  intro k hk
  unfold Periods.diff
  rw [hread k.1 (Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst hk)),
    hread (T.tip k) (Finset.mem_union_right _ (Finset.mem_image_of_mem T.tip hk))]
  exact hchart k hk

end SigmaModel.Orbit
