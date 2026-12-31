module

public import SigmaModel.Statements.Loc.Derivatives
public import SigmaModel.Proofs.Obs.Loads.Distance

/-! The local short-bond event for `LocDerivativeNear` (L2862, L2876 and L2998–L3000). -/

public section

open MeasureTheory

namespace SigmaModel.LocNear

variable {G : Type} [AddCommGroup G] [Fintype G] {n : ℕ} (T : Periods G)

private theorem ball_card (x : G) (R : ℕ) :
    (Finset.univ.filter fun y => T.graphDist x y ≤ R).card ≤ (2 * R + 1) ^ 2 := by
  classical
  let I := Finset.Icc (-(R : ℤ)) R
  have hsub : (Finset.univ.filter fun y => T.graphDist x y ≤ R) ⊆
      (I ×ˢ I).image (fun p => x + T.proj ![p.1, p.2]) := by
    intro y hy
    have hd := (Finset.mem_filter.mp hy).2
    obtain ⟨z, hz, hnorm⟩ := ObsLoads.graphDist_witness T x y
    have hbound : (z 0).natAbs + (z 1).natAbs ≤ R := hnorm.le.trans hd
    refine Finset.mem_image.mpr ⟨(z 0, z 1), ?_, ?_⟩
    · simp only [I, Finset.mem_product, Finset.mem_Icc]
      omega
    · have he : (![z 0, z 1] : Lattice) = z := by
        funext j
        fin_cases j <;> rfl
      rw [he, hz]
      abel
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
  have hI : I.card = 2 * R + 1 := by
    dsimp only [I]
    rw [Int.card_Icc]
    omega
  rw [Finset.card_product, hI, sq]

open Classical in
/-- Bonds with at least one endpoint in a graph ball around a prescribed site. -/
noncomputable def nearbyEdges (S : Finset G) (R : ℕ) : Finset (EdgeOf G) :=
  S.biUnion fun x => Finset.univ.filter fun e =>
    min (T.graphDist x e.1) (T.graphDist x (T.tip e)) ≤ R

theorem mem_nearbyEdges {S : Finset G} {R : ℕ} {e : EdgeOf G} :
    e ∈ nearbyEdges T S R ↔
      ∃ x ∈ S, min (T.graphDist x e.1) (T.graphDist x (T.tip e)) ≤ R := by
  classical
  simp [nearbyEdges]

theorem nearbyEdges_card (S : Finset G) (R : ℕ) :
    (nearbyEdges T S R).card ≤ S.card * (4 * (2 * R + 1) ^ 2) := by
  classical
  apply Finset.card_biUnion_le.trans
  rw [← Nat.nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun x _ => ?_
  let A := (Finset.univ.filter fun y => T.graphDist x y ≤ R) ×ˢ
    (Finset.univ : Finset (Fin 2))
  let f : EdgeOf G → EdgeOf G := fun e => (e.1 - T.step e.2, e.2)
  have hsub : (Finset.univ.filter fun e : EdgeOf G =>
      min (T.graphDist x e.1) (T.graphDist x (T.tip e)) ≤ R) ⊆ A ∪ A.image f := by
    intro e he
    rcases min_le_iff.mp (Finset.mem_filter.mp he).2 with h | h
    · exact Finset.mem_union_left _ (by simp [A, h])
    · apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨(T.tip e, e.2), by simp [A, h],
        Prod.ext (by simp [f, Periods.tip]) rfl⟩
  have hA : A.card ≤ 2 * (2 * R + 1) ^ 2 := by
    dsimp only [A]
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm]
    exact Nat.mul_le_mul_left 2 (ball_card T x R)
  have h := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h' : (A.image f).card ≤ 2 * (2 * R + 1) ^ 2 :=
    Finset.card_image_le.trans hA
  omega

omit [Fintype G] in
theorem continuous_chord (e : EdgeOf G) :
    Continuous (fun q : Config G n => ‖T.diff q e‖) := by
  unfold Periods.diff
  exact ((continuous_subtype_val.comp (continuous_apply _)).sub
    (continuous_subtype_val.comp (continuous_apply _))).norm

theorem short_event (μ : Measure (Config G n)) (I : Finset (EdgeOf G)) (u m : ℝ)
    (h : ∀ e ∈ I, μ {q | u < ‖T.diff q e‖} ≤ ENNReal.ofReal m) :
    ∃ good : Set (Config G n), MeasurableSet good ∧
      μ goodᶜ ≤ ENNReal.ofReal ((I.card : ℝ) * max m 0) ∧
      ∀ q ∈ good, ∀ e ∈ I, ‖T.diff q e‖ ≤ u := by
  let bad := fun e : EdgeOf G => {q : Config G n | u < ‖T.diff q e‖}
  refine ⟨(⋃ e ∈ I, bad e)ᶜ, (I.measurableSet_biUnion fun e _ => ?_).compl, ?_, ?_⟩
  · exact measurableSet_lt measurable_const (continuous_chord T e).measurable
  · rw [compl_compl]
    refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum h).trans ?_)
    calc
      _ ≤ ∑ _e ∈ I, ENNReal.ofReal (max m 0) :=
        Finset.sum_le_sum fun _ _ => ENNReal.ofReal_le_ofReal (le_max_left _ _)
      _ = _ := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => le_max_right _ _)]
        simp
  · intro q hq e he
    exact le_of_not_gt fun hlt => hq (Set.mem_iUnion₂.mpr ⟨e, he, hlt⟩)

end SigmaModel.LocNear
