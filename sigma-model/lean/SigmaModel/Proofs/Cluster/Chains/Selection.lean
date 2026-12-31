module

public import SigmaModel.Proofs.Cluster.Chains.Distance
import Mathlib.Tactic.NormNum

/-!
# Sparse centres and the all-selected estimate

`ScreenSparseCentres` and `ScreenAllSelected`, L6179–L6185.


-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel

open ScreenChains

theorem ScreenSparseCentres.proof : ScreenSparseCentres.Stmt := by
  classical
  intro a b _ _ _ _ C
  let S := C.powerset.filter fun A => ∀ v ∈ A, ∀ z ∈ A, v ≠ z → 16 ≤ siteMaxDist v z
  have hS : S.Nonempty := ⟨∅, by simp [S]⟩
  obtain ⟨A, hA, hmax⟩ := S.exists_max_image Finset.card hS
  obtain ⟨hAC, hsep⟩ := Finset.mem_filter.mp hA
  rw [Finset.mem_powerset] at hAC
  have hcov : ∀ x ∈ C, ∃ v ∈ A, siteMaxDist x v ≤ 15 := by
    intro x hx
    by_contra hcon
    push Not at hcon
    have hxA : x ∉ A := by
      intro hxA
      have hd := hcon x hxA
      rw [maxDist_self] at hd
      omega
    have hin : insert x A ∈ S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hx hAC), ?_⟩
      intro v hv z hz hvz
      rcases Finset.mem_insert.mp hv with hv' | hv' <;>
        rcases Finset.mem_insert.mp hz with hz' | hz'
      · exact absurd (hv'.trans hz'.symm) hvz
      · rw [hv']; exact hcon z hz'
      · rw [hz', maxDist_comm]; exact hcon v hv'
      · exact hsep v hv' z hz' hvz
    have := hmax _ hin
    rw [Finset.card_insert_of_notMem hxA] at this
    omega
  refine ⟨A, hAC, hsep, hcov, ?_⟩
  have hsub : C ⊆ A.biUnion fun v => Finset.univ.filter fun z => siteMaxDist v z ≤ 15 := by
    intro x hx
    obtain ⟨v, hv, h⟩ := hcov x hx
    refine Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    rw [maxDist_comm]; exact h
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  refine (Finset.sum_le_card_nsmul _ _ (31 ^ 2) fun v _ => ball_card v 15).trans ?_
  rw [smul_eq_mul, mul_comm]

private theorem uniforms_le {V : Type} [Fintype V] [DecidableEq V] (p : V → ℝ) (A : Finset V) :
    screenUniforms V {U | A ⊆ screenSelected p U} ≤ ∏ v ∈ A, ENNReal.ofReal (p v) := by
  have hset : {U : V → ℝ | A ⊆ screenSelected p U} =
      Set.univ.pi fun v => if v ∈ A then Set.Iio (p v) else Set.univ := by
    ext U
    simp only [Set.mem_ofPred_eq, Set.mem_univ_pi, screenSelected]
    refine ⟨fun h v => ?_, fun h v hv => ?_⟩
    · split_ifs with hv
      · exact (Finset.mem_filter.mp (h hv)).2
      · trivial
    · have := h v
      rw [ite_eq_left hv] at this
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, this⟩
  have : IsProbabilityMeasure (volume.restrict (Set.Icc (0:ℝ) 1)) := ⟨by simp⟩
  rw [hset, screenUniforms, Measure.pi_pi]
  rw [← Finset.prod_subset (Finset.subset_univ A) fun v _ hv => by simp [hv]]
  refine Finset.prod_le_prod fun v hv => ?_
  rw [ite_eq_left hv, Measure.restrict_apply measurableSet_Iio]
  calc
    _ ≤ volume (Set.Ico (0 : ℝ) (p v)) := measure_mono fun _ hu => ⟨hu.2.1, hu.1⟩
    _ = _ := by simp

theorem ScreenAllSelected.proof : ScreenAllSelected.Stmt := by
  classical
  intro Ω _ a b _ _ ha hb μ _ p bad γ δ ⟨hbm, hbad⟩ hpm hp hgood hγδ C
  have hν : IsProbabilityMeasure (volume.restrict (Set.Icc (0:ℝ) 1)) := ⟨by simp⟩
  have hν' : IsProbabilityMeasure (screenUniforms (Site a b)) := by
    unfold screenUniforms
    infer_instance
  have hmeas : ∀ B : Finset (Site a b),
      MeasurableSet {z : Ω × (Site a b → ℝ) | B ⊆ screenSelected (p z.1) z.2} := by
    intro B
    have : {z : Ω × (Site a b → ℝ) | B ⊆ screenSelected (p z.1) z.2} =
        ⋂ v ∈ B, {z | z.2 v < p z.1 v} := by
      ext z; simp [Finset.subset_iff, screenSelected]
    rw [this]
    exact Finset.measurableSet_biInter _ fun v _ =>
      measurableSet_lt ((measurable_pi_apply v).comp measurable_snd) ((hpm v).comp measurable_fst)
  refine ⟨hmeas C, ?_⟩
  obtain ⟨A, hAC, hsep, -, hcard⟩ := ScreenSparseCentres.proof a b ha hb C
  have h1 : (μ.prod (screenUniforms (Site a b))) {z | A ⊆ screenSelected (p z.1) z.2} ≤
      (γ + δ) ^ A.card := by
    rw [Measure.prod_apply (hmeas A)]
    calc _ ≤ ∫⁻ q, ∑ B ∈ A.powerset, {q | ∀ v ∈ B, bad q v}.indicator
            (fun _ => γ ^ (A \ B).card) q ∂μ := by
          refine lintegral_mono fun q => ?_
          refine (uniforms_le (p q) A).trans ?_
          have hprob : ∀ v, ENNReal.ofReal (p q v) ≤ 1 := fun v => by
            rw [← ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal (hp q v).2
          calc _ ≤ ∏ v ∈ A, ((if bad q v then (1 : ℝ≥0∞) else 0) + γ) := by
                refine Finset.prod_le_prod fun v _ => ?_
                split_ifs with hv
                · exact (hprob v).trans le_self_add
                · rw [zero_add]; exact hgood q v hv
            _ = _ := by
                rw [Finset.prod_add]
                refine Finset.sum_congr rfl fun B _ => ?_
                rw [Finset.prod_const, Set.indicator_apply, Finset.prod_ite_zero]
                simp only [Set.mem_ofPred_eq, Finset.prod_const_one]
                split_ifs <;> simp
      _ = ∑ B ∈ A.powerset, γ ^ (A \ B).card * μ {q | ∀ v ∈ B, bad q v} := by
          have hBm : ∀ B : Finset (Site a b), MeasurableSet {q | ∀ v ∈ B, bad q v} := fun B => by
            have : {q | ∀ v ∈ B, bad q v} = ⋂ v ∈ B, {q | bad q v} := by ext; simp
            rw [this]
            exact Finset.measurableSet_biInter _ fun v _ => hbm v
          rw [lintegral_finsetSum _ fun B _ => measurable_const.indicator (hBm B)]
          exact Finset.sum_congr rfl fun B _ => lintegral_indicator_const (hBm B) _
      _ ≤ ∑ B ∈ A.powerset, γ ^ (A \ B).card * δ ^ B.card := by
          refine Finset.sum_le_sum fun B hB => mul_le_mul_right (hbad B fun v hv z hz h => ?_) _
          exact hsep v (Finset.mem_powerset.mp hB hv) z (Finset.mem_powerset.mp hB hz) h
      _ = _ := by
          rw [add_comm γ δ, ← Finset.prod_const, Finset.prod_add]
          exact Finset.sum_congr rfl fun B _ => by
            rw [Finset.prod_const, Finset.prod_const, mul_comm]
  calc _ ≤ (μ.prod (screenUniforms (Site a b))) {z | A ⊆ screenSelected (p z.1) z.2} :=
        measure_mono fun z hz => hAC.trans hz
    _ ≤ (γ + δ) ^ A.card := h1
    _ ≤ ((1 / 50 : ℝ≥0∞) ^ (31 ^ 2 : ℕ)) ^ A.card := pow_le_pow_left' hγδ _
    _ = (1 / 50) ^ (31 ^ 2 * A.card) := (pow_mul _ _ _).symm
    _ ≤ _ := pow_le_pow_right_of_le_one' (by
        rw [one_div]
        exact ENNReal.inv_le_one.mpr (by norm_num)) hcard

end SigmaModel
