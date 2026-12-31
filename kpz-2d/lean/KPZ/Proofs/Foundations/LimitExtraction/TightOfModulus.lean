module

public import KPZ.Statements.Foundations.LimitExtraction
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Tightness on an exhaustion by closed balls. The summable error allocation
adapts Critical2DKPZ's `isTightMeasureSet_of_modulus` to eventual bounds. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace KPZ.Foundations

private theorem uniform_bad_bound {A : Type*} [MeasurableSpace A]
    (μ : ℕ → ProbabilityMeasure A) {B : ℕ → Set A} (hB : ∀ j, MeasurableSet (B j))
    (hanti : Antitone B) (hEmpty : ⋂ j, B j = ∅) {ε : ℝ≥0∞}
    (hε : 0 < ε) {j₀ : ℕ}
    (h : ∀ᶠ n in atTop, (μ n : Measure A) (B j₀) ≤ ε) :
    ∃ j, ∀ n, (μ n : Measure A) (B j) ≤ ε := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  have hp (n : ℕ) : ∀ᶠ j in atTop, (μ n : Measure A) (B j) ≤ ε := by
    have hl := tendsto_measure_iInter_atTop (μ := (μ n : Measure A))
      (fun j => (hB j).nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
    rw [hEmpty, measure_empty] at hl
    exact (hl.eventually (gt_mem_nhds hε)).mono fun _ hj => hj.le
  obtain ⟨j, hj, hj₀⟩ := ((eventually_all_finite (finite_Iio N)).mpr
    (fun n _ => hp n) |>.and (eventually_ge_atTop j₀)).exists
  refine ⟨j, fun n => ?_⟩
  by_cases hn : n < N
  · exact hj n hn
  · exact (measure_mono (hanti hj₀)).trans (hN n (le_of_not_gt hn))

private def sliceBall {E : Type*} [NormedAddCommGroup E] (M : ℕ) : Set E :=
  Metric.closedBall 0 (M + 1 : ℝ)

private def modulusBad {E : Type*} [NormedAddCommGroup E] (M : ℕ) (u δ : ℝ) :
    Set C(E, ℝ) :=
  {f | ∃ x ∈ sliceBall M, ∃ y ∈ sliceBall M, dist x y ≤ δ ∧ u < |f x - f y|}

private theorem isOpen_modulusBad {E : Type*} [NormedAddCommGroup E] (M : ℕ) (u δ : ℝ) :
    IsOpen (modulusBad (E := E) M u δ) := by
  have he (x y : E) : IsOpen {f : C(E, ℝ) | u < |f x - f y|} :=
    isOpen_lt continuous_const (((continuous_eval_const x).sub (continuous_eval_const y)).abs)
  convert isOpen_iUnion (fun x : sliceBall (E := E) M =>
    isOpen_iUnion (fun y : sliceBall (E := E) M =>
      isOpen_iUnion (fun _ : dist (x : E) y ≤ δ => he x y))) using 1
  ext f
  simp only [modulusBad, mem_ofPred_eq, mem_iUnion, Subtype.exists]
  tauto

private noncomputable def tolerance (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)

private theorem tolerance_pos (j : ℕ) : 0 < tolerance j := by
  unfold tolerance
  positivity

private theorem tolerance_small {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, tolerance j < ε :=
  (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds hε)

private theorem tolerance_antitone : Antitone tolerance := by
  intro i j hij
  exact one_div_le_one_div_of_le (by positivity) (add_le_add_left (Nat.cast_le.mpr hij) 1)

private theorem compact_modulus_family {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R : ℝ) (δ : ℕ × ℕ → ℝ) (hδ : ∀ p, 0 < δ p) :
    IsCompact {f : C(E, ℝ) | |f 0| ≤ R ∧ ∀ p, f ∉ modulusBad p.1 (tolerance p.2) (δ p)} := by
  let G : Set (E → ℝ) := {f | |f 0| ≤ R ∧ ∀ (p : ℕ × ℕ), ∀ x ∈ sliceBall p.1,
    ∀ y ∈ sliceBall p.1, dist x y ≤ δ p → |f x - f y| ≤ tolerance p.2}
  let A : Set C(E, ℝ) := {f | |f 0| ≤ R ∧ ∀ p, f ∉ modulusBad p.1 (tolerance p.2) (δ p)}
  have hAG (f : C(E, ℝ)) : f ∈ A ↔ (f : E → ℝ) ∈ G := by
    simp only [A, G, modulusBad, mem_ofPred_eq]
    push Not
    rfl
  have heq : Equicontinuous (fun f : G => f.val) := by
    intro x
    refine Metric.equicontinuousAt_iff.mpr fun ε hε => ?_
    obtain ⟨j, hj⟩ := (tolerance_small hε).exists
    obtain ⟨M, hM⟩ := exists_nat_gt ‖x‖
    have hr : 0 < (M : ℝ) + 1 - ‖x‖ := by linarith
    have hx : x ∈ sliceBall M := by
      rw [sliceBall, Metric.mem_closedBall, dist_zero_right]
      linarith
    refine ⟨min (δ (M, j)) ((M : ℝ) + 1 - ‖x‖), lt_min (hδ _) hr, ?_⟩
    intro y hy f
    have hy' := hy.trans_le (min_le_right _ _)
    have hyB : y ∈ sliceBall M := by
      rw [sliceBall, Metric.mem_closedBall]
      have h := dist_triangle y x 0
      rw [dist_zero_right x] at h
      linarith
    rw [Real.dist_eq]
    exact (f.property.2 (M, j) x hx y hyB
      (dist_comm y x ▸ (hy.trans_le (min_le_left _ _)).le)).trans_lt hj
  have hclosed : IsClosed G := by
    apply IsClosed.inter
    · exact isClosed_le (continuous_apply 0).abs continuous_const
    · change IsClosed {f : E → ℝ | ∀ (p : ℕ × ℕ), ∀ x ∈ sliceBall p.1,
        ∀ y ∈ sliceBall p.1, dist x y ≤ δ p → |f x - f y| ≤ tolerance p.2}
      simp only [ofPred_forall]
      exact isClosed_iInter fun p => isClosed_iInter fun x => isClosed_iInter fun _ =>
        isClosed_iInter fun y => isClosed_iInter fun _ => isClosed_iInter fun _ =>
          isClosed_le ((continuous_apply x).sub (continuous_apply y)).abs continuous_const
  let S : Set E := {x | ∃ Rₓ : ℝ, ∀ f : G, |f.val x| ≤ Rₓ}
  have hnear (x : E) : ∃ η > 0, ∀ y, dist y x < η → (y ∈ S ↔ x ∈ S) := by
    obtain ⟨η, hη, h⟩ := Metric.equicontinuousAt_iff.mp (heq x) 1 zero_lt_one
    refine ⟨η, hη, fun y hy => ?_⟩
    have hdiff (f : G) : |f.val x - f.val y| ≤ 1 := (h y hy f).le
    constructor
    · rintro ⟨B, hB⟩
      refine ⟨B + 1, fun f => ?_⟩
      calc
        |f.val x| ≤ |f.val x - f.val y| + |f.val y| := by
          simpa only [sub_add_cancel] using abs_add_le (f.val x - f.val y) (f.val y)
        _ ≤ _ := by linarith [hdiff f, hB f]
    · rintro ⟨B, hB⟩
      refine ⟨B + 1, fun f => ?_⟩
      calc
        |f.val y| ≤ |f.val y - f.val x| + |f.val x| := by
          simpa only [sub_add_cancel] using abs_add_le (f.val y - f.val x) (f.val x)
        _ ≤ _ := by linarith [abs_sub_comm (f.val y) (f.val x) ▸ hdiff f, hB f]
  have hS : S = univ := by
    refine IsClopen.eq_univ ⟨?_, ?_⟩ ⟨0, R, fun f => f.property.1⟩
    · rw [← isOpen_compl_iff]
      apply Metric.isOpen_iff.mpr
      intro x hx
      obtain ⟨η, hη, h⟩ := hnear x
      exact ⟨η, hη, fun y hy hys => hx ((h y hy).mp hys)⟩
    · apply Metric.isOpen_iff.mpr
      intro x hx
      obtain ⟨η, hη, h⟩ := hnear x
      exact ⟨η, hη, fun y hy => (h y hy).mpr hx⟩
  have hbound (x : E) : ∃ B : ℝ, ∀ f : G, |f.val x| ≤ B := by
    change x ∈ S
    rw [hS]
    exact mem_univ x
  choose B hB using hbound
  have hcomp : IsCompact G := by
    exact IsCompact.of_isClosed_subset
      (isCompact_pi_infinite (fun x : E => isCompact_Icc (a := -B x) (b := B x)))
      hclosed (fun f hf x => abs_le.mp (hB x ⟨f, hf⟩))
  have himage : ContinuousMap.toFun '' A = G := by
    ext f
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact (hAG g).mp hg
    · intro hf
      let g : C(E, ℝ) := ⟨f, heq.continuous ⟨f, hf⟩⟩
      exact ⟨g, (hAG g).mpr hf, rfl⟩
  exact ArzelaAscoli.isCompact_of_equicontinuous A (himage ▸ hcomp)
    (heq.comp fun f : A => ⟨f.val, (hAG f.val).mp f.property⟩)

public theorem tightOfModulus : TightOfModulus.Stmt := by
  intro E _ _ _ μ h0 hmod
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  classical
  obtain ⟨b, hb, hsum⟩ := ENNReal.exists_pos_sum_of_countable' hε.ne' (Option (ℕ × ℕ))
  let B₀ (j : ℕ) : Set C(E, ℝ) := {f | (j : ℝ) < |f 0|}
  have hB₀ (j : ℕ) : MeasurableSet (B₀ j) :=
    (isOpen_lt continuous_const (continuous_eval_const (0 : E)).abs).measurableSet
  have hB₀anti : Antitone B₀ := by
    intro i j hij f h
    change (i : ℝ) < |f 0|
    exact (Nat.cast_le.mpr hij).trans_lt h
  have hB₀empty : ⋂ j, B₀ j = ∅ := by
    apply subset_empty_iff.mp
    intro f hf
    obtain ⟨j, hj⟩ := exists_nat_gt |f 0|
    exact (hj.not_gt (mem_iInter.mp hf j)).elim
  obtain ⟨R, hR⟩ := h0 (b none) (hb none)
  obtain ⟨j₀, hj₀⟩ := exists_nat_gt R
  obtain ⟨J, hJ⟩ := uniform_bad_bound μ hB₀ hB₀anti hB₀empty (hb none)
    (j₀ := j₀) (hR.mono fun _ hn => (measure_mono fun _ hf => hj₀.trans hf).trans hn)
  have hm (p : ℕ × ℕ) : ∃ δ > 0, ∀ n,
      (μ n : Measure C(E, ℝ)) (modulusBad p.1 (tolerance p.2) δ) ≤ b (some p) := by
    let B (j : ℕ) := modulusBad (E := E) p.1 (tolerance p.2) (tolerance j)
    have hBanti : Antitone B := by
      intro i j hij f hf
      obtain ⟨x, hx, y, hy, hd, hu⟩ := hf
      exact ⟨x, hx, y, hy, hd.trans (tolerance_antitone hij), hu⟩
    have hBempty : ⋂ j, B j = ∅ := by
      apply subset_empty_iff.mp
      intro f hf
      have huc := (isCompact_closedBall (0 : E) (p.1 + 1 : ℝ)).uniformContinuousOn_of_continuous
        f.continuous.continuousOn
      obtain ⟨a, ha, h⟩ := Metric.uniformContinuousOn_iff.mp huc _ (tolerance_pos p.2)
      obtain ⟨j, hj⟩ := (tolerance_small ha).exists
      obtain ⟨x, hx, y, hy, hd, hu⟩ := mem_iInter.mp hf j
      exact (hu.not_gt (Real.dist_eq (f x) (f y) ▸ h x hx y hy (hd.trans_lt hj))).elim
    obtain ⟨a, ha, h⟩ := hmod p.1 (tolerance p.2) (b (some p))
      (tolerance_pos _) (hb _)
    obtain ⟨j, hj⟩ := (tolerance_small ha).exists
    obtain ⟨k, hk⟩ := uniform_bad_bound μ (B := B)
      (fun k => (isOpen_modulusBad p.1 _ (tolerance k)).measurableSet) hBanti hBempty (hb _)
      (j₀ := j) (h.mono fun _ hn => (measure_mono (fun _ hf => by
        obtain ⟨x, hx, y, hy, hd, hu⟩ := hf
        exact ⟨x, hx, y, hy, hd.trans hj.le, hu⟩)).trans hn)
    exact ⟨tolerance k, tolerance_pos k, hk⟩
  choose δ hδ hbad using hm
  let A : Set C(E, ℝ) := {f | |f 0| ≤ (J : ℝ) ∧
    ∀ p, f ∉ modulusBad p.1 (tolerance p.2) (δ p)}
  let Bad : Option (ℕ × ℕ) → Set C(E, ℝ)
    | none => B₀ J
    | some p => modulusBad p.1 (tolerance p.2) (δ p)
  refine ⟨A, compact_modulus_family _ δ hδ, ?_⟩
  rintro _ ⟨n, rfl⟩
  have hsub : Aᶜ ⊆ ⋃ j, Bad j := by
    intro f hf
    by_cases h : |f 0| ≤ (J : ℝ)
    · by_contra hnot
      exact hf ⟨h, fun p hp => hnot (mem_iUnion_of_mem (some p) hp)⟩
    · exact mem_iUnion_of_mem none (lt_of_not_ge h)
  calc
    _ ≤ (μ n : Measure C(E, ℝ)) (⋃ j, Bad j) := measure_mono hsub
    _ ≤ ∑' j, (μ n : Measure C(E, ℝ)) (Bad j) := measure_iUnion_le _
    _ ≤ ∑' j, b j := ENNReal.tsum_le_tsum (fun j => by
      cases j with
      | none => exact hJ n
      | some p => exact hbad p n)
    _ ≤ ε := hsum.le

end KPZ.Foundations
