module

public import KPZ.Statements.Sec11.Meetings
import KPZ.Proofs.Foundations.PathEvents.Projection
import KPZ.Statements.Sec11.LimitInstances

/-! Borel conditions and completed path events for Lemma 11.8. -/

public noncomputable section

open MeasureTheory Set TopologicalSpace

namespace KPZ.DisjointPaths

private theorem continuous_value_along (s t : ℝ) (hst : s < t) (u v : ℝ) :
    Continuous (fun p : Landscape × Path => landscapeValue p.1 s t hst (p.2 u) (p.2 v)) := by
  unfold landscapeValue
  exact continuous_eval.comp (continuous_fst.prodMk (by fun_prop))

private theorem isClosed_optimal :
    IsClosed {p : Landscape × Path | IsOptimalPath p.1 0 1 zero_lt_one p.2} := by
  classical
  let Part (n : ℕ) := {u : Fin (n + 2) → ℝ //
    StrictMono u ∧ u 0 = 0 ∧ u (Fin.last (n + 1)) = 1}
  have heq : {p : Landscape × Path | IsOptimalPath p.1 0 1 zero_lt_one p.2} =
      ⋂ (n : ℕ) (u : Part n), {p : Landscape × Path |
        landscapeValue p.1 0 1 zero_lt_one (p.2 0) (p.2 1) =
          ∑ i : Fin (n + 1), landscapeValue p.1 (u.1 i.castSucc) (u.1 i.succ)
            (u.2.1 Fin.castSucc_lt_succ) (p.2 (u.1 i.castSucc)) (p.2 (u.1 i.succ))} := by
    ext p
    simp only [mem_ofPred_eq, mem_iInter]
    exact ⟨fun h n u => h n u.1 u.2.1 u.2.2.1 u.2.2.2,
      fun h n u hu h0 h1 => h n ⟨u, hu, h0, h1⟩⟩
  rw [heq]
  exact isClosed_iInter fun n => isClosed_iInter fun u =>
    isClosed_eq (continuous_value_along 0 1 zero_lt_one 0 1)
      (continuous_finsetSum _ fun i _ => continuous_value_along _ _ _ _ _)

private theorem continuous_gain_along :
    Continuous (fun p : Landscape × Path => landscapeGain p.1 0 1 zero_lt_one (p.2 0) (p.2 1)) := by
  unfold landscapeGain
  exact (continuous_value_along 0 1 zero_lt_one 0 1).add (by fun_prop)

private theorem isClosed_pathBound (I : Set ℝ) (R : ℝ) :
    IsClosed {X : Path | ∀ u ∈ I, ‖X u‖ ≤ R} := by
  have heq : {X : Path | ∀ u ∈ I, ‖X u‖ ≤ R} = ⋂ u : I, {X : Path | ‖X u‖ ≤ R} := by
    ext X
    simp
  rw [heq]
  exact isClosed_iInter fun u => isClosed_le (by fun_prop) continuous_const

private theorem isClosed_separation (ε : ℝ) :
    IsClosed {p : Path × Path | ∀ u ∈ Icc (0 : ℝ) 1, ε ≤ dist (p.1 u) (p.2 u)} := by
  have heq : {p : Path × Path | ∀ u ∈ Icc (0 : ℝ) 1, ε ≤ dist (p.1 u) (p.2 u)} =
      ⋂ u : Icc (0 : ℝ) 1, {p : Path × Path | ε ≤ dist (p.1 u) (p.2 u)} := by
    ext p
    simp
  rw [heq]
  exact isClosed_iInter fun u => isClosed_le continuous_const (by fun_prop)

/-- Existence event with fixed range and separation bounds. -/
@[expose] def localized (L : Landscape) (M N ε z : ℝ) : Prop :=
  ∃ X Y : Path, IsOptimalPath L 0 1 zero_lt_one X ∧ IsOptimalPath L 0 1 zero_lt_one Y ∧
    (∀ u ∈ ({0, 1} : Set ℝ), ‖X u‖ ≤ M ∧ ‖Y u‖ ≤ M) ∧
    (∀ u ∈ Icc (0 : ℝ) 1, ‖X u‖ ≤ N ∧ ‖Y u‖ ≤ N) ∧
    (∀ u ∈ Icc (0 : ℝ) 1, ε ≤ dist (X u) (Y u)) ∧
    z ≤ landscapeGain L 0 1 zero_lt_one (X 0) (X 1) ∧
    z ≤ landscapeGain L 0 1 zero_lt_one (Y 0) (Y 1)

theorem localized_nullMeasurable {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {L : Ω → Landscape} (hL : Measurable L) (M N ε z : ℝ) :
    NullMeasurableSet {ω | localized (L ω) M N ε z} P := by
  let A : Set (Landscape × (Path × Path)) := {p |
    IsOptimalPath p.1 0 1 zero_lt_one p.2.1 ∧ IsOptimalPath p.1 0 1 zero_lt_one p.2.2 ∧
    (∀ u ∈ ({0, 1} : Set ℝ), ‖p.2.1 u‖ ≤ M ∧ ‖p.2.2 u‖ ≤ M) ∧
    (∀ u ∈ Icc (0 : ℝ) 1, ‖p.2.1 u‖ ≤ N ∧ ‖p.2.2 u‖ ≤ N) ∧
    (∀ u ∈ Icc (0 : ℝ) 1, ε ≤ dist (p.2.1 u) (p.2.2 u)) ∧
    z ≤ landscapeGain p.1 0 1 zero_lt_one (p.2.1 0) (p.2.1 1) ∧
    z ≤ landscapeGain p.1 0 1 zero_lt_one (p.2.2 0) (p.2.2 1)}
  have hA : IsClosed A := by
    have hX : Continuous (fun p : Landscape × (Path × Path) => (p.1, p.2.1)) := by fun_prop
    have hY : Continuous (fun p : Landscape × (Path × Path) => (p.1, p.2.2)) := by fun_prop
    have hfst : Continuous (fun p : Landscape × (Path × Path) => p.2.1) := by fun_prop
    have hsnd : Continuous (fun p : Landscape × (Path × Path) => p.2.2) := by fun_prop
    have hbound (I : Set ℝ) (R : ℝ) :
        IsClosed {p : Landscape × (Path × Path) | ∀ u ∈ I, ‖p.2.1 u‖ ≤ R ∧ ‖p.2.2 u‖ ≤ R} := by
      simpa only [Set.preimage_ofPred_eq, ← Set.ofPred_and, ← forall_and, ← imp_and] using
        (((isClosed_pathBound I R).preimage hfst).inter
          ((isClosed_pathBound I R).preimage hsnd))
    exact (isClosed_optimal.preimage hX).inter ((isClosed_optimal.preimage hY).inter
      ((hbound _ _).inter ((hbound _ _).inter (((isClosed_separation ε).preimage continuous_snd).inter
        ((isClosed_le continuous_const (continuous_gain_along.comp hX)).inter
         (isClosed_le continuous_const (continuous_gain_along.comp hY)))))))
  obtain ⟨B, hB, heq⟩ := Foundations.projectionMeasurable Ω P _ le_rfl Landscape (Path × Path)
    L hL A hA.measurableSet
  have hpre : L ⁻¹' (Prod.fst '' A) = {ω | localized (L ω) M N ε z} := by
    ext ω
    constructor
    · rintro ⟨⟨F, X, Y⟩, hF, rfl⟩
      exact ⟨X, Y, hF⟩
    · rintro ⟨X, Y, h⟩
      exact ⟨(L ω, X, Y), h, rfl⟩
  rw [hpre] at heq
  exact hB.nullMeasurableSet.congr heq.symm

theorem localized_mono {L : Landscape} {M N N' ε ε' z : ℝ} (hN : N ≤ N') (hε : ε' ≤ ε) :
    localized L M N ε z → localized L M N' ε' z := by
  rintro ⟨X, Y, hX, hY, hend, hbound, hsep, hgainX, hgainY⟩
  exact ⟨X, Y, hX, hY, hend, fun u hu => ⟨(hbound u hu).1.trans hN, (hbound u hu).2.trans hN⟩,
    fun u hu => hε.trans (hsep u hu), hgainX, hgainY⟩

theorem exists_localized {L : Landscape} {M z : ℝ} {X Y : Path}
    (hX : IsOptimalPath L 0 1 zero_lt_one X) (hY : IsOptimalPath L 0 1 zero_lt_one Y)
    (hend : ∀ u ∈ ({0, 1} : Set ℝ), ‖X u‖ ≤ M ∧ ‖Y u‖ ≤ M)
    (hno : ¬ PathsMeetIn (Icc 0 1) X Y)
    (hgainX : z ≤ landscapeGain L 0 1 zero_lt_one (X 0) (X 1))
    (hgainY : z ≤ landscapeGain L 0 1 zero_lt_one (Y 0) (Y 1)) :
    ∃ j : ℕ, localized L M j (1 / ((j : ℝ) + 1)) z := by
  have hI : (Icc (0 : ℝ) 1).Nonempty := ⟨0, left_mem_Icc.2 zero_le_one⟩
  obtain ⟨u, hu, hmin⟩ := isCompact_Icc.exists_isMinOn hI
    (show ContinuousOn (fun u => dist (X u) (Y u)) _ from (by fun_prop : Continuous _).continuousOn)
  have hpos : 0 < dist (X u) (Y u) := dist_pos.mpr fun h => hno ⟨u, hu, h⟩
  obtain ⟨v, _, hmax⟩ := isCompact_Icc.exists_isMaxOn hI
    (show ContinuousOn (fun u => max ‖X u‖ ‖Y u‖) _ from (by fun_prop : Continuous _).continuousOn)
  obtain ⟨j, hj⟩ := exists_nat_gt (max (max ‖X v‖ ‖Y v‖) (1 / dist (X u) (Y u)))
  have hjv := (le_max_left (max ‖X v‖ ‖Y v‖) (1 / dist (X u) (Y u))).trans hj.le
  have hju := (le_max_right (max ‖X v‖ ‖Y v‖) (1 / dist (X u) (Y u))).trans hj.le
  refine ⟨j, X, Y, hX, hY, hend, fun r hr => ?_, fun r hr => ?_, hgainX, hgainY⟩
  · have hb := (isMaxOn_iff.mp hmax r hr).trans hjv
    exact ⟨(le_max_left _ _).trans hb, (le_max_right _ _).trans hb⟩
  · apply le_trans _ (isMinOn_iff.mp hmin r hr)
    exact (div_le_comm₀ (by positivity) hpos).2 (hju.trans (by linarith))

end KPZ.DisjointPaths
