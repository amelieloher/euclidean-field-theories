module

public import KPZ.Proofs.Sec09b.Local.Posterior
import KPZ.Proofs.Foundations.FeynmanKac.Shift
import KPZ.Proofs.Foundations.Measurability.Mass
import KPZ.Proofs.Sanity

/-! The retained-cell path event and its unnormalized mass,
Step 3 of the proof of Lemma 9.22. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.IntervalLocal

variable {Ω : Type} [MeasurableSpace Ω] {η : Mollifier} {d v a b r L R : ℝ}
  {ξ : NoiseSpace ⊤ → Ω → ℝ} {S : Ω → Finset CellIndex}

public def discarded (r L : ℝ) (S : Finset CellIndex) : Set (Plane × Plane) :=
  ⋃ i : CellIndex, if i ∈ S then ∅ else cell r L i

public theorem measurableSet_discarded (hS : ∀ i, MeasurableSet {ω | i ∈ S ω}) :
    MeasurableSet {q : Ω × (Plane × Plane) | q.2 ∈ discarded r L (S q.1)} := by
  have he : {q : Ω × (Plane × Plane) | q.2 ∈ discarded r L (S q.1)} =
    ⋃ i : CellIndex, {ω | i ∈ S ω}ᶜ ×ˢ cell r L i := by
    ext q
    simp only [discarded, mem_ofPred_eq, mem_iUnion, mem_prod, mem_compl_iff]
    apply exists_congr
    intro i
    by_cases h : i ∈ S q.1 <;> simp [h]
  rw [he]
  exact MeasurableSet.iUnion fun i => (hS i).compl.prod (measurableSet_cell _ _ _)

public theorem discarded_eq {ν : Measure (Plane × Plane)} (S : Finset CellIndex) :
    ν (discarded r L S) = ∑' i, if i ∈ S then 0 else ν (cell r L i) := by
  rw [discarded, measure_iUnion]
  · congr 1
    funext i
    by_cases hi : i ∈ S <;> simp [hi]
  · intro i j hij
    change Disjoint (if i ∈ S then ∅ else cell r L i) (if j ∈ S then ∅ else cell r L j)
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [hi, hj]
    exact disjoint_cells r L hij
  · intro i
    by_cases hi : i ∈ S <;> simp [hi, measurableSet_cell]

public def retainedPaths (a b r L R : ℝ) (S : Ω → Finset CellIndex) : Set (Ω × Path) :=
  {p | ∃ i ∈ S p.1, (p.2 a, p.2 b) ∈ cell r L i ∧
    p.2 ∈ stayInDisk a b R (squareCentre r i)}

public theorem measurableSet_retainedPaths (hS : ∀ i, MeasurableSet {ω | i ∈ S ω}) :
    MeasurableSet (retainedPaths a b r L R S) := by
  let eval (X : Path) := (X a, X b)
  have he : retainedPaths a b r L R S =
      ⋃ i : CellIndex, {ω | i ∈ S ω} ×ˢ
        (eval ⁻¹' cell r L i ∩ stayInDisk a b R (squareCentre r i)) := by
    ext p
    simp only [retainedPaths, eval, mem_ofPred_eq, mem_iUnion, mem_prod, mem_inter_iff, mem_preimage]
  rw [he]
  exact MeasurableSet.iUnion fun i =>
    (hS i).prod ((((ContinuousMap.measurable_eval a).prodMk (ContinuousMap.measurable_eval b))
      (measurableSet_cell _ _ _)).inter (measurable_stayInDisk _ _ _ _))

omit [MeasurableSpace Ω] in
public theorem clamp_retainedPaths (hab : a ≤ b) (ω : Ω) (X : Path) :
    (ω, Path.clamp a b X) ∈ retainedPaths a b r L R S ↔
      (ω, X) ∈ retainedPaths a b r L R S := by
  have hc (i : CellIndex) :
      Path.clamp a b X ∈ stayInDisk a b R (squareCentre r i) ↔
        X ∈ stayInDisk a b R (squareCentre r i) := by
    simp only [stayInDisk, mem_ofPred_eq]
    refine forall_congr' fun u => imp_congr_right fun hu => ?_
    rw [Foundations.FeynmanKac.clamp_apply_of_mem _ hu.2.1 hu.2.2]
  simp only [retainedPaths, mem_ofPred_eq, Foundations.FeynmanKac.clamp_apply_of_mem _ le_rfl hab,
    Foundations.FeynmanKac.clamp_apply_of_mem _ hab le_rfl, hc]

omit [MeasurableSpace Ω] in
public theorem bad_path_subset (hr : 0 < r) (hR : L + r ≤ R) (hab : a ≤ b) :
    (retainedPaths a b r L R S)ᶜ ⊆
      {q | (q.2 a, q.2 b) ∈ discarded r L (S q.1)} ∪
        {q | ∃ u ∈ Icc a b, L < ‖q.2 u - q.2 a‖} := by
  intro p hp
  by_contra hn
  have hdisp (u : ℝ) (hu : u ∈ Icc a b) : ‖p.2 u - p.2 a‖ ≤ L :=
    le_of_not_gt fun h => hn (Or.inr ⟨u, hu, h⟩)
  let i := squareIndex r (p.2 a)
  have hi : (p.2 a, p.2 b) ∈ cell r L i := ⟨rfl, hdisp b ⟨hab, le_rfl⟩⟩
  have hs : i ∈ S p.1 := by
    by_contra h
    apply hn
    exact Or.inl (mem_iUnion.2 ⟨i, by simpa only [ite_eq_right h] using hi⟩)
  exact hp ⟨i, hs, hi, stayInDisk_of_displacement hr hR hdisp⟩

/-- The retained path test has precisely the sum of confined cell masses. -/
public theorem retained_test_mass (hab : a < b) (ω : Ω)
    {ν : Measure (Plane × Plane)}
    (hD : ∀ i, Measurable fun z : Plane × Plane =>
      restrictedMass η d v ξ (Icc (a + 1) (b - 1)) a b (Kernel.const Ω (Measure.dirac z))
        (Metric.closedBall (squareCentre r i) R) ω) :
    (∫⁻ z, (∫⁻ X, (retainedPaths a b r L R S).indicator (fun _ => (1 : ℝ≥0∞)) (ω, X) *
      ENNReal.ofReal (weight η d v ξ (Icc (a + 1) (b - 1) ∩ Icc a b) X ω)
        ∂bridge a b z.1 z.2) ∂ν) =
      ∑ i ∈ S ω, ∫⁻ z in cell r L i,
        restrictedMass η d v ξ (Icc (a + 1) (b - 1)) a b (Kernel.const Ω (Measure.dirac z))
          (Metric.closedBall (squareCentre r i) R) ω ∂ν := by
  classical
  let W (X : Path) := ENNReal.ofReal (weight η d v ξ (Icc (a + 1) (b - 1) ∩ Icc a b) X ω)
  let D (i : CellIndex) (z : Plane × Plane) :=
    restrictedMass η d v ξ (Icc (a + 1) (b - 1)) a b (Kernel.const Ω (Measure.dirac z))
      (Metric.closedBall (squareCentre r i) R) ω
  have he (i : CellIndex) :
      (∫⁻ z in cell r L i, D i z ∂ν) = ∫⁻ z, (cell r L i).indicator (D i) z ∂ν :=
    (lintegral_indicator (measurableSet_cell _ _ _) _).symm
  change (∫⁻ z : Plane × Plane, (∫⁻ X, (retainedPaths a b r L R S).indicator
    (fun _ => (1 : ℝ≥0∞)) (ω, X) * W X ∂bridge a b z.1 z.2) ∂ν) =
    ∑ i ∈ S ω, ∫⁻ z in cell r L i, D i z ∂ν
  simp_rw [he]
  rw [← lintegral_finsetSum]
  · refine lintegral_congr fun z => ?_
    let F (z : Plane × Plane) (X : Path) :=
      if ∃ i ∈ S ω, z ∈ cell r L i ∧ X ∈ stayInDisk a b R (squareCentre r i) then
        (1 : ℝ≥0∞) else 0
    have hu {i j : CellIndex} (hi : z ∈ cell r L i) (hj : z ∈ cell r L j) : i = j := by
      by_contra hn
      exact Set.disjoint_left.mp (disjoint_cells r L hn) hi hj
    have hF (X : Path) :
        (retainedPaths a b r L R S).indicator (fun _ => (1 : ℝ≥0∞)) (ω, X) = F (X a, X b) X := by
      by_cases h : (ω, X) ∈ retainedPaths a b r L R S
      · rw [indicator_of_mem h]
        dsimp only [F]
        rw [ite_eq_left]
        exact h
      · rw [indicator_of_notMem h]
        dsimp only [F]
        rw [ite_eq_right]
        exact h
    simp_rw [hF]
    rw [bridge_test_endpoints hab z W]
    by_cases hz : ∃ i ∈ S ω, z ∈ cell r L i
    · obtain ⟨i, hi, hzi⟩ := hz
      rw [Finset.sum_eq_single_of_mem i hi (fun j _ hji =>
        indicator_of_notMem (fun hzj => hji (hu hzj hzi)) _), indicator_of_mem hzi]
      rw [show D i z = ∫⁻ X, (stayInDisk a b R (squareCentre r i)).indicator W X
          ∂bridge a b z.1 z.2 by
        dsimp only [D]
        rw [restrictedMass, Kernel.const_apply, lintegral_dirac]
        rfl]
      refine lintegral_congr fun X => ?_
      have hx : (∃ j ∈ S ω, z ∈ cell r L j ∧ X ∈ stayInDisk a b R (squareCentre r j)) ↔
          X ∈ stayInDisk a b R (squareCentre r i) := by
        exact ⟨fun ⟨j, _, hjz, hj⟩ => hu hjz hzi ▸ hj, fun hx => ⟨i, hi, hzi, hx⟩⟩
      simp only [F, hx, indicator]
      split <;> simp
    · have hnot (X : Path) : ¬∃ i ∈ S ω, z ∈ cell r L i ∧ X ∈ stayInDisk a b R (squareCentre r i) :=
        fun ⟨i, hi, hiz, _⟩ => hz ⟨i, hi, hiz⟩
      simp only [F, ite_eq_right (hnot _), zero_mul, lintegral_zero]
      exact (Finset.sum_eq_zero fun i hi => indicator_of_notMem (fun hiz => hz ⟨i, hi, hiz⟩) _).symm
  · exact fun i _ => (hD i).indicator (measurableSet_cell _ _ _)

end KPZ.IntervalLocal
