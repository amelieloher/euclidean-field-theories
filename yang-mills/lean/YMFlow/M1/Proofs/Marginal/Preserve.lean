module

public import YMFlow.M1.Proofs.Marginal.Replace

/-!
# Marginal: replacing the links above `Y` preserves the product Haar measure
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology

namespace YMFlow.M1.Marginal

open YMFlow YMFlow.Marginal YMFlow.InfVol

variable {N : ℕ}

theorem measurePreserving_replace {L : ℕ+} {Y : Finset (Link ℤ)}
    (hinj : Set.InjOn (proj L) (plaqPoints Y)) :
    MeasurePreserving (fun x : (↥Y → SU N) × Field (Torus L) (SU N) => replace L Y x.1 x.2)
      ((haarY N Y).prod (haarField L)) (haarField L) := by
  classical
  haveI := isProbabilityMeasure_haarSU N
  haveI := isProbabilityMeasure_haarField N L
  have hmeas : Measurable fun x : (↥Y → SU N) × Field (Torus L) (SU N) => replace L Y x.1 x.2 :=
    (continuous_replace L Y).measurable
  refine ⟨hmeas, ?_⟩
  symm
  refine Measure.pi_eq fun s hs => ?_
  set J : Finset (Link (Torus L)) := Finset.univ.image fun f : ↥Y => projLink L f.1 with hJ
  have hpre : (fun x : (↥Y → SU N) × Field (Torus L) (SU N) => replace L Y x.1 x.2) ⁻¹'
      (Set.univ.pi s) = (Set.univ.pi fun f : ↥Y => s (projLink L f.1)) ×ˢ
        (Set.univ.pi fun e => if e ∈ J then Set.univ else s e) := by
    ext ⟨u, U⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun f => ?_, fun e => ?_⟩
      · have := h (projLink L f.1)
        rwa [replace_proj hinj] at this
      · by_cases he : e ∈ J
        · simp [he]
        · simp only [he, if_false]
          have := h e
          rwa [replace_of_not u U e fun f hf => he (Finset.mem_image.2 ⟨f, Finset.mem_univ _, hf⟩)]
            at this
    · rintro ⟨h1, h2⟩ e
      by_cases he : e ∈ J
      · obtain ⟨f, -, rfl⟩ := Finset.mem_image.1 he
        rw [replace_proj hinj]
        exact h1 f
      · have := h2 e
        simp only [he, if_false] at this
        rwa [replace_of_not u U e fun f hf => he (Finset.mem_image.2 ⟨f, Finset.mem_univ _, hf⟩)]
  rw [Measure.map_apply (continuous_replace L Y).measurable (MeasurableSet.univ_pi hs), hpre,
    Measure.prod_prod]
  unfold haarY haarField
  rw [Measure.pi_pi, Measure.pi_pi]
  have e1 : ∏ e, haarSU N (if e ∈ J then Set.univ else s e) = ∏ e ∈ Jᶜ, haarSU N (s e) := by
    rw [← Finset.prod_mul_prod_compl J, Finset.prod_eq_one (s := J), one_mul]
    · exact Finset.prod_congr rfl fun e he => by simp [Finset.mem_compl.1 he]
    · intro e he; simp [he]
  have e2 : ∏ f : ↥Y, haarSU N (s (projLink L f.1)) = ∏ e ∈ J, haarSU N (s e) := by
    rw [hJ, Finset.prod_image]
    intro f _ f' _ h
    exact Subtype.ext (projLink_injOn hinj (fst_mem_plaqPoints f.2) (fst_mem_plaqPoints f'.2) h)
  rw [e1, e2, Finset.prod_mul_prod_compl]

end YMFlow.M1.Marginal
