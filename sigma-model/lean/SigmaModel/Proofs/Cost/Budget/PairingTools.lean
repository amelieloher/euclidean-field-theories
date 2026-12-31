module

public import SigmaModel.Proofs.Bg.Forms.Graph.SmoothFormDense
public import SigmaModel.Proofs.Bg.Forms.Classes.SmoothFormClass

/-! Linearity and measurability of conditional projected classes, used at L4915. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped InnerProductSpace ENNReal

namespace SigmaModel.CostBudget

open FormCalc

variable {ι : Type} [Fintype ι] {n p : ℕ}
variable {ν : Measure (Config ι n)}

/-- Two equal L² arrays have equal projected form classes. -/
theorem cls_congr_ae {W W' : Config ι n → Idx ι n p → ℝ}
    (h : (fun q => arr (W q)) =ᵐ[ν] fun q => arr (W' q)) :
    cls ν W = cls ν W' := by
  classical
  by_cases hm : MemLp (fun q => arr (W q)) 2 ν
  · have hm' := (memLp_congr_ae h).mp hm
    rw [cls, dite_eq_left hm, cls, dite_eq_left hm']
    congr 1
    apply Lp.ext
    exact hm.coeFn_toLp.trans (h.trans hm'.coeFn_toLp.symm)
  · have hm' : ¬ MemLp (fun q => arr (W' q)) 2 ν := fun h' => hm ((memLp_congr_ae h).mpr h')
    rw [cls, dite_eq_right hm, cls, dite_eq_right hm']

/-- Finite sums of L² fields commute with taking the projected form class. -/
theorem cls_finsetSum {J : Type} (S : Finset J) (W : J → Config ι n → Idx ι n p → ℝ)
    (h : ∀ j ∈ S, MemLp (fun q => arr (W j q)) 2 ν) :
    cls ν (fun q I => ∑ j ∈ S, W j q I) = ∑ j ∈ S, cls ν (W j) := by
  classical
  have he (q : Config ι n) :
      arr (fun I => ∑ j ∈ S, W j q I) = ∑ j ∈ S, arr (W j q) := by
    apply PiLp.ext
    intro I
    let e := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Idx ι n p => ℝ) I
    change _ = e (∑ j ∈ S, arr (W j q))
    simp [e, arr, Finset.mul_sum]
  have hm : MemLp (fun q => arr (fun I => ∑ j ∈ S, W j q I)) 2 ν := by
    simp_rw [he]
    exact memLp_finsetSum S h
  let f (j : J) : Lp (Arr ℝ ι n p) 2 ν :=
    if hj : j ∈ S then (h j hj).toLp _ else 0
  have hf : hm.toLp _ = ∑ j ∈ S, f j := by
    apply Lp.ext
    have hrep : ∀ j ∈ S, f j =ᵐ[ν] fun q => arr (W j q) := by
      intro j hj
      simpa only [f, dite_eq_left hj] using (h j hj).coeFn_toLp
    filter_upwards [hm.coeFn_toLp, Lp.coeFn_finsetSum S f,
      ae_all_iff.2 (fun j : S => hrep j j.property)] with q hq hq' hj
    rw [hq, he q, hq']
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl fun j hj' => (hj ⟨j, hj'⟩).symm
  rw [cls, dite_eq_left hm, hf, map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [f, dite_eq_left hj, cls, dite_eq_left (h j hj)]

/-- The zero array has zero projected class. -/
private theorem cls_zero : cls ν (0 : Config ι n → Idx ι n p → ℝ) = 0 := by
  change cls ν (fun _ _ => 0) = 0
  simpa using cls_finsetSum (ν := ν) (J := Unit) ∅ (fun _ => 0) (by simp)

/-- At zero speed, the graph projection keeps the whole input form. -/
theorem minPair_zero_speed [IsFiniteMeasure ν] (V : FormSp ℝ ν p) :
    (minPair (extGraph ℝ ν (fun _ => 0) p) V).fst = V := by
  have h : WithLp.toLp 2 (V, (0 : FormSp ℝ ν (p + 1))) ∈ extGraph ℝ ν (fun _ => 0) p := by
    let F : FormSp ℝ ν p → WithLp 2 (FormSp ℝ ν p × FormSp ℝ ν (p + 1)) :=
      fun W => WithLp.toLp 2 (W, 0)
    have hF : Continuous F :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.continuous.comp
        (continuous_id.prodMk continuous_const)
    have hclosed : IsClosed (F ⁻¹' (extGraph ℝ ν (fun _ => 0) p : Set _)) :=
      (Submodule.isClosed_topologicalClosure _).preimage hF
    have hd := Bg.SmoothFormDense.proof ℝ ι n p ν
    have hs : {W : FormSp ℝ ν p | ∃ a : Smooth ℝ ι n p, W = cls ν a.val} ⊆
        F ⁻¹' (extGraph ℝ ν (fun _ => 0) p : Set _) := by
      rintro _ ⟨a, rfl⟩
      have he : a.ext (fun _ => 0) = 0 := by
        funext q I
        simp [Smooth.ext]
      have ht := (Bg.SmoothFormClass.proof ℝ ι n p a (fun _ => 0)).2.2 ν
      rw [he, cls_zero] at ht
      exact ht.2.2
    exact closure_minimal hs hclosed (hd V)
  unfold minPair
  rw [Submodule.starProjection_eq_self_iff.mpr h]
  rfl

end SigmaModel.CostBudget
