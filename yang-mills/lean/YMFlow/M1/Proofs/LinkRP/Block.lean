module

public import YMFlow.M1.Proofs.LinkRP.Indep
public import YMFlow.M1.Proofs.LinkRP.Fix

/-!
# LinkRP: `0 ≤ ∫ f(U) f(U^R)` for a bounded measurable `f` of the links of `Λ_+`

The coordinates of `Λ_+` and of `Λ_-` are independent under the Haar product, and `U ↦ U^R` preserves it
(note:2015-2019, the square of the integral).
-/

public section

namespace YMFlow.M1.LinkRP

open YMFlow MeasureTheory ProbabilityTheory

variable {N : ℕ} {L : ℕ+} {h : ℕ}

theorem measurable_pull : Measurable fun U : Field (Torus L) (SU N) => (YMFlow.LinkRP.reflT L).pull U := by
  refine measurable_pi_lambda _ fun e => ?_
  simp only [pull_refl]
  by_cases he : e.2 = 3
  · simp only [he, if_true]
    exact (continuous_inv.measurable).comp (measurable_pi_apply _)
  · simp only [he, if_false]
    exact measurable_pi_apply _

theorem pull_congr_M (hL : (L : ℕ) = 2 * h) {U U' : Field (Torus L) (SU N)}
    (hU : ∀ e ∈ MinusLinks L h, U e = U' e) {e : Link (Torus L)}
    (he : e ∈ YMFlow.LinkRP.PlusLinks L h) :
    (YMFlow.LinkRP.reflT L).pull U e = (YMFlow.LinkRP.reflT L).pull U' e := by
  rw [pull_refl, pull_refl, hU _ (sig_P hL e he)]

theorem measurable_ext (S : Finset (Link (Torus L))) [DecidablePred (· ∈ S)] :
    Measurable fun w : S → SU N => (fun e => if h : e ∈ S then w ⟨e, h⟩ else (1 : SU N) :
      Field (Torus L) (SU N)) := by
  refine measurable_pi_lambda _ fun e => ?_
  by_cases he : e ∈ S
  · simp only [he, dif_pos]
    exact measurable_pi_apply _
  · simp only [he, dif_neg, not_false_eq_true]
    exact measurable_const

theorem indep_of_depends (S T : Finset (Link (Torus L))) (hdisj : Disjoint S T)
    {f g : Field (Torus L) (SU N) → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hfS : ∀ U U' : Field (Torus L) (SU N), (∀ e ∈ S, U e = U' e) → f U = f U')
    (hgT : ∀ U U' : Field (Torus L) (SU N), (∀ e ∈ T, U e = U' e) → g U = g U') :
    IndepFun f g (haarField L) := by
  classical
  haveI := isProbabilityMeasure_haarSU N
  have hind : iIndepFun (fun (e : Link (Torus L)) (U : Field (Torus L) (SU N)) => U e)
      (haarField L) :=
    iIndepFun_pi (μ := fun _ : Link (Torus L) => haarSU N) (X := fun _ => id)
      (fun _ => aemeasurable_id)
  have h2 := hind.indepFun_finset S T hdisj (fun e => measurable_pi_apply e)
  have ea : f = (fun w : S → SU N => f (fun e => if h : e ∈ S then w ⟨e, h⟩ else 1)) ∘
      fun (U : Field (Torus L) (SU N)) (i : S) => U i := by
    funext U
    refine hfS _ _ fun e he => ?_
    simp [he]
  have eb : g = (fun w : T → SU N => g (fun e => if h : e ∈ T then w ⟨e, h⟩ else 1)) ∘
      fun (U : Field (Torus L) (SU N)) (i : T) => U i := by
    funext U
    refine hgT _ _ fun e he => ?_
    simp [he]
  rw [ea, eb]
  exact h2.comp (hf.comp (measurable_ext S)) (hg.comp (measurable_ext T))

theorem block_nonneg (hInv : _root_.YMFlow.Facts.Haar.InvStmt N) (hL : (L : ℕ) = 2 * h)
    {f : Field (Torus L) (SU N) → ℝ} (hfm : Measurable f)
    (hdep : DependsOn f (YMFlow.LinkRP.PlusLinks L h)) :
    0 ≤ ∫ U, f U * f ((YMFlow.LinkRP.reflT L).pull U) ∂(haarField L) := by
  classical
  haveI := isProbabilityMeasure_haarSU N
  have hm2 : Measurable fun U : Field (Torus L) (SU N) => f ((YMFlow.LinkRP.reflT L).pull U) :=
    hfm.comp measurable_pull
  have h4 : IndepFun f (fun U => f ((YMFlow.LinkRP.reflT L).pull U)) (haarField L) := by
    refine indep_of_depends (Finset.univ.filter (· ∈ YMFlow.LinkRP.PlusLinks L h))
      (Finset.univ.filter (· ∈ MinusLinks L h)) ?_ hfm hm2 ?_ ?_
    · rw [Finset.disjoint_left]
      intro e he he'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he he'
      exact Set.disjoint_left.mp (disjoint_PM L h) he he'
    · intro U U' hU
      exact hdep _ _ fun e he => hU e (by simpa using he)
    · intro U U' hU
      exact hdep _ _ fun e he => pull_congr_M hL (fun e' he' => hU e' (by simpa using he')) he
  have h5 := h4.integral_mul_eq_mul_integral hfm.aestronglyMeasurable hm2.aestronglyMeasurable
  have h6 : ∫ U, f ((YMFlow.LinkRP.reflT L).pull U) ∂(haarField L) = ∫ U, f U ∂(haarField L) := by
    have hmp := pull_measurePreserving (L := L) hInv
    rw [← integral_map hmp.measurable.aemeasurable hfm.aestronglyMeasurable, hmp.map_eq]
  have h7 : ∫ U, f U * f ((YMFlow.LinkRP.reflT L).pull U) ∂(haarField L) =
      (∫ U, f U ∂(haarField L)) * ∫ U, f ((YMFlow.LinkRP.reflT L).pull U) ∂(haarField L) := h5
  rw [h7, h6]
  exact mul_self_nonneg _

end YMFlow.M1.LinkRP
