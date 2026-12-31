module

public import YMFlow.M1.Proofs.LinkRP.Fix

/-!
# LinkRP: `Ξ` preserves the Haar product, and the gauge fixed integral (note:2009)
-/

public section

namespace YMFlow.M1.LinkRP

open YMFlow MeasureTheory

variable {N : ℕ} {L : ℕ+} {h : ℕ}

theorem measurable_gfix (h : ℕ) (y : Pt (Torus L)) :
    Measurable fun U : Field (Torus L) (SU N) => gfix h U y := by
  classical
  by_cases h1 : (y 3).val = 2 * h - 1
  · have e : (fun U : Field (Torus L) (SU N) => gfix h U y) = fun U => (U (y, 3))⁻¹ := by
      funext U
      rw [gfix, if_pos h1]
    rw [e]
    exact (continuous_inv.measurable).comp (measurable_pi_apply _)
  · by_cases h2 : (y 3).val = h
    · have e : (fun U : Field (Torus L) (SU N) => gfix h U y) = fun U => U (y - unit 3, 3) := by
        funext U
        rw [gfix, if_neg h1, if_pos h2]
      rw [e]
      exact measurable_pi_apply (X := fun _ : Link (Torus L) => SU N)
        ((y - unit 3, (3 : Dir)) : Link (Torus L))
    · have e : (fun U : Field (Torus L) (SU N) => gfix h U y) = fun _ => 1 := by
        funext U
        rw [gfix, if_neg h1, if_neg h2]
      rw [e]
      exact measurable_const

theorem measurable_Theta (h : ℕ) :
    Measurable fun U : Field (Torus L) (SU N) => Theta h U := by
  classical
  refine measurable_pi_lambda _ fun e => ?_
  by_cases he : e ∈ YMFlow.LinkRP.PlusLinks L h ∨ e ∈ MinusLinks L h
  · simp only [Theta, he, if_true]
    exact measurable_pi_apply _
  · simp only [Theta, he, if_false]
    exact measurable_const

theorem Xi_measurePreserving (hInv : _root_.YMFlow.Facts.Haar.InvStmt N) (hL : (L : ℕ) = 2 * h)
    (hh : 2 ≤ h) :
    MeasurePreserving (Xi h) (haarField (N := N) L) (haarField L) := by
  classical
  haveI := isProbabilityMeasure_haarSU N
  let φ : Link (Torus L) → (Link (Torus L) → SU N) → SU N → SU N := fun e U v =>
    if e ∈ MinusLinks L h then gfix h U e.1 * v * (gfix h U e.tgt)⁻¹ else v
  have hmeas : ∀ (g : SU N), Measurable fun v : SU N => g * v := fun g =>
    (continuous_const.mul continuous_id).measurable
  have hmeas' : ∀ (g : SU N), Measurable fun v : SU N => v * g := fun g =>
    (continuous_id.mul continuous_const).measurable
  have key := skew_pi (ι := Link (Torus L)) (fun e => e ∈ Cs L h) φ ?_ ?_ ?_
  · have e : (Xi h : Field (Torus L) (SU N) → Field (Torus L) (SU N)) =
        fun U e => if e ∈ Cs L h then U e else φ e U (U e) := by
      funext U e
      by_cases hC : e ∈ Cs L h
      · have hM : e ∉ MinusLinks L h := hC.2
        simp [Xi, hC, hM]
      · simp [Xi, hC, φ, gaugeAct]
    rw [e]
    exact key
  · intro e
    by_cases hM : e ∈ MinusLinks L h
    · simp only [φ, hM, if_true]
      exact (((measurable_gfix h e.1).comp measurable_fst).mul measurable_snd).mul
        (((measurable_gfix h e.tgt).comp measurable_fst).inv)
    · simp only [φ, hM, if_false]
      exact measurable_snd
  · intro e U U' hU
    simp only [φ, gfix_dep hL hh hU]
  · intro e U
    by_cases hM : e ∈ MinusLinks L h
    · simp only [φ, hM, if_true]
      have h1 : MeasurePreserving (fun v : SU N => gfix h U e.1 * v) (haarSU N) (haarSU N) :=
        ⟨hmeas _, hInv.1 _⟩
      have h2 : MeasurePreserving (fun v : SU N => v * (gfix h U e.tgt)⁻¹) (haarSU N) (haarSU N) :=
        ⟨hmeas' _, hInv.2.1 _⟩
      exact h2.comp h1
    · simp only [φ, hM, if_false]
      exact MeasurePreserving.id _

/-- Gauge fixing: the integral of a gauge invariant function is the integral of its restriction to the
fields with value one at the crossing links. -/
theorem integral_gaugefix (hInv : _root_.YMFlow.Facts.Haar.InvStmt N) (hL : (L : ℕ) = 2 * h)
    (hh : 2 ≤ h) {I : Field (Torus L) (SU N) → ℝ} (hIm : Measurable I)
    (hI : ∀ g U, I (gaugeAct g U) = I U) :
    ∫ U, I U ∂(haarField L) = ∫ U, I (Theta h U) ∂(haarField L) := by
  have hmp := Xi_measurePreserving (L := L) hInv hL hh
  have h1 : ∀ U : Field (Torus L) (SU N), I U = I (Theta h (Xi h U)) := fun U => by
    rw [← gauge_eq_Theta_Xi hL hh, hI]
  calc ∫ U, I U ∂(haarField L) = ∫ U, (fun W => I (Theta h W)) (Xi h U) ∂(haarField L) :=
        integral_congr_ae (Filter.Eventually.of_forall h1)
    _ = ∫ W, I (Theta h W) ∂(haarField (N := N) L) := by
        have := integral_map (μ := haarField (N := N) L) (φ := Xi h) (f := fun W => I (Theta h W))
          hmp.measurable.aemeasurable (hIm.comp (measurable_Theta h)).aestronglyMeasurable
        rw [hmp.map_eq] at this
        exact this.symm

end YMFlow.M1.LinkRP
