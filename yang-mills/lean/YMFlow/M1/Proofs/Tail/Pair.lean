module

public import YMFlow.M1.Statements.FlowBounds
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# The lower bound of the partition function by pairing `U` with `U⁻¹` (helper of Tail, Step 1)

If `ι` preserves `μ` and the set `B`, and `h(x) + h(ιx) ≤ 2K` on `B`, then
`∫ e^{-h} dμ ≥ μ(B) e^{-K}`: on `B`, `e^{-h} + e^{-h∘ι} ≥ 2 e^{-(h + h∘ι)/2} ≥ 2e^{-K}`, and the two
integrals over `B` are equal. Also: the linkwise inversion preserves the product Haar measure, and
the product Haar measure of `{|U_e| ≤ r for all e}`.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace YMFlow.M1.Tail

open YMFlow

theorem exp_pair (a b : ℝ) : 2 * Real.exp (-((a + b) / 2)) ≤ Real.exp (-a) + Real.exp (-b) := by
  have hu : Real.exp (-a) = Real.exp (-(a / 2)) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hv : Real.exp (-b) = Real.exp (-(b / 2)) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have huv : Real.exp (-((a + b) / 2)) = Real.exp (-(a / 2)) * Real.exp (-(b / 2)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hu, hv, huv]
  nlinarith [sq_nonneg (Real.exp (-(a / 2)) - Real.exp (-(b / 2)))]

theorem pair_lower {α : Type*} [MeasurableSpace α] (μ : Measure α) {ι : α → α} (hι : Measurable ι)
    (hmap : μ.map ι = μ) {B : Set α} (hB : MeasurableSet B) (hιB : ι ⁻¹' B = B) {h : α → ℝ}
    (hh : Measurable h) {K : ℝ} (hK : ∀ x ∈ B, h x + h (ι x) ≤ 2 * K) :
    μ B * ENNReal.ofReal (Real.exp (-K)) ≤ ∫⁻ x, ENNReal.ofReal (Real.exp (-h x)) ∂μ := by
  set f : α → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.exp (-h x)) with hf
  have hfm : Measurable f := ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp hh.neg)
  have hI : ∫⁻ x in B, f (ι x) ∂μ = ∫⁻ x in B, f x ∂μ := by
    conv_rhs => rw [← hmap]
    rw [setLIntegral_map hB hfm hι, hιB]
  have h2 : (2 : ℝ≥0∞) * (μ B * ENNReal.ofReal (Real.exp (-K))) ≤ 2 * ∫⁻ x in B, f x ∂μ := by
    calc (2 : ℝ≥0∞) * (μ B * ENNReal.ofReal (Real.exp (-K)))
        = ∫⁻ _x in B, ENNReal.ofReal (2 * Real.exp (-K)) ∂μ := by
          rw [setLIntegral_const, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
          ring
      _ ≤ ∫⁻ x in B, (f x + f (ι x)) ∂μ := by
          refine setLIntegral_mono (hfm.add (hfm.comp hι)) fun x hx => ?_
          simp only [hf]
          rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
          apply ENNReal.ofReal_le_ofReal
          calc 2 * Real.exp (-K) ≤ 2 * Real.exp (-((h x + h (ι x)) / 2)) := by
                gcongr; linarith [hK x hx]
            _ ≤ _ := exp_pair _ _
      _ = 2 * ∫⁻ x in B, f x ∂μ := by
          rw [lintegral_add_left hfm, hI, two_mul]
  have h3 : μ B * ENNReal.ofReal (Real.exp (-K)) ≤ ∫⁻ x in B, f x ∂μ :=
    (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).mp h2
  exact h3.trans (setLIntegral_le_lintegral B f)

variable {N : ℕ}

/-- The linkwise inversion `U ↦ U⁻¹`. -/
def invField {L : ℕ+} (U : Field (Torus L) (SU N)) : Field (Torus L) (SU N) := fun e => (U e)⁻¹

theorem measurable_invField (L : ℕ+) : Measurable (invField (N := N) (L := L)) :=
  measurable_pi_lambda _ fun e => (measurable_pi_apply e).inv

theorem map_invField (hinv : (haarSU N).map (·⁻¹) = haarSU N) (L : ℕ+) :
    (haarField L).map (invField (N := N) (L := L)) = haarField L := by
  haveI := isProbabilityMeasure_haarSU N
  have : ∀ _e : Link (Torus L), SigmaFinite ((haarSU N).map (·⁻¹)) := fun _ => by
    rw [hinv]; infer_instance
  unfold haarField
  have h := Measure.pi_map_pi (μ := fun _ : Link (Torus L) => haarSU N)
    (f := fun _ (V : SU N) => V⁻¹) (fun _ => measurable_inv.aemeasurable)
  simp only [hinv] at h
  exact h

/-- The fields with `|U_e| ≤ r` for every link. -/
def smallSet (L : ℕ+) (r : ℝ) : Set (Field (Torus L) (SU N)) := {U | ∀ e, absSU (U e) ≤ r}

theorem smallSet_eq (L : ℕ+) (r : ℝ) :
    smallSet (N := N) L r = Set.univ.pi fun _ => {V : SU N | absSU V ≤ r} := by
  ext U; simp [smallSet]

theorem haarField_smallSet (L : ℕ+) (r : ℝ) :
    haarField L (smallSet (N := N) L r) =
      haarSU N {V : SU N | absSU V ≤ r} ^ Fintype.card (Link (Torus L)) := by
  haveI := isProbabilityMeasure_haarSU N
  rw [smallSet_eq, haarField, Measure.pi_pi]
  simp

end YMFlow.M1.Tail
