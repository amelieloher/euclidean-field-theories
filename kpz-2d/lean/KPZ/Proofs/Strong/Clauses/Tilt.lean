module

public import KPZ.Statements.Strong.Clauses.Tilt
import KPZ.Proofs.Sec09b.Tilt.Removal
import KPZ.Proofs.Sec09b.Tilt.Geometry
import KPZ.Proofs.Sec08.Rough.Height
import KPZ.Proofs.Closed.IntervalTiltBounds
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! # Paper 2, Lemma 6.2 (one interval seen from the others), with the bound on `log Ξ_j`

"The ratio" (`paper-strong/sections/06-upper.tex:142`): `Ξ_j` is the product of the ratios of at
most two removals, and Lemma 4.4 (`Removal.partRatio`, through `TiltProof.log_ratio_bound`)
bounds the `p`-th moment of the logarithm of each. The argument is the bound `hb'` inside the proof
of `TiltProof.centred_interval_bound` (`Proofs/Sec09b/Tilt/CentredRatio.lean`), copied here.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.Strong

open TiltProof

/-- **Lemma 6.2 of paper 2**, the bound `‖log Ξ_j‖_p ≤ C(p)`. -/
public theorem intervalTiltRatio : IntervalTiltRatio.Stmt := by
  intro η C₀ hC₀
  obtain ⟨B, hB, hratio⟩ := log_ratio_bound η C₀ hC₀
  refine ⟨fun p => 2 * (p * B ^ (1 / p)), ?_⟩
  intro Ω _ P _ ξ hξ d v hw s hs n j hj p hp X
  let t : ℝ := n * s
  let a : ℝ := j * s
  let b : ℝ := (j + 1) * s
  let F := twoEndedHeight η d v ξ 0 t 0 0
  let I := Icc 1 (t - 1)
  let E := endsRemovedSet t a b
  let U := p * B ^ (1 / p)
  let D' := logMass η d v ξ t I - logMass η d v ξ t E
  have hpn : 1 ≤ ENNReal.ofReal p := by simpa using hp
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have ht : 4 ≤ t := hs.trans (le_mul_of_one_le_left (by linarith : 0 ≤ s)
    (by exact_mod_cast Nat.one_le_of_lt hj))
  have hD : X =ᵐ[P] D' := by
    have hh := Rough.height_ae_eq_log_mass (η := η) hw.d_pos hw.v_pos.le le_top
      hξ.toIsWhiteNoise (by linarith : 0 + 2 ≤ t) 0 0
    filter_upwards [hh] with ω hω
    have hf : F ω = logMass η d v ξ t I ω := by simpa only [zero_add] using hω
    change F ω - logMass η d v ξ t E ω = logMass η d v ξ t I ω - logMass η d v ξ t E ω
    rw [hf]
  have hb : eLpNorm D' (ENNReal.ofReal p) P ≤ ENNReal.ofReal (2 * U) := by
    by_cases hn : 2 ≤ n
    · obtain ⟨r, hr, _, hrr⟩ := partition_removal_windows hs hj hn
      let J (i : Fin 2) := middleHalf (r i - 2) (r i + 2)
      let I' := I \ J 0
      have hI' : MeasurableSet I' := measurableSet_Icc.diff measurableSet_Icc
      have hIb : Bornology.IsBounded I := Metric.isBounded_Icc _ _
      have hI'b : Bornology.IsBounded I' := hIb.subset sdiff_subset
      have he : E = I' \ J 1 := by
        change endsRemovedSet t a b = I' \ J 1
        rw [endsRemoved_eq_windows r hrr]
        change I \ (⋃ i, J i) = (I \ J 0) \ J 1
        have hJ : (⋃ i, J i) = J 0 ∪ J 1 := by
          ext u
          rw [mem_iUnion, mem_union]
          constructor
          · rintro ⟨i, hi⟩
            fin_cases i
            · exact Or.inl hi
            · exact Or.inr hi
          · rintro (h | h)
            · exact ⟨0, h⟩
            · exact ⟨1, h⟩
        rw [hJ, sdiff_sdiff]
      have h₀ := (hratio Ω P ξ hξ d v hw t (by linarith) I measurableSet_Icc hIb
        (r 0) (hr 0).1 (hr 0).2 p hp).2
      have h₁ := (hratio Ω P ξ hξ d v hw t (by linarith) I' hI' hI'b
        (r 1) (hr 1).1 (hr 1).2 p hp).2
      have hsplit : D' = (logMass η d v ξ t I - logMass η d v ξ t I') +
          (logMass η d v ξ t I' - logMass η d v ξ t (I' \ J 1)) := by
        dsimp only [D']
        rw [he]
        abel
      rw [hsplit]
      exact (eLpNorm_add_le hpn).trans (by
        rw [two_mul, ENNReal.ofReal_add hU hU]
        exact add_le_add h₀ h₁)
    · have hn' : n = 1 := by omega
      have hj' : j = 0 := by omega
      have he : E = I := by
        have ha : a = 0 := by simp [a, hj']
        have hbt : b = t := by simp [b, t, hn', hj']
        unfold E
        rw [ha, hbt, endsRemoved_boundary]
      simp only [D', he, sub_self, eLpNorm_zero, zero_le]
  have hb' : eLpNorm X (ENNReal.ofReal p) P ≤ ENNReal.ofReal (2 * U) :=
    (eLpNorm_congr_ae hD).trans_le hb
  exact ⟨hb'.trans_lt ENNReal.ofReal_lt_top, hb'⟩

/-- **Lemma 6.2 of paper 2**, all its clauses. -/
public theorem intervalTiltPaper : IntervalTiltPaper.Stmt :=
  ⟨intervalTiltRatio, intervalTilt_bounds⟩

end KPZ.Strong
