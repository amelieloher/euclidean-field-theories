module

public import SigmaModel.Proofs.Spin.Divergence.GoodEvent
public import SigmaModel.Proofs.Spin.Divergence.ScaleArithmetic
public import SigmaModel.Proofs.Spin.Prediction.PeriodScales

/-!
# True exceptional-set moment for divergence transfer
L3360–L3371. The input and output bond windows and the central parent chord
have a joint exceptional probability below any prescribed inverse power.
-/

public section

open MeasureTheory
open scoped ENNReal RealInnerProductSpace NNReal

namespace SigmaModel.SpinDivergence

open Bg SpinPredictionBounds SpinOutput
noncomputable section

@[expose] def transferBad {G H : Type} [AddCommGroup G] [AddCommGroup H] {n : ℕ}
    (T : Periods G) (T' : Periods H) (o O : Lattice) (r : ℕ) (S' : Finset Lattice)
    (b b' : ℝ) : Set (Config G n × Config H n) :=
  {p | ¬ (spinGood b 3 (spinRestrict T (spinWindow o (6*r)) p.1) ∧
    spinGood b' 3 (spinRestrict T' S' p.2) ∧
    ‖(p.1 (T.proj o) : Amb n) - p.2 (T'.proj O)‖ ≤ spinNoise b*Real.log b/3)}

theorem transferBad_measurable {G H : Type} [AddCommGroup G] [AddCommGroup H] {n : ℕ}
    (T : Periods G) (T' : Periods H) (o O : Lattice) (r : ℕ) (S' : Finset Lattice)
    (b b' : ℝ) : MeasurableSet (transferBad (n := n) T T' o O r S' b b') := by
  apply MeasurableSet.compl
  refine ((spinGood_measurable b 3).preimage (measurable_pi_iff.mpr fun y =>
    (measurable_pi_apply (T.proj y.1)).comp measurable_fst)).inter ?_
  refine ((spinGood_measurable b' 3).preimage (measurable_pi_iff.mpr fun y =>
    (measurable_pi_apply (T'.proj y.1)).comp measurable_snd)).inter ?_
  have hnorm : Measurable (fun p : Config G n × Config H n =>
      ‖(p.1 (T.proj o) : Amb n) - p.2 (T'.proj O)‖) := by fun_prop
  exact measurableSet_le hnorm measurable_const

theorem transferBad_measure {G H : Type} [AddCommGroup G] [AddCommGroup H] {n : ℕ}
    (T : Periods G) (T' : Periods H) (o O : Lattice) (r : ℕ) (S' : Finset Lattice)
    (b b' : ℝ) (hb : 0 < b) (hb' : 0 < b') (hl : 1 ≤ Real.log b) (hl' : 1 ≤ Real.log b')
    (μ : Measure (Config G n × Config H n)) (E E' : ℝ≥0∞)
    (h : ∀ e : EdgeOf G, μ {p | Real.log b/3 < Real.sqrt b * ‖T.diff p.1 e‖} ≤ E)
    (h' : ∀ e : EdgeOf H, μ {p | Real.log b'/3 < Real.sqrt b' * ‖T'.diff p.2 e‖} ≤ E')
    (hparent : μ {p | Real.log b/3 < Real.sqrt b *
      ‖(p.1 (T.proj o) : Amb n) - p.2 (T'.proj O)‖} ≤ E) :
    μ (transferBad T T' o O r S' b b') ≤
      ((spinBonds (spinWindow o (6*r))).card+1)*E + (spinBonds S').card*E' := by
  let A := {p : Config G n × Config H n |
    ¬ spinGood b 3 (spinRestrict T (spinWindow o (6*r)) p.1)}
  let B := {p : Config G n × Config H n | ¬ spinGood b' 3 (spinRestrict T' S' p.2)}
  let C := {p : Config G n × Config H n | Real.log b/3 < Real.sqrt b *
    ‖(p.1 (T.proj o) : Amb n) - p.2 (T'.proj O)‖}
  have he : transferBad T T' o O r S' b b' ⊆ (A ∪ C) ∪ B := by
    intro p hp
    change ¬ (_ ∧ _ ∧ _) at hp
    push Not at hp
    have hγ := Real.sqrt_pos.mpr hb
    by_cases hA : p ∈ A
    · exact Or.inl (Or.inl hA)
    by_cases hB : p ∈ B
    · exact Or.inr hB
    · have hx : spinNoise b*Real.log b/3 < ‖(p.1 (T.proj o) : Amb n)-p.2 (T'.proj O)‖ :=
        hp (not_not.mp hA) (not_not.mp hB)
      apply Or.inl
      apply Or.inr
      change _ < _
      rw [← show Real.sqrt b*(spinNoise b*Real.log b/3) = Real.log b/3 by
        unfold spinNoise; field_simp]
      exact mul_lt_mul_of_pos_left hx hγ
  have hA := bad_window_le μ (fun p => spinRestrict T (spinWindow o (6*r)) p.1) b hb hl E
    (restricted_bond_tail T (spinWindow o (6*r)) μ Prod.fst b E h)
  have hB := bad_window_le μ (fun p => spinRestrict T' S' p.2) b' hb' hl' E'
    (restricted_bond_tail T' S' μ Prod.snd b' E' h')
  calc
    _ ≤ μ ((A ∪ C) ∪ B) := measure_mono he
    _ ≤ μ (A ∪ C)+μ B := measure_union_le _ _
    _ ≤ (μ A+μ C)+μ B := add_le_add (measure_union_le _ _) le_rfl
    _ ≤ _ := by rw [add_mul,one_mul]; exact add_le_add (add_le_add hA hparent) hB

end

end SigmaModel.SpinDivergence
