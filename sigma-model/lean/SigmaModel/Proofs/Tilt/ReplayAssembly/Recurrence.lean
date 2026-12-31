module

public import SigmaModel.Proofs.Tilt.ReplayAssembly.Draws
public import SigmaModel.Statements.Tilt.Chord

/-!
# The deterministic part of the assembly of `TiltReplay`
-/

@[expose] public section

open MeasureTheory ProbabilityTheory SigmaModel.Compact SigmaModel.Tilt SigmaModel.Hist
open scoped ENNReal

namespace SigmaModel.Tilt.ReplayAsm

variable {g : Grid} {n : ℕ} [LinearOrder g.TestLabel]

/-- The word without attempts. -/
def emptyWord (d : StepData g.X g.Y g.Y g.TestLabel n) : d.Word :=
  ⟨(∅, ⟨⟨0, Nat.succ_pos _⟩, fun i => i.elim0⟩), (fun _ => 0, fun i => i.elim0)⟩

theorem emptyWord_valid (d : StepData g.X g.Y g.Y g.TestLabel n) : (emptyWord d).Valid := by
  refine ⟨fun j hj => absurd hj (Finset.notMem_empty j), fun i => i.elim0, ?_⟩
  rfl

omit [LinearOrder g.TestLabel] in
theorem raw_eq_zero {φ : ℝ → ℝ} {y : g.Y} {x : g.X} (h : g.index x ≠ y) : g.Q φ y x = 0 := by
  unfold Grid.Q Grid.raw
  rw [ite_eq_right h, zero_div]

omit [LinearOrder g.TestLabel] in
theorem Q_le_one {φ : ℝ → ℝ} (hφ : IsBump φ) (y : g.Y) (x : g.X) : g.Q φ y x ≤ 1 := by
  have h0 := CompactGridFacts.raw_nonneg hφ g y
  exact div_le_one_of_le₀ (Finset.single_le_sum (fun z _ => h0 z) (Finset.mem_univ x))
    (Finset.sum_nonneg fun z _ => h0 z)

/-- What the coupling of the observations gives for one pair. -/
def NoiseClause (φ : ℝ → ℝ) (v v' : Config g.X n) (w w' : Config g.Y n) : Prop :=
  ∀ y, ∃ (u u' : Sph n) (O : Amb n →L[ℝ] Amb n),
    (u : Amb n) = hat (g.mean φ v y) ∧ (u' : Amb n) = hat (g.mean φ v' y) ∧
    (∀ w, ‖O w‖ = ‖w‖) ∧ O u = (u' : Amb n) ∧
    ‖O - ContinuousLinearMap.id ℝ (Amb n)‖ = dist u u' ∧
    (-1 < inner ℝ (u : Amb n) (u' : Amb n) → O = Bg.shortestRotation u u') ∧
    O (w y) = (w' y : Amb n)

/-- The chord estimate before any attempt. -/
theorem chord_initial (hChord : TiltChord.Stmt) (hn : 3 ≤ n) {φ : ℝ → ℝ} (hφ : IsBump φ)
    (hg : g.Legal) (d : StepData g.X g.Y g.Y g.TestLabel n) (h1 : d.block = g.index)
    (h2 : d.obsBlock = id) (h3 : ∀ j, (d.rules j).Local) {v v' : Config g.X n}
    {w w' : Config g.Y n} (hm : ∀ y, 1/2 ≤ ‖g.mean φ v y‖ ∧ 1/2 ≤ ‖g.mean φ v' y‖)
    (hO : NoiseClause φ v v' w w') (y : g.Y) :
    edist (w y) (w' y) ≤ ENNReal.ofReal (Real.sqrt (gain g φ v y * gain g φ v' y)) *
      ∑ x, ENNReal.ofReal (g.Q φ y x) * edist (v x) (v' x) := by
  choose u u' O a1 a2 a3 a4 a5 _ a7 using hO
  have h := hChord n hn φ hφ g hg d h1 h2 h3 v v' w w' u u'
    (fun y => ⟨(hm y).1, (hm y).2, a1 y, a2 y⟩) O a3 a4 a5 a7 (emptyWord d) (emptyWord d)
    (emptyWord_valid d) (emptyWord_valid d) y
  have hF : (emptyWord d).1.failures = ∅ := rfl
  have hr : ∀ r : State g.X g.Y n, runState r (emptyWord d).attempts = r := fun r => rfl
  simp only [hF, hr, Finset.empty_union, Finset.biUnion_empty, Finset.notMem_empty,
    ite_false, add_zero] at h
  rw [edist_dist]
  refine (ENNReal.ofReal_le_ofReal h).trans ?_
  rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _),
    ENNReal.ofReal_sum_of_nonneg fun x _ =>
      mul_nonneg (CompactGridFacts.Q_nonneg hφ g y x) dist_nonneg]
  refine le_of_eq (congrArg _ (Finset.sum_congr rfl fun x _ => ?_))
  rw [ENNReal.ofReal_mul (CompactGridFacts.Q_nonneg hφ g y x), edist_dist]

omit [LinearOrder g.TestLabel] in
theorem gain_le_two {φ : ℝ → ℝ} {v : Config g.X n} {y : g.Y} (h : 1/2 ≤ ‖g.mean φ v y‖) :
    0 ≤ gain g φ v y ∧ gain g φ v y ≤ 2 := by
  unfold gain
  refine ⟨inv_nonneg.mpr (norm_nonneg _), ?_⟩
  rw [inv_le_comm₀ (by linarith) (by norm_num)]
  linarith

omit [LinearOrder g.TestLabel] in
theorem block_le {φ : ℝ → ℝ} (hφ : IsBump φ) {v v' : Config g.X n} {y : g.Y} {e : ℝ≥0∞}
    (hm : 1/2 ≤ ‖g.mean φ v y‖ ∧ 1/2 ≤ ‖g.mean φ v' y‖)
    (h : e ≤ ENNReal.ofReal (Real.sqrt (gain g φ v y * gain g φ v' y)) *
      ∑ x, ENNReal.ofReal (g.Q φ y x) * edist (v x) (v' x)) :
    e ≤ 2 * ∑ x ∈ Finset.univ.filter (fun x => g.index x = y), edist (v x) (v' x) := by
  refine h.trans (mul_le_mul' ?_ ?_)
  · have h1 := gain_le_two hm.1
    have h2 := gain_le_two hm.2
    have : Real.sqrt (gain g φ v y * gain g φ v' y) ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]
      nlinarith [h1.1, h1.2, h2.1, h2.2]
    exact (ENNReal.ofReal_le_ofReal this).trans (by simp)
  · rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun x _ => ?_
    split_ifs with hx
    · calc _ ≤ 1 * edist (v x) (v' x) := by
            gcongr
            exact (ENNReal.ofReal_le_ofReal (Q_le_one hφ y x)).trans (by simp)
        _ = _ := one_mul _
    · rw [raw_eq_zero hx]; simp

/-- The discrepancy around `A` is at most three times the one of the children. -/
theorem discrepancy_le (d : StepData g.X g.Y g.Y g.TestLabel n) (A : Finset g.TestLabel)
    {v v' : Config g.X n} {w w' : Config g.Y n}
    (h : ∀ y, edist (w y) (w' y) ≤
      2 * ∑ x ∈ Finset.univ.filter (fun x => g.index x = y), edist (v x) (v' x)) :
    discrepancy d A (v,w) (v',w') ≤
      3 * ∑ x ∈ componentChildren d A, edist (v x) (v' x) := by
  unfold discrepancy
  have h1 : ∑ y ∈ componentPatch d A, edist (w y) (w' y) ≤
      2 * ∑ x ∈ componentChildren d A, edist (v x) (v' x) := by
    refine (Finset.sum_le_sum fun y _ => h y).trans ?_
    rw [← Finset.mul_sum]
    refine le_of_eq (congrArg _ ?_)
    unfold componentChildren
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_ite_eq]
  calc _ ≤ ∑ x ∈ componentChildren d A, edist (v x) (v' x) +
        2 * ∑ x ∈ componentChildren d A, edist (v x) (v' x) := by gcongr
    _ = _ := by ring

/-- The recurrence of the replay from the one of the words. -/
theorem recurrence {φ : ℝ → ℝ} (hφ : IsBump φ) (d : StepData g.X g.Y g.Y g.TestLabel n)
    {C B : ℝ} (hC : 1 ≤ C) (hB : 0 ≤ B) {v v' : Config g.X n} {w w' : Config g.Y n}
    (hm : ∀ y, 1/2 ≤ ‖g.mean φ v y‖ ∧ 1/2 ≤ ‖g.mean φ v' y‖)
    (h0 : ∀ y, edist (w y) (w' y) ≤
      ENNReal.ofReal (Real.sqrt (gain g φ v y * gain g φ v' y)) *
        ∑ x, ENNReal.ofReal (g.Q φ y x) * edist (v x) (v' x))
    (F : Finset g.TestLabel) (M : Finset g.TestLabel → ℝ≥0∞) (o o' : Config g.Y n) (y : g.Y)
    (h : edist (o y) (o' y) ≤ edist (w y) (w' y) + ∑ A ∈ connectedTouching d y,
      if A ⊆ F then ENNReal.ofReal (C^A.card*B) * M A * discrepancy d A (v,w) (v',w') else 0) :
    edist (o y) (o' y) ≤ ENNReal.ofReal (Real.sqrt (gain g φ v y * gain g φ v' y)) *
        (∑ x, ENNReal.ofReal (g.Q φ y x) * edist (v x) (v' x)) +
      ∑ A ∈ connectedTouching d y, if A ⊆ F then
        ENNReal.ofReal ((3*C)^A.card*B) * M A * ∑ x ∈ componentChildren d A, edist (v x) (v' x)
        else 0 := by
  refine h.trans (add_le_add (h0 y) (Finset.sum_le_sum fun A hA => ?_))
  split_ifs with hF
  swap
  · exact le_rfl
  have hd := discrepancy_le d A fun y => block_le hφ (hm y) (h0 y)
  have hcard : 1 ≤ A.card := by
    simp only [connectedTouching, Finset.mem_filter] at hA
    exact Finset.card_pos.mpr hA.2.1.1
  have h3 : ENNReal.ofReal (C^A.card*B) * 3 ≤ ENNReal.ofReal ((3*C)^A.card*B) := by
    have : (3:ℝ≥0∞) = ENNReal.ofReal 3 := by simp
    rw [this, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_pow]
    have h4 : (3:ℝ) ≤ 3^A.card := by
      calc (3:ℝ) = 3^1 := by norm_num
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) hcard
    have h5 : 0 ≤ C^A.card*B := by positivity
    nlinarith
  calc _ ≤ ENNReal.ofReal (C^A.card*B) * M A *
        (3 * ∑ x ∈ componentChildren d A, edist (v x) (v' x)) := by gcongr
    _ = (ENNReal.ofReal (C^A.card*B) * 3) * M A *
        ∑ x ∈ componentChildren d A, edist (v x) (v' x) := by ring
    _ ≤ _ := by gcongr

end SigmaModel.Tilt.ReplayAsm
