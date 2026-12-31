module

public import SigmaModel.Proofs.Tilt.Intermediate.Linear
public import SigmaModel.Proofs.Tilt.LargeComponents.Steps
public import SigmaModel.Proofs.Tilt.LargeComponents.Sums

/-!
# Failures which touch a specified block (P2:L5584–5587)
Apply the recorded failure estimate to singleton connected sets.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory SigmaModel.Compact SigmaModel.Stiff
  SigmaModel.Tilt
open scoped ENNReal

namespace SigmaModel.TiltIntermediate

open TiltLargeComponents

variable {s : Schedule} {hs : s.Valid} {D : Chain s hs}

/-- The union over singleton tests is measurable. -/
theorem measurableSet_touchesFailure (l : Fin s.J) (y : s.LevelSite true l.succ) :
    MeasurableSet (touchesFailure D l y) := by
  classical
  let := (D.steps true l).order
  let d := (D.steps true l).data
  have hword (j : (s.grid hs true l).TestLabel) :
      MeasurableSet {w : d.Word | j ∈ w.1.failures} :=
    MovesMixture.measurableSet_sigma_iff.mpr fun w => MeasurableSet.const (j ∈ w.failures)
  have hdraw := PathSumAsm.measurable_draw (D := D) l
  have hleft : Measurable fun ω : DescentSample D => (ω.2 l).1.1.2 :=
    measurable_snd.comp (measurable_fst.comp (measurable_fst.comp hdraw))
  have hright : Measurable fun ω : DescentSample D => (ω.2 l).1.2.2 :=
    measurable_snd.comp (measurable_snd.comp (measurable_fst.comp hdraw))
  have heq : touchesFailure D l y = ⋃ j : (s.grid hs true l).TestLabel,
      (if y ∈ (d.rules j).patch then
        ((fun ω : DescentSample D => (ω.2 l).1.1.2) ⁻¹' {w : d.Word | j ∈ w.1.failures}) ∪
          ((fun ω : DescentSample D => (ω.2 l).1.2.2) ⁻¹' {w : d.Word | j ∈ w.1.failures})
      else ∅) := by
    ext ω
    simp only [touchesFailure, drawFailures, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_union]
    refine exists_congr fun j => ?_
    by_cases h : y ∈ ((D.steps true l).data.rules j).patch <;>
      simp [d, h, Set.mem_ofPred_eq]
  rw [heq]
  exact MeasurableSet.iUnion fun j => by
    split
    · exact (hleft (hword j)).union (hright (hword j))
    · exact MeasurableSet.empty

theorem touchesFailure_le (Q : Measure (DescentSample D)) (l : Fin s.J)
    (y : s.LevelSite true l.succ) :
    Q (touchesFailure D l y) ≤ ∑ B ∈ exSets D l y 0, Q (failsAt D l B) := by
  classical
  refine (measure_mono (t := ⋃ B ∈ exSets D l y 0, failsAt D l B) ?_).trans
    (measure_biUnion_finset_le _ _)
  rintro ω ⟨j, hj, hy⟩
  let := (D.steps true l).order
  simp only [Set.mem_iUnion]
  refine ⟨{j}, ?_, Finset.singleton_subset_iff.mpr hj⟩
  have hconn : Hist.connected (D.steps true l).data.rules {j} := by
    refine ⟨Finset.singleton_nonempty _, ?_⟩
    intro x hx z hz
    rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hz]
  simp only [exSets, connectedTouching, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.card_singleton, and_true]
  exact ⟨hconn, j, Finset.mem_singleton_self _, hy⟩

/-- The recorded singleton estimate for a family of anchors, applied with any injective
subfamily of anchors. -/
@[expose] def RecordedFailureBound {α : Type} (k : Fin (s.J+1)) (c KL : ℝ)
    (π : α → Measure (RecordsFrom D k × RecordsFrom D k)) : Prop :=
  ∀ (A : Type) [Fintype A] [DecidableEq A], 0 < Fintype.card A →
    ∀ (prescr : A → ∀ t : {t : Fin s.J // k ≤ t.castSucc},
        Finset (s.grid hs true t.val).TestLabel)
      (N : {t : Fin s.J // k ≤ t.castSucc} → ℕ) (d : ℕ) (p : A → α),
      (∀ x t, (prescr x t).card = N t) →
      (∀ x, (Finset.univ.filter fun y : A =>
        x ≠ y ∧ ∃ t, (prescr x t ∩ prescr y t).Nonempty).card ≤ d) →
      Function.Injective p →
      (∑ x, (π (p x)).real {z | ∀ t, prescr x t ⊆
          recordFailures D t.val (z.1 t) ∪ recordFailures D t.val (z.2 t)}) /
          Fintype.card A ≤
        Real.exp (-c * ∑ t, D.b t.val.val*N t) +
          2^(∑ t, N t)*Real.sqrt ((1+(d : ℝ))*KL / Fintype.card A)

/-- Uniform bound on the averaged measure of the failure event at one offset. -/
theorem failure_probability {r : Cal.Rules} (hCI : r.ChainInput D) {C' : ℝ} {P' : ℕ}
    (hex : CountBounds r C' P') (hL : 0 < s.L) (c ε KL η : ℝ)
    (k : Fin (s.J+1)) (l : Fin s.J) (hl : k ≤ l.castSucc)
    (Mmax : ℕ) (hM : ⌈C'*(1+Real.log (D.b l.val))^P'⌉₊ ≤ Mmax)
    (hmain : (2 : ℝ) * (⌈C'*(1+Real.log (D.b l.val))^P'⌉₊ : ℝ)^2 *
      Real.exp (-c*D.b l.val) ≤ Real.exp (-(c/2)*D.b l.val))
    (herr : ((2*Mmax^2 : ℕ) : ℝ) * (2 * Real.sqrt ((1+
      (((2*(Mmax+Mmax)+1)^2 : ℕ) : ℝ))*ε)) ≤ η)
    (G : Finset (s.LevelSite true (Fin.last s.J))) (hG : 0 < G.card)
    (π : G → Measure (RecordsFrom D k × RecordsFrom D k))
    (Q : G → Measure (DescentSample D)) [∀ x, IsFiniteMeasure (Q x)]
    (hfail : RecordedFailureBound k c KL π)
    (hev : ∀ (x : G) (B : Finset (s.grid hs true l).TestLabel),
      π x {z | ∀ t : {t : Fin s.J // k ≤ t.castSucc},
          Function.update (β := fun t => Finset (s.grid hs true t).TestLabel)
            (fun _ => ∅) l B t.val ⊆
          recordFailures D t.val (z.1 t) ∪ recordFailures D t.val (z.2 t)} =
        Q x (failsAt D l B))
    (hKL0 : 0 ≤ KL) (hε : 0 ≤ ε) (hKL : KL ≤ ε * G.card) (a : Site 0 0) :
    (∑ x : G, Q x (touchesFailure D l (placed s.L (s.J-l.succ.val) x.val a))) /
        (G.card : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (-(c/2)*D.b l.val) + η) := by
  let M := ⌈C'*(1+Real.log (D.b l.val))^P'⌉₊
  let dd := (2*(Mmax+Mmax)+1)^2
  let v := Real.exp (-c*D.b l.val)
  let err := 2 * Real.sqrt ((1+(dd : ℝ))*ε)
  have hGR : (0:ℝ) < G.card := by exact_mod_cast hG
  have hterm : ∑ x : G, ∑ B ∈ exSets D l (placed s.L (s.J-l.succ.val) x.val a) 0,
      Q x (failsAt D l B) ≤ ENNReal.ofReal (((2*M^2 : ℕ) : ℝ) * ((G.card : ℝ) * (v+err))) := by
    have hh := anchor_sum hCI hex hL l 0 Mmax hM a G Q ((G.card : ℝ) * (v+err))
    simp only [Nat.zero_add, mul_one, pow_one] at hh
    refine hh fun G' B hB hdeg => ?_
    have hKL' : KL ≤ ε * Fintype.card G := by simpa only [Fintype.card_coe] using hKL
    have h := family_bound (fun t => D.b t.val) c ε KL k l hl 0 dd π Q hfail hev hKL0 hε
      hKL' G' B hB (by simpa only [dd, Nat.zero_add, mul_one] using hdeg)
    simpa only [v, err, Fintype.card_coe, Nat.zero_add, Nat.cast_zero, zero_add, mul_one,
      pow_one] using h
  have hM' : ((2*M^2 : ℕ) : ℝ) ≤ (2*Mmax^2 : ℕ) := by
    exact_mod_cast Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hM 2)
  have hscalar : ((2*M^2 : ℕ) : ℝ) * ((G.card : ℝ) * (v+err)) ≤
      (G.card : ℝ) * (Real.exp (-(c/2)*D.b l.val) + η) := by
    rw [mul_left_comm, mul_add]
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hGR.le
    · simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, v, M] using hmain
    · exact (mul_le_mul_of_nonneg_right hM' (by dsimp [err]; positivity)).trans herr
  refine (ENNReal.div_le_div_right (Finset.sum_le_sum fun x _ =>
    touchesFailure_le (Q x) l _) _).trans ?_
  refine (ENNReal.div_le_div_right (hterm.trans (ENNReal.ofReal_le_ofReal hscalar)) _).trans_eq ?_
  rw [ENNReal.ofReal_mul hGR.le, ENNReal.ofReal_natCast, mul_comm,
    ENNReal.mul_div_cancel_right (by exact_mod_cast hG.ne') (by simp)]

/-- The uniform entropy allowance makes its contribution no larger than the exponential
term throughout the finite strength range. -/
theorem failure_allowance (C' : ℝ) (hC' : 1 ≤ C') (P' : ℕ) (c b₀ U : ℝ)
    (hc : 0 < c) (hb₀ : 1 ≤ b₀)
    (hsmall : ∀ b ≥ b₀, Real.log (2 * (⌈C'*(1+Real.log b)^P'⌉₊ : ℝ)^2) ≤ c*b/2) :
    ∃ (Mmax : ℕ) (ε : ℝ), 0 < ε ∧ ∀ b ≥ b₀, b ≤ U →
      ⌈C'*(1+Real.log b)^P'⌉₊ ≤ Mmax ∧
      (2 : ℝ) * (⌈C'*(1+Real.log b)^P'⌉₊ : ℝ)^2 * Real.exp (-c*b) ≤
        Real.exp (-(c/2)*b) ∧
      ((2*Mmax^2 : ℕ) : ℝ) * (2 * Real.sqrt ((1+
        (((2*(Mmax+Mmax)+1)^2 : ℕ) : ℝ))*ε)) ≤ Real.exp (-(c/2)*b) := by
  let Mmax := ⌈C'*(1+Real.log (max 1 U))^P'⌉₊
  let dd := (2*(Mmax+Mmax)+1)^2
  let W := ((2*Mmax^2 : ℕ) : ℝ) * 2
  let η := Real.exp (-(c/2)*U)
  have hW : 0 ≤ W := by dsimp [W]; positivity
  obtain ⟨ε, hε, hsqrt⟩ := exists_tolerance η W (Real.exp_pos _) hW dd
  refine ⟨Mmax, ε, hε, fun b hb hbU => ?_⟩
  have hb1 := hb₀.trans hb
  have hM := (step_numbers C' hC' P' c b₀ hc hsmall b b U hb1 hb le_rfl hbU 0).1
  refine ⟨hM, ?_, ?_⟩
  · let N := (2 : ℝ) * (⌈C'*(1+Real.log b)^P'⌉₊ : ℝ)^2
    have hMpos : (0:ℝ) < (⌈C'*(1+Real.log b)^P'⌉₊ : ℝ) := by
      have hlog := Real.log_nonneg hb1
      exact Nat.cast_pos.mpr (Nat.ceil_pos.mpr
        (mul_pos (zero_lt_one.trans_le hC') (pow_pos (by linarith) _)))
    have hN : 0 < N := by dsimp [N]; positivity
    change N * Real.exp (-c*b) ≤ _
    conv_lhs => rw [← Real.exp_log hN, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hh := hsmall b hb
    change Real.log N ≤ _ at hh
    linarith
  · change _ * (2*Real.sqrt ((1+(dd:ℝ))*ε)) ≤ _
    rw [← mul_assoc, hsqrt]
    refine le_trans ?_ (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hbU (by linarith)))
    change W * (η/(W+1)) ≤ η
    rw [mul_comm W, div_mul_eq_mul_div, mul_div_assoc]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (div_le_one_of_le₀ (by linarith) (by linarith))

end SigmaModel.TiltIntermediate
