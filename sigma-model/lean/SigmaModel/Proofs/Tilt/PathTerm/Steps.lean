module

public import SigmaModel.Proofs.Tilt.PathTerm.Records
public import SigmaModel.Proofs.Tilt.PathTerm.Gains

/-!
# The weight of one path, step by step (for `TiltPathTerm`, P2:L5719–5726)

The weight of a path, times its chord at the fine end, is at most: the constants of the steps,
the endpoint chord with the margins, the gains of both runs along the ordinary steps, and the
indicator of the failures.
-/

public section

open MeasureTheory ProbabilityTheory SigmaModel.Compact SigmaModel.Stiff SigmaModel.Tilt
open scoped ENNReal

namespace SigmaModel.TiltPathTerm

variable {s : Schedule} {hs : s.Valid} {D : Chain s hs}

open Classical in
/-- The chord at the fine end of a path times the margins of its exceptional steps. -/
@[expose] noncomputable def chordMargins (lo hi : Fin (s.J+1)) (γ : BlockPath s hs)
    (ω : DescentSample D) : ℝ≥0∞ :=
  chordAt ω lo (γ.1 lo) *
    ∏ l ∈ stepsIn s lo hi, if γ.2 l = ∅ then 1 else (ω.2 l).2 (γ.2 l)

theorem measurable_chordMargins (lo hi : Fin (s.J+1)) (γ : BlockPath s hs) :
    Measurable (chordMargins (D := D) lo hi γ) := by
  classical
  have hfield : Measurable fun ω : DescentSample D => ω.1 lo :=
    (measurable_pi_apply (X := FieldPair s) lo).comp measurable_fst
  refine Measurable.mul ?_ (Finset.measurable_prod _ fun l _ => ?_)
  · exact ((measurable_pi_apply (γ.1 lo)).comp (measurable_fst.comp hfield)).edist
      ((measurable_pi_apply (γ.1 lo)).comp (measurable_snd.comp hfield))
  · by_cases h : γ.2 l = ∅
    · simp [h]
    · simp only [h, ite_false]
      exact (measurable_pi_apply (γ.2 l)).comp (measurable_snd.comp
        ((measurable_pi_apply (X := StepDraw D) l).comp measurable_snd))

private theorem stepWeight_ordinary (φ : ℝ → ℝ) (C : ℝ) (P : ℕ) (ω : DescentSample D)
    (l : Fin s.J) (γ : BlockPath s hs) (h : γ.2 l = ∅) :
    stepWeight φ C P ω l γ =
      ENNReal.ofReal ((s.grid hs true l).Q φ (γ.1 l.succ) (γ.1 l.castSucc)) *
        (ENNReal.ofReal (gain (s.grid hs true l) φ (ω.1 l.castSucc).1 (γ.1 l.succ)) ^ (1/2 : ℝ) *
          ENNReal.ofReal (gain (s.grid hs true l) φ (ω.1 l.castSucc).2 (γ.1 l.succ)) ^
            (1/2 : ℝ)) := by
  have key : ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b →
      ENNReal.ofReal (Real.sqrt (a*b)) * ENNReal.ofReal c =
        ENNReal.ofReal c * (ENNReal.ofReal a ^ (1/2 : ℝ) * ENNReal.ofReal b ^ (1/2 : ℝ)) := by
    intro a b c ha hb
    rw [Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg (mul_nonneg ha hb) (by norm_num),
      ENNReal.ofReal_mul ha, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), mul_comm]
  unfold stepWeight
  rw [ite_eq_left h]
  exact key _ _ _ (inv_nonneg.2 (norm_nonneg _)) (inv_nonneg.2 (norm_nonneg _))

/-- The weight of a path: `N l` is the number of labels at step `l`, `q l` the weight of an
ordinary step and `y` the blocks of the path. -/
theorem pathWeight_chord_le (φ : ℝ → ℝ) (C : ℝ) (P : ℕ) (lo hi : Fin (s.J+1))
    (γ : BlockPath s hs) (N : Fin s.J → ℕ) (q : Fin s.J → ℝ)
    (y : ∀ k : Fin (s.J+1), s.LevelSite true k)
    (hN : ∀ l, (γ.2 l).card = N l)
    (hb : ∀ l : Fin s.J, letI := (D.steps true l).order
      (D.steps true l).data.b = D.b l.val)
    (hq : ∀ l ∈ stepsIn s lo hi, N l = 0 →
      (s.grid hs true l).Q φ (γ.1 l.succ) (γ.1 l.castSucc) = q l)
    (hy : ∀ l ∈ stepsIn s lo hi, y l.succ = γ.1 l.succ)
    (ω : DescentSample D) (p : ℝ) (hp : 0 < p) :
    pathWeight φ C P lo hi ω γ ^ p * chordAt ω lo (γ.1 lo) ^ p ≤
      ((∏ l ∈ (stepsIn s lo hi).filter (fun l => N l = 0), ENNReal.ofReal (q l)) *
          ∏ l ∈ (stepsIn s lo hi).filter (fun l => ¬N l = 0),
            ENNReal.ofReal (C^N l * D.b l.val^P)) ^ p *
        (chordMargins lo hi γ ω ^ p *
          firstGain φ ((stepsIn s lo hi).filter fun l => N l = 0) y ω ^ (p/2) *
          secondGain φ ((stepsIn s lo hi).filter fun l => N l = 0) y ω ^ (p/2) *
          (recordedPrescribed D lo hi γ.2).indicator 1 ω) := by
  classical
  have hN0 : ∀ l, γ.2 l = ∅ ↔ N l = 0 := fun l => by rw [← hN l, Finset.card_eq_zero]
  by_cases hω : ω ∈ recordedPrescribed D lo hi γ.2
  swap
  · have hzero : pathWeight φ C P lo hi ω γ = 0 := by
      by_contra hne
      refine hω (mem_recordedPrescribed lo hi γ.2 ω fun l h1 h2 => ?_)
      have hl : l ∈ stepsIn s lo hi := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩
      have hs0 : stepWeight φ C P ω l γ ≠ 0 := Finset.prod_ne_zero_iff.mp hne l hl
      let := (D.steps true l).order
      by_cases he : γ.2 l = ∅
      · rw [he]; exact Finset.empty_subset _
      · by_contra hsub
        apply hs0
        unfold stepWeight
        rw [ite_eq_right he, ite_eq_right hsub]
    rw [hzero, ENNReal.zero_rpow_of_pos hp, zero_mul]
    exact zero_le
  rw [Set.indicator_of_mem hω, Pi.one_apply, mul_one]
  set I := (stepsIn s lo hi).filter (fun l => N l = 0) with hI
  set J := (stepsIn s lo hi).filter (fun l => ¬N l = 0) with hJ
  have hmarg : chordMargins lo hi γ ω =
      chordAt ω lo (γ.1 lo) * ∏ l ∈ J, (ω.2 l).2 (γ.2 l) := by
    unfold chordMargins
    congr 1
    rw [hJ, Finset.prod_filter]
    refine Finset.prod_congr rfl fun l _ => ?_
    by_cases h : N l = 0
    · simp [h, (hN0 l).2 h]
    · simp [h, mt (hN0 l).1 h]
  have hw : pathWeight φ C P lo hi ω γ ≤
      ((∏ l ∈ I, ENNReal.ofReal (q l)) * ∏ l ∈ J, ENNReal.ofReal (C^N l * D.b l.val^P)) *
        ((firstGain φ I y ω ^ (1/2 : ℝ) * secondGain φ I y ω ^ (1/2 : ℝ)) *
          ∏ l ∈ J, (ω.2 l).2 (γ.2 l)) := by
    have h1 : ∏ l ∈ I, stepWeight φ C P ω l γ = (∏ l ∈ I, ENNReal.ofReal (q l)) *
        (firstGain φ I y ω ^ (1/2 : ℝ) * secondGain φ I y ω ^ (1/2 : ℝ)) := by
      unfold firstGain secondGain
      rw [← ENNReal.prod_rpow_of_nonneg (by norm_num),
        ← ENNReal.prod_rpow_of_nonneg (by norm_num), ← Finset.prod_mul_distrib,
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun l hl => ?_
      obtain ⟨hl, h0⟩ := Finset.mem_filter.mp hl
      rw [stepWeight_ordinary φ C P ω l γ ((hN0 l).2 h0), hq l hl h0, hy l hl]
    have h2 : ∏ l ∈ J, stepWeight φ C P ω l γ ≤
        ∏ l ∈ J, ENNReal.ofReal (C^N l * D.b l.val^P) * (ω.2 l).2 (γ.2 l) := by
      refine Finset.prod_le_prod fun l hl => ?_
      have h0 := (Finset.mem_filter.mp hl).2
      let := (D.steps true l).order
      unfold stepWeight
      rw [ite_eq_right (mt (hN0 l).1 h0)]
      split_ifs
      · rw [hN l, hb l]
      · exact zero_le
    rw [Finset.prod_mul_distrib] at h2
    unfold pathWeight
    rw [← Finset.prod_filter_mul_prod_filter_not (stepsIn s lo hi) (fun l => N l = 0), ← hI,
      ← hJ, h1]
    exact (mul_le_mul_right h2 _).trans_eq (by ring)
  refine (mul_le_mul_left (ENNReal.rpow_le_rpow hw hp.le) _).trans_eq ?_
  have e : (1/2 : ℝ) * p = p/2 := by ring
  rw [hmarg]
  simp only [ENNReal.mul_rpow_of_nonneg _ _ hp.le, ← ENNReal.rpow_mul, e]
  ring

end SigmaModel.TiltPathTerm
