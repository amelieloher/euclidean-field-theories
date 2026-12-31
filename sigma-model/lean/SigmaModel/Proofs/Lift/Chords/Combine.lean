module

public import SigmaModel.Proofs.Lift.Chords.Weights
public import SigmaModel.Proofs.Lift.Chords.WeightedNorm
public import SigmaModel.Proofs.Lift.Chords.History

/-! Combine the three chord families in L3986 and remove the clipped factor
in L4276–L4281. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.LiftChordProof

theorem combine_chords {X : TorusChain} {n J : ℕ} {g : ℕ → StepGrid}
    {b : ℕ → ℝ} {β a p : ℝ} (ha : 0 < a) (hp : 1 ≤ p)
    (i : Fin J) (hi : i.val + 1 < J) (hg : (g i).IsLawful)
    (hc : (X.per i).IsCoarse (g i) (X.per (i.val + 1))) (hs : 1 ≤ Real.log (b i))
    (f : X.LocHistory J n → ℝ) (hf : Measurable f) (B : ℝ≥0∞) (hB : B ≠ ∞)
    (hconst : eLpNorm f (ENNReal.ofReal p) (X.locHistoryLaw g b β J) ≤ B)
    (hFine : ∀ e : LocChord X i,
      eLpNorm (fun h => locChord g b i e h ^ 2 * f h) (ENNReal.ofReal p)
        (X.locHistoryLaw g b β J) ≤ B)
    (hOut : ∀ e : LocChord X (i.val + 1),
      eLpNorm (fun h => locChord g b ⟨i.val + 1, hi⟩ e h ^ 2 * f h) (ENNReal.ofReal p)
        (X.locHistoryLaw g b β J) ≤ B)
    (x : X.Grp i) (r : ℕ) (hr : r = 1 ∨ r = 2) :
    let z := fun h : X.LocHistory J n =>
      min (Real.log (b i)) (X.liftChordWeight (g i) (b i) (b (i.val + 1))
        a i x (h i.castSucc) (h i.succ)) ^ r * f h
    let M := 1 + 3 * DriftHighPrediction.latticeExpSum a +
      2 * (Real.exp (a * (g i).side) * DriftHighPrediction.latticeExpSum a)
    MemLp z (ENNReal.ofReal p) (X.locHistoryLaw g b β J) ∧
      eLpNorm z (ENNReal.ofReal p) (X.locHistoryLaw g b β J) ≤ ENNReal.ofReal (M ^ 2) * B := by
  classical
  intro z M
  let I := Unit ⊕ EdgeOf (X.Grp i) ⊕ EdgeOf (X.Grp (i.val + 1)) ⊕ X.Grp i
  let w : I → ℝ
    | .inl _ => 1
    | .inr (.inl e) => Real.exp (-a * (X.per i).dist x e.1)
    | .inr (.inr (.inl e)) => Real.exp (-a * X.liftParentDist (g i) i x e.1)
    | .inr (.inr (.inr y)) => Real.exp (-a * (X.per i).dist x y)
  let Y : I → X.LocHistory J n → ℝ
    | .inl _ => fun _ => 1
    | .inr (.inl e) => locChord g b i (.inl e)
    | .inr (.inr (.inl e)) => locChord g b ⟨i.val + 1, hi⟩ (.inl e)
    | .inr (.inr (.inr y)) => locChord g b i (.inr y)
  have hw (l : I) : 0 ≤ w l := by rcases l with l | e | e | y <;> dsimp [w] <;> positivity
  have hYm (l : I) : Measurable (Y l) := by
    rcases l with l | e | e | y
    · exact measurable_const
    · exact locChord_measurable g b i (.inl e)
    · exact locChord_measurable g b ⟨i.val + 1, hi⟩ (.inl e)
    · exact locChord_measurable g b i (.inr y)
  have hY (l : I) (h : X.LocHistory J n) : 0 ≤ Y l h := by
    rcases l with l | e | e | y <;> simp only [Y, locChord] <;> positivity
  have hZ (h : X.LocHistory J n) : 1 ≤ ∑ l, w l * Y l h := by
    have he : w (.inl ()) * Y (.inl ()) h = 1 := by norm_num [w, Y]
    rw [← he]
    exact Finset.single_le_sum (fun l _ => mul_nonneg (hw l) (hY l h))
      (Finset.mem_univ (.inl () : I))
  have hmass : ∑ l, w l ≤ M := by
    have h₁ := edgeWeight_mass (X.per i) ha x
    have h₂ := parentEdgeWeight_mass X hg i hc ha x
    have h₃ := (DriftHighPrediction.dist_exp_mass (X.per i) ha x).2
    rw [tsum_fintype] at h₃
    simp only [I, Fintype.sum_sum_type, w, Fintype.sum_unique, M]
    linarith
  have hb (l : I) : eLpNorm (fun h => Y l h ^ 2 * f h) (ENNReal.ofReal p)
      (X.locHistoryLaw g b β J) ≤ B := by
    rcases l with l | e | e | y
    · simpa [Y] using hconst
    · exact hFine (.inl e)
    · exact hOut (.inl e)
    · exact hFine (.inr y)
  have hM : 0 ≤ M := by
    dsimp [M]
    have := DriftHighPrediction.latticeExpSum_pos ha
    positivity
  have hweight (h : X.LocHistory J n) :
      ∑ l, w l * Y l h =
        X.liftChordWeight (g i) (b i) (b (i.val + 1)) a i x (h i.castSucc) (h i.succ) := by
    simp only [I, Fintype.sum_sum_type, w, Y, Fintype.sum_unique, one_mul,
      locChord, TorusChain.liftChordWeight, TorusChain.liftFineChord, TorusChain.liftParentChord]
    simp only [add_assoc]
    rfl
  simpa only [hweight, z] using
    clipped_sum_bound hp hs hM w Y hw hZ hmass hf hYm B hB hb r hr

end SigmaModel.LiftChordProof
