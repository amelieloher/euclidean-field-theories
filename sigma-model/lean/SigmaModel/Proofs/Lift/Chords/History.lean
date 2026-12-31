module

public import SigmaModel.Proofs.Loc.History.Restriction
public import SigmaModel.Statements.Lift.Chords

/-! Transfer weighted chord moments through the prefix extension of L3809 and L4276. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.LiftChordProof

theorem locChord_measurable {X : TorusChain} {n J : ℕ} (g : ℕ → StepGrid)
    (b : ℕ → ℝ) (i : Fin J) (e : LocChord X i) :
    Measurable (locChord (n := n) g b i e) := by
  have h : Continuous (locChord (n := n) g b i e) := by
    rcases e with e | x <;> unfold locChord
    · simp only [Periods.diff]
      fun_prop
    · fun_prop
  exact h.measurable

/-- A bound on a weighted chord of an extended history descends to its prefix. -/
theorem restrict_moment_bound {n J j : ℕ} {X : TorusChain}
    {g : ℕ → StepGrid} {b : ℕ → ℝ} {β : ℝ} {A : ℕ → ℝ}
    (hn : 3 ≤ n) (hc : X.IsCompatible g J)
    (hr : ∀ i < J, (g i).IsRegular A ∧ 0 < b i) (hj : j ≤ J)
    (i : Fin j) (k : ℕ) (p : ℝ) (a d : ℝ≥0∞)
    (hb : ∀ (W : X.LocHistory J n → ℝ), X.IsLocFuture k W →
      MemLp W 2 (X.locHistoryLaw g b β J) → (∀ᵐ q ∂X.locHistoryLaw g b β J, 0 ≤ W q) →
      ∀ e : LocChord X i,
        locMoment (X.locHistoryLaw g b β J) p W (locChord g b (Fin.castLE hj i) e) ≤
          a * locMoment (X.locHistoryLaw g b β J) p W (fun _ => 1) +
          d * eLpNorm W 2 (X.locHistoryLaw g b β J) ^ p⁻¹)
    (W : X.LocHistory j n → ℝ) (hW : X.IsLocFuture k W)
    (hLp : MemLp W 2 (X.locHistoryLaw g b β j))
    (hpos : ∀ᵐ q ∂X.locHistoryLaw g b β j, 0 ≤ W q) (e : LocChord X i) :
    locMoment (X.locHistoryLaw g b β j) p W (locChord g b i e) ≤
      a * locMoment (X.locHistoryLaw g b β j) p W (fun _ => 1) +
      d * eLpNorm W 2 (X.locHistoryLaw g b β j) ^ p⁻¹ := by
  let μ := X.locHistoryLaw (n := n) g b β J
  let ν := X.locHistoryLaw (n := n) g b β j
  let R : X.LocHistory J n → X.LocHistory j n :=
    fun q l => q (Fin.castLE (Nat.succ_le_succ hj) l)
  have hR : Measurable R := measurable_pi_iff.mpr fun _ => measurable_pi_apply _
  have hmap : μ.map R = ν := LocHistoryRestriction.proof n hn g A b β J X hc hr j hj
  let W' := W ∘ R
  have hW' : X.IsLocFuture k W' := by
    refine ⟨hW.1.comp hR, ?_⟩
    intro q q' h
    apply hW.2
    intro l hl
    exact h (Fin.castLE (Nat.succ_le_succ hj) l) hl
  have hnorm : eLpNorm W' 2 μ = eLpNorm W 2 ν := by
    rw [← hmap]
    exact (eLpNorm_map_measure hW.1.aestronglyMeasurable hR.aemeasurable).symm
  have hLp' : MemLp W' 2 μ := by
    rw [memLp_iff, hnorm]
    exact hLp
  have hpos' : ∀ᵐ q ∂μ, 0 ≤ W' q := by
    change ∀ᵐ q ∂ν, 0 ≤ W q at hpos
    rw [← hmap] at hpos
    exact ae_of_ae_map hR.aemeasurable hpos
  have heq (Y : X.LocHistory j n → ℝ) (hY : Measurable Y) :
      locMoment μ p W' (Y ∘ R) = locMoment ν p W Y := by
    unfold locMoment
    have hm : Measurable (fun q => ENNReal.ofReal (W q) * ENNReal.ofReal |Y q| ^ p) :=
      hW.1.ennreal_ofReal.mul ((continuous_abs.measurable.comp hY).ennreal_ofReal.pow_const p)
    rw [← hmap, lintegral_map hm hR]
    rfl
  have h := hb W' hW' hLp' hpos' e
  change locMoment μ p W' (locChord g b (Fin.castLE hj i) e) ≤
    a * locMoment μ p W' (fun _ => 1) + d * eLpNorm W' 2 μ ^ p⁻¹ at h
  rw [show locChord g b (Fin.castLE hj i) e = locChord (n := n) g b i e ∘ R by
      funext q
      rcases e with e | x <;> simp only [locChord, Function.comp_apply, R] <;> rfl,
    heq _ (locChord_measurable g b i e),
    show (fun _ : X.LocHistory J n => (1 : ℝ)) = (fun _ : X.LocHistory j n => 1) ∘ R from rfl,
    heq _ measurable_const, hnorm] at h
  exact h

end SigmaModel.LiftChordProof
