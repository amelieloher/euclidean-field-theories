module

public import SigmaModel.Proofs.Lift.Chords.History
public import SigmaModel.Proofs.Lift.Chords.PrefixTransfer

/-! Transfer a chord window at L3809 and L4276 to the original rectangle,
whether the original history is shorter or longer than the window. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.LiftChordProof

theorem window_on_history {n D : ℕ} {s : StepScales n} {g : ℕ → StepGrid}
    {C_L β : ℝ} {b : ℕ → ℝ} {Ag : ℕ → ℝ} (hn : 3 ≤ n)
    {J J' : ℕ} {t w t' w' : ℕ → ℕ}
    [∀ l, NeZero (t l)] [∀ l, NeZero (w l)] [∀ l, NeZero (t' l)] [∀ l, NeZero (w' l)]
    (had : (rectChain t w).IsAdmitted g s C_L J)
    (had' : (rectChain t' w').IsAdmitted g s C_L J')
    (hside : ∀ u < J', LocDerivativeSides D (t' u) (w' u) (b u))
    (hsame : ∀ u ≤ min J J', t u = t' u ∧ w u = w' u)
    (hsteps : ∀ u < s.N, (g u).IsRegular Ag ∧ 0 < b u)
    (i : Fin J) (lag k : ℕ) (hwin : i.val + lag < J')
    (p : ℝ) (a d : ℝ≥0∞)
    (hMom : ∀ (N : ℕ) (T W : ℕ → ℕ) [∀ l, NeZero (T l)] [∀ l, NeZero (W l)],
      let X := rectChain T W
      X.IsAdmitted g s C_L N → ∀ (hi : i.val < N), i.val + lag ≤ N →
      (∀ u, i.val ≤ u → u ≤ i.val + lag → LocDerivativeSides D (T u) (W u) (b u)) →
      let μ := X.locHistoryLaw (n := n) g b β N
      ∀ (f : X.LocHistory N n → ℝ), X.IsLocFuture k f → MemLp f 2 μ →
        (∀ᵐ q ∂μ, 0 ≤ f q) → ∀ e : LocChord X i,
          locMoment μ p f (locChord g b ⟨i.val, hi⟩ e) ≤
            a * locMoment μ p f (fun _ => 1) + d * eLpNorm f 2 μ ^ p⁻¹) :
    let X := rectChain t w
    let μ := X.locHistoryLaw (n := n) g b β J
    ∀ (f : X.LocHistory J n → ℝ), X.IsLocFuture k f → MemLp f 2 μ →
      (∀ᵐ q ∂μ, 0 ≤ f q) → ∀ e : LocChord X i,
        locMoment μ p f (locChord g b i e) ≤
          a * locMoment μ p f (fun _ => 1) + d * eLpNorm f 2 μ ^ p⁻¹ := by
  by_cases hJ : J' ≤ J
  · apply hMom J t w had i.isLt (by omega)
    intro u _ hu
    have hu' := hsame u (by omega)
    rw [hu'.1, hu'.2]
    exact hside u (by omega)
  · have hj : J ≤ J' := by omega
    have hwin' : i.val < J' := by omega
    have hb := hMom J' t' w' had' hwin' (by omega)
      (fun u _ hu => hside u (by omega))
    have hshort := restrict_moment_bound hn had'.compatible
      (fun u hu => hsteps u (hu.trans_le had'.le)) hj i k p a d hb
    exact chord_prefix_congr t' w' t w
      (fun u hu => ⟨(hsame u (by omega)).1.symm, (hsame u (by omega)).2.symm⟩)
      g b β i k p a d hshort

end SigmaModel.LiftChordProof
