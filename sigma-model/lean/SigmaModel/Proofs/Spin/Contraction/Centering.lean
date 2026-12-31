module

public import SigmaModel.Proofs.Spin.Contraction.Alignment
public import SigmaModel.Proofs.Spin.Contraction.Continuation
public import SigmaModel.Proofs.Spin.Contraction.HarmonicEquivariance
public import SigmaModel.Defs.Spin.Divergence

/-!
# Centering and extending the predicted tensor

L3422 and L3450. The alignment coefficient is determined by equivariance.
After subtracting the harmonic row the wider output cutoff gives a
continuation with exactly the same seminorms on the good set.
-/

public section

namespace SigmaModel.SpinContraction

open Bg

/-- Range and equivariance of the harmonic-subtracted tensor. -/
theorem equivariant_sub_smul {S : Type} {n l : ℕ}
    (Q G : (S → Amb n) → Tensor n l) (hQ : SpinEquivariant Q) (hG : SpinEquivariant G)
    (a : ℝ) : SpinEquivariant (fun u => Q u - a • G u) := by
  constructor
  · intro q
    exact (symTraceless n l).sub_mem (hQ.1 q) ((symTraceless n l).smul_mem a (hG.1 q))
  · intro R q
    dsimp only
    rw [hQ.2 R q, hG.2 R q]
    let T := tensorRotationIsometry (l := l) R
    change T (Q (ambientConfig q)) - a • T (G (ambientConfig q)) =
      T (Q (ambientConfig q) - a • G (ambientConfig q))
    rw [map_sub, map_smul]

/-- Construct the centered, equivariant test, preserving both good-set seminorms. -/
theorem centered_continuation {S : Finset Lattice} {n l : ℕ} (hn : 2 ≤ n)
    {b : ℝ} (hb : 1 < b) (o : S) (J : ℝ) (p : S → ℝ) (e : Sph n)
    (Q : (S → Amb n) → Tensor n l) (hQ : SpinCOne Q) (heq : SpinEquivariant Q) :
    let G := spinLinear (n := n) l p
    let a := inner ℝ (harmonic l (e : Amb n)) (Q (fun _ => e))
    let raw := fun v => Q v - a • G v
    ∃ F : (S → Amb n) → Tensor n l,
      (∀ e' : Sph n, Q (fun _ => e') = a • harmonic l e') ∧
      SpinTestNear b F ∧ SpinEquivariant F ∧
      (∀ V : Config S n, spinGood b 3 V → F (ambientConfig V) = raw (ambientConfig V)) ∧
      spinSemi o b J 6 F = spinSemi o b J 6 raw ∧
      spinSemi o b J 10 (spinParallel o F) = spinSemi o b J 10 (spinParallel o raw) := by
  intro G a raw
  let F := fun v => spinChordCutoff (descendingCutoff (7 / 2) 4) b v • raw v
  have halign : ∀ e' : Sph n, Q (fun _ => e') = a • harmonic l e' := by
    apply alignment_coefficient hn e (fun e' => Q (fun _ => e'))
    · intro v
      exact heq.1 (fun _ => v)
    · intro R v
      exact heq.2 R (fun _ => v)
  have hg := spinLinear_smooth (l := l) hn p
  have hraw := equivariant_sub_smul Q G heq (spinLinear_equivariant hn p) a
  obtain ⟨U, hU, hQU, hmem⟩ := hQ
  have hrawC : ContDiffOn ℝ 1 raw U := by
    change ContDiffOn ℝ 1 (Q - a • G) U
    exact hQU.sub (hg.contDiffOn.const_smul a)
  obtain ⟨hF, hplateau⟩ := output_continuation hb hU hrawC (fun v _ => hmem v)
  obtain ⟨h₆, h₁₀⟩ := output_cutoff_preserves_seminorms o hb J raw
  refine ⟨F, halign, hF, output_continuation_equivariant hb raw
    (fun q _ => hraw.1 q) (fun R q _ => hraw.2 R q), ?_, h₆, h₁₀⟩
  exact fun V hV => (hplateau V hV).eq_of_nhds

end SigmaModel.SpinContraction
