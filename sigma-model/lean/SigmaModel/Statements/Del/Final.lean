module

public import SigmaModel.Defs.Del.History

/-!
# l.del.final (P2:L3850–3866, L6189–6197)
The joint measurable common history law is chosen before the test.
-/

@[expose] public section

namespace SigmaModel

open MeasureTheory Compact Hist Del ProbabilityTheory
open scoped ENNReal

def DelFinalHistories.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ t : Tests, t.Valid → ∀ (C : ℝ) (P : ℕ) (c₀ cPath α : ℝ) (sStar Kmesh : ℕ),
    1 ≤ C → 0 < c₀ → 0 < cPath → 0 < α → 0 < Kmesh → t.mesh = Kmesh →
    ∃ uMax : ℝ, 0 < uMax ∧ uMax ≤ α/32 ∧
    ∀ u : ℝ, 0 < u → u ≤ uMax →
    ∀ B : ℝ, 0 ≤ B →
    ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ H ≥ H₀,
    ∃ C_H : ℝ, 0 < C_H ∧
    ∀ R : ℕ, 3 ≤ R → ∀ [NeZero R],
    ∀ [LinearOrder (Bond R)],
    ∀ (d : NoNoise R n (Bond R)) (U : Spins R n → ℝ)
      (a₂ : ℝ) (cut : PassProfile 1 2), H ≤ d.b → d.b ≤ H + B →
      TerminalStep d t U a₂ cut →
      RuleProperties d C P c₀ cPath → RuleSmooth d C P →
      Incoming d C P α sStar →
    ∀ o : Site R R,
    ∃ κ : Kernel (Spins R n × Spins R n) d.Collection, IsMarkovKernel κ ∧
      ∀ q q' : Spins R n, spinState q ∈ d.output → spinState q' ∈ d.output →
        agreesOff (neighbourhood {o} (10 * Kmesh)) q q' →
        let A := neighbourhood {o} (10 * Kmesh)
        (∀ᵐ γ ∂κ (q,q'), ∀ g ∈ memberList γ, Disjoint g.sites A) ∧
        (∀ᵐ γ ∂κ (q,q'),
          agreesOff A (restored d q γ) (restored d q' γ)) ∧
        ∀ r : Spins R n, (r = q ∨ r = q') →
          κ (q,q') ≤ ENNReal.ofReal C_H • d.π ∅ (spinState r) ∧
          ∀ f : Spins R n → ℂ, Measurable f → boundedTest f →
            ‖(∫ γ, f (restored d r γ) ∂κ (q,q')) -
              ∫ γ, f (restored d r γ) ∂d.π ∅ (spinState r)‖^2 ≤
                C_H * finalRemovalAt d f u o r

end SigmaModel



