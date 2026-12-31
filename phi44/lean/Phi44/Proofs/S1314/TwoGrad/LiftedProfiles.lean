module

public import Phi44.Statements.S1314.Columns
public import Phi44.Statements.S12.ChainRule
public import Phi44.Statements.Foundations.S8b.FlowDomain
public import Phi44.Statements.Foundations.S12.Existence
import Phi44.Proofs.S1314.TwoGrad.RealLift
import Phi44.Proofs.S1314.TwoGrad.LiftContraction

/-!
# Lifting the clipped test to the spin profiles

This is Step 3 of Lemma 14.4. The conclusion retains the
forward conditional formula for later iteration in Step 6.
-/

open Filter MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs.TwoGrad

private theorem cast_level_memLp (C : ObservationChain) {e n : ℕ} (h : e = n)
    (F : TorusField (C.extSide n) → ℂ) (hF : MemLp F 2 (C.extLaw n)) :
    MemLp (fun φ => F (castField (congrArg C.extSide h) φ)) 2 (C.extLaw e) := by
  subst n
  exact hF

private theorem cast_level_field_norm {I : Type*} [Fintype I] (C : ObservationChain) {e n : ℕ} (h : e = n)
    (u : TorusField (C.extSide n) → I → ℂ) :
    sqNormField (C.extLaw e) (fun φ => u (castField (congrArg C.extSide h) φ)) =
      sqNormField (C.extLaw n) u := by
  subst n
  rfl

/-- Lift all clipped test amplitudes with the uniform bounds
used in (5191), retaining the norm contraction in (5197). -/
public theorem lift_clipped_components (hScore : NoiseScore.Stmt) (hLaw : LiftLaw.Stmt)
    (hD : FlowDomain.Stmt) (hCons : ChainConsistency.Stmt) (b : ℕ) [NeZero b] :
    ∃ K > (0 : ℝ), ∀ (Q M : ℕ) [NeZero Q] (mass g : ℝ), 0 < g →
      ∀ (j : ℕ) (hj : j ≤ M),
      let C := depthChain b Q M mass g
      let μ := C.extLaw 0
      let ν := C.extLaw (j + 1)
      ∀ (v : TorusField (C.side j) → TorusSite (C.side j) → ℂ),
        (∀ y, MemLp (fun φ => v φ y) 2 ν) → (∀ y, Measurable (fun φ => v φ y)) →
        (∀ φ y, (v φ y).im = 0) →
      ∀ (a : ℝ), 0 ≤ a → (∀ φ y, ‖v φ y‖ ≤ a) →
      let h : 0 + (j + 1) ≤ C.M + 1 := by change 0 + (j + 1) ≤ M + 1; omega
      let Θ (φ : TorusField (C.side 0)) (y : TorusSite (C.side j)) :=
        C.condExpDown 0 (j + 1) h (fun ψ => v (castField (C.extSide_spins j) ψ) y) φ
      let θ (y : TorusSite (C.side j)) (φ : TorusField (C.side 0)) := (Θ φ y).re
      let A := (1 + Real.sqrt K) * a
      (∀ y, Differentiable ℝ (θ y)) ∧ (∀ y φ, |θ y φ| ≤ A) ∧
      (∀ y φ, ∑ x, partialAt (θ y) x φ ^ 2 ≤ (A / (b : ℝ)^j)^2) ∧
      (∀ φ y, (θ y φ : ℂ) = Θ φ y) ∧
      (∀ y, MemLp (fun φ => Θ φ y) 2 μ) ∧ (sqNormField μ Θ).toReal ≤ (sqNormField ν v).toReal := by
  obtain ⟨K,hK,hRise⟩ := real_noise_score_lift hScore hLaw b
  refine ⟨K,hK,?_⟩
  intro Q M _ mass g hg j hj C μ ν v hv hvM hvR a ha hvB h Θ θ A
  let e := C.extSide_spins j
  let v' (φ : TorusField (C.extSide (0 + (j + 1)))) (y : TorusSite (C.side j)) := v (castField e φ) y
  have he {L L' : ℕ} (h : L = L') : Measurable (castField h) := by subst L'; exact measurable_id
  have hθ (y : TorusSite (C.side j)) := hRise Q M mass g j h (fun φ => v' φ y)
    ((hvM y).comp (he e)) (fun φ => hvR (castField e φ) y) a ha (fun φ => hvB (castField e φ) y)
  have he' (φ : TorusField (C.side 0)) (y : TorusSite (C.side j)) :
      (θ y φ : ℂ) = Θ φ y := (hθ y).2.1 φ
  have hs : 0 < (b : ℝ)^j := pow_pos (by exact_mod_cast NeZero.pos b) _
  have hA : a ≤ A := le_mul_of_one_le_left ha (le_add_of_nonneg_right (Real.sqrt_nonneg K))
  have hB : Real.sqrt K * a ≤ A := by dsimp only [A]; nlinarith only [ha]
  refine ⟨fun y => (hθ y).1, fun y φ => ((hθ y).2.2.1 φ).trans hA, ?_, he', ?_⟩
  · intro y φ
    exact ((hθ y).2.2.2 φ).trans
      (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hB hs.le) _)
  have hv' (y) : MemLp (fun φ => v' φ y) 2 (C.extLaw (0 + (j + 1))) :=
    cast_level_memLp C (Nat.zero_add (j + 1)) (fun φ => v φ y) (hv y)
  have hh := condExpDownField_l2 hD hCons b Q M mass g hg 0 (j + 1) h v' hv'
  exact ⟨hh.1, hh.2.trans_eq (congrArg ENNReal.toReal (cast_level_field_norm C (Nat.zero_add (j + 1)) v))⟩

end Phi44.Proofs.TwoGrad
