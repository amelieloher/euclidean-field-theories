module

public import Phi44.Statements.S12.ChainRule
public import Phi44.Statements.Foundations.S8b.FlowDomain
public import Phi44.Statements.Foundations.S12.Existence
import Phi44.Proofs.S1314.TwoGrad.AveragedTest
import Phi44.Proofs.S1314.TwoGrad.LiftContraction
import Phi44.Proofs.S1314.TwoGrad.TransferNorms
import Phi44.Proofs.S1314.TwoGrad.OneStepConditional

/-!
# Round-trip estimate for all amplitudes of the clipped test

Gaussian Poincaré at the spin observation and the weak lift
gradient give the factor (ℓᵢ/ℓⱼ) in line 5313.
-/

open Filter MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs.TwoGrad

private theorem round_trip_cast {C : ObservationChain} {n n' : ℕ} (h : n = n')
    (F : TorusField (C.extSide n') → ℂ)
    (U : TorusField (C.extSide n') → TorusSite (C.extSide n') → ℂ)
    (hF : IsWeakGrad (C.extLaw n') F U) :
    let F' (φ : TorusField (C.extSide n)) := F (castField (congrArg C.extSide h) φ)
    let U' (φ : TorusField (C.extSide n)) (x : TorusSite (C.extSide n)) :=
      U (castField (congrArg C.extSide h) φ) (castSite (congrArg C.extSide h) x)
    IsWeakGrad (C.extLaw n) F' U' ∧ sqNormField (C.extLaw n) U' = sqNormField (C.extLaw n') U := by
  subst n'
  exact ⟨hF,rfl⟩

private theorem cond_down_transport (C : ObservationChain) {e n d : ℕ} (h : e = n)
    (he : e + d ≤ C.M + 1) (hn : n + d ≤ C.M + 1)
    (f : TorusField (C.extSide (n+d)) → ℂ) (φ : TorusField (C.extSide n)) :
    C.condExpDown n d hn f φ = C.condExpDown e d he
      (fun ψ => f (castField (congrArg C.extSide (congrArg (· + d) h)) ψ))
      (castField (congrArg C.extSide h.symm) φ) := by
  subst n
  rfl

/-- Apply the one-component Gaussian estimate and sum over the
origins of the profiles. The result uses extended coordinates
at the two conditional-expectation endpoints. -/
public theorem averaged_test_field_le (hD : FlowDomain.Stmt) (hCons : ChainConsistency.Stmt)
    (hLift : LiftGradient.Weak.Stmt)
    (b Q M : ℕ) [NeZero b] [NeZero Q] (hb : Odd b) (hb₂ : 2 ≤ b) (mass g : ℝ) (hg : 0 < g)
    (i d : ℕ) (h : i+1+d ≤ M+1) {Y : Type*} [Fintype Y] :
    let C := depthChain b Q M mass g
    let ni := 0 + (i+1)
    let nj := (0 + (i+1)) + d
    let μi := C.extLaw ni
    let μj := C.extLaw nj
    let hi := show 0 + (i+1) ≤ C.M + 1 by change 0 + (i+1) ≤ M+1; omega
    let hj := show 0 + ((i+1)+d) ≤ C.M+1 by change 0 + ((i+1)+d) ≤ M+1; omega
    let hf := show ni + d ≤ C.M+1 by change 0 + (i+1) + d ≤ M+1; omega
    ∀ (H : TorusField (C.extSide ni) → ℝ), μi = gibbsLaw H → Continuous H → HasGibbsDensity H →
    ∀ (v : TorusField (C.extSide nj) → Y → ℂ)
      (G : Y → TorusField (C.extSide nj) → TorusSite (C.extSide nj) → ℂ),
      (∀ y, IsWeakGrad μj (fun φ => v φ y) (G y)) →
      let Θ (φ : TorusField (C.extSide 0)) (y : Y) := C.condExpDown 0 (i+1+d) hj
        (fun ψ => v (castField (congrArg C.extSide (Nat.add_assoc 0 (i+1) d).symm) ψ) y) φ
      let V (φ : TorusField (C.extSide ni)) (y : Y) := C.condExpDown ni d hf (fun ψ => v ψ y) φ
      (sqNormField μi (C.condExpUpField 0 (i+1) hi Θ - V)).toReal ≤
        (Real.pi ^ 2 / 4) * (C.extEll ni / C.extEll nj) ^ 2 *
          ∑ y, (sqNormField μj (G y)).toReal := by
  intro C ni nj μi μj hi hj hf H hH hCont hDen v G hv Θ V
  have hGrad (y : Y) :
      ∃ U, IsWeakGrad μi (fun φ => V φ y) U ∧
        (sqNormField μi U).toReal ≤ (C.extEll ni / C.extEll nj) ^ 2 * (sqNormField μj (G y)).toReal := by
    let a : ℕ := 0 + i
    have e₁ : a + 1 = ni := (Nat.add_assoc 0 i 1)
    have e₂ : a + 1 + d = nj := congrArg (· + d) e₁
    let v' (φ : TorusField (C.extSide (a+1+d))) := v (castField (congrArg C.extSide e₂) φ) y
    let G' (φ : TorusField (C.extSide (a+1+d))) (x : TorusSite (C.extSide (a+1+d))) :=
      G y (castField (congrArg C.extSide e₂) φ) (castSite (congrArg C.extSide e₂) x)
    have hG' := round_trip_cast e₂ (fun φ => v φ y) (G y) (hv y)
    obtain ⟨U,hU,hUN⟩ := forward_lift_gradient_sq_le hD hCons hLift b Q M mass g hg hb a d
      (by dsimp only [a]; omega) v' G' hG'.1
    let U' (φ : TorusField (C.extSide ni)) (x : TorusSite (C.extSide ni)) :=
      U (castField (congrArg C.extSide e₁.symm) φ) (castSite (congrArg C.extSide e₁.symm) x)
    have hh := round_trip_cast e₁.symm _ U hU
    have he (φ : TorusField (C.extSide ni)) : V φ y =
        C.condExpDown (a + 1) d (by dsimp only [a]; omega) v'
          (castField (congrArg C.extSide e₁.symm) φ) := by
      exact cond_down_transport C e₁ _ _ (fun ψ => v ψ y) φ
    have hF : (fun φ => V φ y) = _ := funext he
    refine ⟨U', hF.symm ▸ hh.1, ?_⟩
    rw [hh.2]
    refine hUN.trans_eq ?_
    have hScale : C.extEll (a+1) / C.extEll (a+1+d) = C.extEll ni / C.extEll nj :=
      congrArg₂ (· / ·) (congrArg C.extEll e₁) (congrArg C.extEll e₂)
    rw [hScale,hG'.2]
  have hOne (y : Y) :
      (sqNorm μi (fun φ => (C.condExpUpField 0 (i+1) hi Θ - V) φ y)).toReal ≤
        (Real.pi ^ 2 / 4) * (C.extEll ni / C.extEll nj) ^ 2 * (sqNormField μj (G y)).toReal := by
    obtain ⟨U,hU,hUN⟩ := hGrad y
    have hh := averaged_test_discrepancy hD hCons b Q M hb hb₂ mass g hg 0 (i+1) d
      (by omega) H hH hCont hDen (fun φ => v φ y) (hv y).1 U hU
    exact hh.trans ((mul_le_mul_of_nonneg_left hUN (by positivity)).trans_eq (by ring))
  have hΘ (y : Y) : MemLp (fun φ => Θ φ y) 2 (C.extLaw 0) := by
    apply (condExpDown_memLp hD hCons b Q M mass g hg 0 (i+1+d) hj _ ?_).1
    exact (round_trip_cast (Nat.add_assoc 0 (i+1) d).symm _ (G y) (hv y)).1.1
  have hP := condExpUpField_l2 hD hCons b Q M mass g hg 0 (i+1) hi Θ hΘ
  have hDiff (y : Y) :
      MemLp (fun φ => (C.condExpUpField 0 (i+1) hi Θ - V) φ y) 2 μi :=
    (hP.1 y).sub ((hGrad y).choose_spec.1.1)
  rw [field_norm_sum hDiff]
  exact (Finset.sum_le_sum (fun y _ => hOne y)).trans_eq (Finset.mul_sum _ _ _).symm

end Phi44.Proofs.TwoGrad
