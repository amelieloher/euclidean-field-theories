module

public import SigmaModel.Proofs.Tools.History.Forward
public import SigmaModel.Proofs.Loc.Reflection.Density
public import SigmaModel.Defs.FieldLimit.Drift

/-! Forward Jensen applied to the score-minus-field residual, L8077–L8082. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.FieldDyadicDrift

theorem forward_difference {n k : ℕ} {T : ℕ → ℕ} [∀ i, NeZero (T i)]
    (hn : 3 ≤ n) (g : ℕ → StepGrid) (Ag : ℕ → ℝ) (b : ℕ → ℝ) (β p c : ℝ)
    (hp : 2 < p) (hc : (rectChain T T).IsCompatible g k)
    (hr : ∀ j < k, (g j).IsRegular Ag ∧ 0 < b j)
    (f : (rectChain T T).LocHistory k n → ℝ)
    (Y : Config (Site (T 0) (T 0)) n → ℝ) (hf : Continuous f) (hY : Continuous Y)
    (C : ℝ)
    (hbound : let X := rectChain T T
      eLpNorm (fun q => c * f q - Y (q 0)) (ENNReal.ofReal p)
        (X.locHistoryLaw g b β k) ≤ ENNReal.ofReal C) :
    let X := rectChain T T
    eLpNorm (fun q => c * X.liftHat g b f q - Y q) (ENNReal.ofReal p)
      (torusLaw β (T 0) (T 0) n) ≤ ENNReal.ofReal C := by
  intro X
  let ν := X.locHistoryLaw (n := n) g b β k
  let F := fun q => c * f q - Y (q 0)
  have hF : Continuous F := (hf.const_mul _).sub (hY.comp (continuous_apply 0))
  let : IsProbabilityMeasure ν := (LocHistoryMarginals.proof n hn g Ag b β k X hc hr).1
  have hFL := hF.memLp_of_hasCompactSupport (μ := ν) (p := ENNReal.ofReal p)
    (HasCompactSupport.of_compactSpace _)
  have h := Tools.liftHat_memLp X g b Ag (by omega) β hr p (by linarith) F hFL
  rw [LocReflectionProof.rectangular_marginal_zero T T g b β (by omega)] at h
  have he (q : Config (X.Grp 0) n) : X.liftHat g b F q = c * X.liftHat g b f q - Y q := by
    let : IsProbabilityMeasure (X.liftFutureLaw (J := k) g b q) :=
      Tools.liftFutureLaw_probability X g b Ag (by omega) hr q
    unfold TorusChain.liftHat
    have hcomp : Continuous (fun V => (Fin.cases q V : X.LocHistory k n)) := by
      apply continuous_pi
      intro j
      refine Fin.cases ?_ (fun l => ?_) j
      · exact continuous_const
      · exact continuous_apply l
    have hi := (hf.comp hcomp).integrable_of_hasCompactSupport
      (μ := X.liftFutureLaw (J := k) g b q) (HasCompactSupport.of_compactSpace _)
    have hi' := hi.const_mul c
    change (∫ V, c * f (Fin.cases q V) - Y q ∂X.liftFutureLaw g b q) = _
    calc
      _ = (∫ V, c * f (Fin.cases q V) ∂X.liftFutureLaw g b q) -
          ∫ _V, Y q ∂X.liftFutureLaw (J := k) g b q := integral_sub hi' (integrable_const _)
      _ = _ := by rw [integral_const_mul, integral_const]; simp
  change eLpNorm (fun q => c * X.liftHat g b f q - Y q) (ENNReal.ofReal p)
    (torusLaw β (T 0) (T 0) n) ≤ _
  simp_rw [← he]
  exact h.2.trans hbound

end SigmaModel.FieldDyadicDrift
