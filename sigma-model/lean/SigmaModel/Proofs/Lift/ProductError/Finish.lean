module

public import SigmaModel.Proofs.Lift.ProductError.Columns
public import SigmaModel.Proofs.Lift.ProductError.Scales
public import SigmaModel.Proofs.Lift.Moments.Proof
public import SigmaModel.Proofs.Loc.History.Marginals

/-! L4289: the even moment estimate for a unit column of the future product,
followed by monotonicity of moments and the scalar power comparison. -/

public section

open MeasureTheory
open scoped ENNReal Matrix

namespace SigmaModel.LiftProductError

open Classical

theorem finish_error (n r : ℕ) (hn : 3 ≤ n) (hr : 2 ≤ r) (hre : Even r) :
    ∃ Cm : ℝ, 0 < Cm ∧
      ∀ {L J m : ℕ} [NeZero L] (X : TorusChain) (g g' : ℕ → StepGrid)
      (A b B : ℕ → ℝ) (β : ℝ) (D : ℕ → LiftStepData n L)
      (p a G ρ H₀ U W : ℝ) (hp : p ≤ (r:ℝ)) (ha : 0 < a) (hG : 0 < G)
      (hρ : 0 < ρ) (hρ' : ρ < 1) (hH₀ : 0 < H₀) (hW : W ≤ U),
      m < J → X.IsCompatible g J → (∀ j < J, (g j).IsRegular A ∧ 0 < b j) →
      ScaleBounds X b B J m U →
      (∀ j < m, LiftSmoothKernel ((D j).kernel X j)) →
      (∀ j < m, LiftStepMajorized X (g' j) j ((D j).kernel X j) ρ H₀) →
      ∀ (i : Fin J) (k : ℕ) (hik : i.val < k), k ≤ m →
      ∀ α : LiftLabel (X.Grp k) n,
        LiftOffsetCancels X g b β i ((D i).kernel X i) →
        (∀ h, 1 ≤ h → h < r → ∀ τ,
          X.liftOffsetNorm g b β i ((D i).kernel X i) τ h (2*(r:ℝ)) ≤
            ENNReal.ofReal (W * (b i)^(-((r:ℝ)*(a+G)+1)))) →
        let μ := X.locHistoryLaw (n := n) g b β J
        liftProductGradNorm X μ (4*(r:ℝ)) D (i.val+1) k (Pi.single α 1) ≤
          G * (B (i.val+1) / B k)^G * Real.sqrt (∑ e,
            ‖liftSpatialGrad (X.per k).step
              (fun x (_ : Unit) => liftAtSite (Pi.single α (1:ℝ)) x) e ()‖^2) →
        let v := fun z => X.liftHistoryProduct D (i.val + 1) (k - (i.val + 1)) z *ᵥ
          cast (congrArg (fun j => LiftLabel (X.Grp j) n → ℝ)
            (show k = i.val + 1 + (k - (i.val + 1)) by omega)) (Pi.single α 1)
        let f := X.liftHistoryError D g b β i v
        MemLp f (ENNReal.ofReal p) μ ∧
          eLpNorm f (ENNReal.ofReal p) μ ≤ ENNReal.ofReal
            (Cm * (1 + 2*H₀/(1-ρ) + 4*G) * (2:ℝ)^(a+G) * (B i)^(-a)) := by
  obtain ⟨Cm, hCm, moments⟩ := LiftMoments.proof n r hn hr hre
  refine ⟨Cm, hCm, ?_⟩
  intro L J m _ X g g' A b B β D p a G ρ H₀ U W hp ha hG hρ hρ' hH₀ hW
    hmJ hcomp hsteps hsc hsmooth hmajor i k hik hk α hzeros hof μ hg
  have hi : i.val < m := hik.trans_le hk
  let : IsProbabilityMeasure μ :=
    (LocHistoryMarginals.proof n hn g A b β J X hcomp hsteps).1
  let T := 1 + 2 * H₀ / (1-ρ)
  have hT : 0 < T := by dsimp [T]; positivity
  let v := column (X := X) (J := J) D α (i.val+1)
  have hfuture : X.IsLocFuture (i.val+1) v :=
    column_future D α (fun j hj => hsmooth j (hj.trans_le hk)) (by omega)
  have hv (q : X.LocHistory J n) (x : X.Grp (i.val+1)) : ‖liftAtSite (v q) x‖ ≤ T :=
    column_bound D α q g' hρ.le hρ' hH₀.le (by omega)
      (fun j hj => hmajor j (hj.trans_le hk)) (by omega) x
  have hbk := (hsc.remaining k hk).1
  have hbi := (hsc.remaining (i.val+1) (by omega)).1
  have hratio : B (i.val+1) / B k ≤ B i :=
    (div_le_self (by linarith) hbk.le).trans (hsc.anti i (i.val+1) (by omega) (by omega))
  have hgrad := unit_grad_bound D α μ (4*(r:ℝ)) (by omega : i.val+1 ≤ k) hG
    (show 0 ≤ B (i.val+1) / B k by positivity) hratio hg
  have hpow := error_power (hsc.positive i i.isLt.le) (hsc.remaining i hi.le).1.le
    (hsc.remaining i hi.le).2.1 ha hG hT.le hCm (by positivity : 0 < (r:ℝ))
    (hW.trans (hsc.strength i hi.le))
  let ε := (b i)^(-((r:ℝ)*(a+G)))
  have hz := moments g A b β J X i ((D i).kernel X i) hcomp hsteps
    (hsmooth i hi) hzeros ε T v hpow.1 hpow.2.1 hT.le
    (fun h hh hr τ => (hof h hh hr τ).trans (ENNReal.ofReal_le_ofReal hpow.2.2.1))
    hfuture hv
  have hnorm := hz.2.2.trans (ENNReal.ofReal_le_ofReal
    ((mul_le_mul_of_nonneg_left (add_le_add (le_refl T) hgrad)
      (mul_nonneg hCm.le (Real.rpow_nonneg hpow.1 _))).trans hpow.2.2.2))
  have hpr : ENNReal.ofReal p ≤ ENNReal.ofReal (r:ℝ) := ENNReal.ofReal_le_ofReal hp
  have hend := (eLpNorm_le_eLpNorm_of_exponent_le hpr).trans hnorm
  dsimp only
  rw [history_error_eq D α g b β i hik]
  exact ⟨hz.1.mono_exponent hpr, hend⟩

end SigmaModel.LiftProductError
