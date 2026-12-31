module

public import SigmaModel.Statements.Pin.Local
public import SigmaModel.Proofs.Tools.History.Norms
public import SigmaModel.Proofs.Lift.Growth.WordBounds
public import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

/-! Transfer of the marginal score estimate to the history and sum over a site, L4558. -/

public section

open MeasureTheory
open scoped ENNReal NNReal
namespace SigmaModel.PinLocalResidual

theorem score_history {n J : ℕ} (hn : 3 ≤ n) (X : TorusChain)
    (K : StepRules) (β : ℝ) (b : ℕ → ℝ) (A : ℕ → ℝ)
    (hc : X.IsCompatible K.grid J)
    (hr : ∀ k < J, (K.grid k).IsRegular A ∧ 0 < b k)
    (i : Fin J) (U : Lattice → Config Lattice n → ℝ)
    (p E : ℝ) (hp : 1 ≤ p)
    (hs : SpinScoreLe K X β b i U p.toNNReal E) :
    let μ := X.locHistoryLaw (n := n) K.grid b β J
    let score := fun (q : X.LocHistory J n) a => liftBasisDeriv a
      (fun v => X.locAction K.grid b β i v - spinActionFold (X.per i) U v) (q i.castSucc)
    ∀ y, AEStronglyMeasurable (fun q => ‖liftAtSite (score q) y‖) μ ∧
      eLpNorm (fun q => ‖liftAtSite (score q) y‖) (ENNReal.ofReal p) μ ≤
        ENNReal.ofReal (Fintype.card (Bg.RotPlane n) * E) := by
  intro μ score y
  have hpNN : (p.toNNReal : ℝ≥0∞) = ENNReal.ofReal p := rfl
  have hs' (a : LiftLabel (X.Grp i) n) :
      StronglyMeasurable (fun q => score q a) ∧
        eLpNorm (fun q => score q a) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal E := by
    have hunit : LocWord.IsUnit [(a.1,Bg.planeGenerator a.2)] := by
      simpa [LocWord.IsUnit] using LiftGrowth.plane_unit a.2
    obtain ⟨hsm,hbound⟩ := hs [(a.1,Bg.planeGenerator a.2)] rfl hunit
    rw [hpNN] at hbound
    refine ⟨hsm.comp_measurable (measurable_pi_apply _), ?_⟩
    dsimp only [score, μ, liftBasisDeriv]
    exact (Tools.history_level_eLpNorm (β := β) hn hc hr i.castSucc _
      _ hsm.aestronglyMeasurable).trans_le hbound
  have hsm : StronglyMeasurable (fun q => liftAtSite (score q) y) := by
    apply Measurable.stronglyMeasurable
    apply (PiLp.continuous_toLp 2 (fun _ : Bg.RotPlane n => ℝ)).measurable.comp
    exact Measurable.of_eval fun τ => (hs' (y,τ)).1.measurable
  refine ⟨hsm.norm.aestronglyMeasurable, ?_⟩
  have hdom (q : X.LocHistory J n) :
      ‖liftAtSite (score q) y‖ ≤ ∑ τ : Bg.RotPlane n, |score q (y,τ)| := by
    have he : liftAtSite (score q) y =
        ∑ τ : Bg.RotPlane n, score q (y,τ) • EuclideanSpace.single τ 1 := by
      ext τ
      simp [liftAtSite, Pi.single_apply]
    rw [he]
    exact (norm_sum_le _ _).trans (by simp [norm_smul, Real.norm_eq_abs])
  calc
    _ ≤ eLpNorm (fun q => ∑ τ : Bg.RotPlane n, |score q (y,τ)|) (ENNReal.ofReal p) μ :=
      eLpNorm_mono hsm.norm.aestronglyMeasurable (fun q => by
        simpa [Real.norm_of_nonneg (Finset.sum_nonneg fun τ _ => abs_nonneg (score q (y,τ)))]
          using hdom q)
    _ ≤ ∑ τ : Bg.RotPlane n, eLpNorm (fun q => |score q (y,τ)|) (ENNReal.ofReal p) μ := by
      rw [show (fun q => ∑ τ : Bg.RotPlane n, |score q (y,τ)|) =
        ∑ τ : Bg.RotPlane n, fun q => |score q (y,τ)| by ext q; simp]
      exact eLpNorm_sum_le (ENNReal.one_le_ofReal.mpr hp)
    _ ≤ ∑ _τ : Bg.RotPlane n, ENNReal.ofReal E := by
      apply Finset.sum_le_sum
      intro τ _
      simp only [← Real.norm_eq_abs]
      rw [eLpNorm_norm _ (hs' (y,τ)).1.aestronglyMeasurable]
      exact (hs' (y,τ)).2
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ENNReal.ofReal_natCast, Finset.card_univ]

end SigmaModel.PinLocalResidual
