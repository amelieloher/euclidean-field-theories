module

public import SigmaModel.Proofs.Point.Telescope.History
public import SigmaModel.Proofs.Point.Telescope.Step

/-! Smooth reverse tests and propagation of a future multiplier (L7543–L7557). -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.PointTelescope

open Bg
noncomputable section

variable {n J : ℕ} {X : TorusChain} (S : HistoryData X n J)

structure TestFamily where
  test : ∀ k : ℕ, (X.Grp k → Amb n) → ℝ
  smooth : ∀ k, ContDiff ℝ (⊤ : ENat) (test k)
  mean : ∀ k < J, ∀ V, test (k+1) (ambientConfig V) =
    ∫ q, test k (ambientConfig q) ∂X.locBelow S.g S.b S.β k V
  deriv : ∀ k < J, ∀ a V, liftBasisDeriv a (fun v => test (k+1) (ambientConfig v)) V =
    ∫ q, -liftBasisDeriv a (X.liftReverseAction S.g S.b S.β k q) V *
      test k (ambientConfig q) ∂X.locBelow S.g S.b S.β k V

private def nextTest (k : ℕ) (F : {f : (X.Grp k → Amb n) → ℝ //
    ContDiff ℝ (⊤ : ENat) f}) :
    {f : (X.Grp (k+1) → Amb n) → ℝ // ContDiff ℝ (⊤ : ENat) f} :=
  if hk : k < J then
    let h := reverse_test S.g S.C S.b S.β k (by have := S.hn; omega)
      (fun j hj => S.regular j (by omega)) F.val F.property
    ⟨Classical.choose h, (Classical.choose_spec h).1⟩
  else ⟨0, contDiff_const⟩

private def tests (F : {f : (X.Grp 0 → Amb n) → ℝ //
    ContDiff ℝ (⊤ : ENat) f}) :
    (k : ℕ) → {f : (X.Grp k → Amb n) → ℝ // ContDiff ℝ (⊤ : ENat) f}
  | 0 => F
  | k+1 => nextTest S k (tests F k)

def TestFamily.ofTest (F : (X.Grp 0 → Amb n) → ℝ) (hF : ContDiff ℝ (⊤ : ENat) F) :
    TestFamily S where
  test k := (tests S ⟨F, hF⟩ k).val
  smooth k := (tests S ⟨F, hF⟩ k).property
  mean k hk V := by
    rw [tests, nextTest, dite_eq_left hk]
    exact (Classical.choose_spec (reverse_test S.g S.C S.b S.β k
      (by have := S.hn; omega) (fun j hj => S.regular j (by omega))
      (tests S ⟨F,hF⟩ k).val (tests S ⟨F,hF⟩ k).property)).2.1 V
  deriv k hk a V := by
    rw [tests, nextTest, dite_eq_left hk]
    exact (Classical.choose_spec (reverse_test S.g S.C S.b S.β k
      (by have := S.hn; omega) (fun j hj => S.regular j (by omega))
      (tests S ⟨F,hF⟩ k).val (tests S ⟨F,hF⟩ k).property)).2.2 a V

theorem TestFamily.ofTest_zero (F : (X.Grp 0 → Amb n) → ℝ)
    (hF : ContDiff ℝ (⊤ : ENat) F) : (TestFamily.ofTest S F hF).test 0 = F := by
  simp [TestFamily.ofTest, tests]

variable {S} (T : TestFamily S)

@[expose] def TestFamily.value (k : ℕ) (hk : k ≤ J) (q : X.LocHistory J n) : ℝ :=
  T.test k (ambientConfig (q ⟨k, by omega⟩))

theorem TestFamily.value_continuous (k : ℕ) (hk : k ≤ J) :
    Continuous (T.value k hk) :=
  (T.smooth k).continuous.comp
    (LocDerivative.ambientConfig_continuous.comp (continuous_apply _))

theorem TestFamily.value_future (k : ℕ) (hk : k ≤ J) :
    X.IsLocFuture k (T.value k hk) :=
  future_read ⟨k, by omega⟩ le_rfl
    ((T.smooth k).continuous.comp LocDerivative.ambientConfig_continuous).measurable

theorem TestFamily.propagate (k : ℕ) (hk : k ≤ J) (W : X.LocHistory J n → ℝ)
    (hW : X.IsLocFuture k W) (hiW : Integrable W S.μ) :
    (∫ q, W q * T.value 0 (Nat.zero_le _) q ∂S.μ) =
      ∫ q, W q * T.value k hk q ∂S.μ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [ih (by omega) (future_mono hW (by omega))]
    exact reverse_average_mul S ⟨k, by omega⟩ W hW hiW
      (fun q => T.test k (ambientConfig q))
      ((T.smooth k).continuous.comp LocDerivative.ambientConfig_continuous)
      (fun q => T.test (k+1) (ambientConfig q)) (T.mean k (by omega))

end
end SigmaModel.PointTelescope
