module

public import SigmaModel.Proofs.Loc.PinUpper.Kinetic
public import SigmaModel.Proofs.Loc.PinUpper.Polynomial
public import SigmaModel.Proofs.Loc.Rough.Budgets
public import SigmaModel.Proofs.Loc.History.Marginals
import SigmaModel.Proofs.Drift.FiniteSide.Alignment
import SigmaModel.Proofs.Reflection.Periods.Gibbs

/-! The pointwise density majorant on short configurations (L3157–L3162). -/

public section

open MeasureTheory
open scoped Matrix

namespace SigmaModel.LocPinUpperAux

private theorem short_densityForm_le {G : Type} [AddCommGroup G] [Fintype G] {n : ℕ}
    (T : Periods G) (K : StepRules) (i : ℕ) {C b u r δ v : ℝ} {m : ℕ}
    {σ : ℕ → ℕ → ℝ} (ha : CoefBound (K.poly i) σ C)
    (hb : 1 ≤ b) (hl : 1 ≤ Real.log b) (hR : 0 < K.geom.rStar)
    (hr : r = (√b)⁻¹ * Real.log b ^ 8) (hru : r ≤ u) (hu : u ≤ 1)
    (hδ : δ ≤ b⁻¹) {F : TermFamily ℝ n G} {V : WeightFamily ℝ n G}
    (hF : F.IsRegular T 8 m u 64 δ)
    (q : Config G n) (hq : ∀ e, ‖T.diff q e‖ ≤ r) :
    T.densityForm K.geom i K.sym b u (K.poly i) v F V q ≤
      Real.exp (v * Fintype.card G + (320 * C + 1) * Fintype.card G * b⁻¹ *
        Real.log b ^ 32 - b * SpinRough.restoredKinetic T K.geom i q) := by
  classical
  have hr0 : 0 < r := by rw [hr]; positivity
  have hu0 := hr0.trans_le hru
  have hshort (e : EdgeOf G) : ‖T.diff q e‖ ≤ u := (hq e).trans hru
  have hpol := poly_short_bound T K.sym ha hb hl hr (hru.trans hu) hru q hq
  have hsm := LocRough.smooth_abs_le T hF hu0 q
  have hsm' : |∑ o, ∑ P, ∑ Y, if T.Short u Y q then F o P Y q else 0| ≤
      Fintype.card G * (b⁻¹ * Real.log b ^ 32) := by
    refine hsm.trans (mul_le_mul_of_nonneg_left (hδ.trans ?_) (Nat.cast_nonneg _))
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hl)
  unfold Periods.densityForm
  rw [DriftFiniteSide.coverSum_eq_one_of_short T V u q hshort, mul_one,
    RCLike.ofReal_real_eq_id, id_eq, ← Real.exp_eq_exp_ℝ, ← Real.exp_add,
    short_restored T K.geom i hu0.le hR q hshort]
  apply Real.exp_le_exp.mpr
  linarith [neg_abs_le (T.polySum K.sym (K.poly i) b u q),
    neg_abs_le (∑ o, ∑ P, ∑ Y, if T.Short u Y q then F o P Y q else 0)]

theorem observed_majorant {n L : ℕ} [NeZero L] (X : TorusChain) (K : StepRules)
    {φ : ℝ → ℝ} {C : ℝ} {σ : ℕ → ℕ → ℝ} (hv : K.geom.IsValid φ L C)
    (hc : K.geom.c₀ ≤ 1) (ha : ∀ i, CoefBound (K.poly i) σ C)
    (s : StepScales n) (b : ℕ → ℝ) (β : ℝ) (Y : ℕ → BulkPart ℝ n) (i : ℕ)
    (hβ : b 0 = β) (hY : (Y 0).vol = 0)
    (hav : i = 0 ∨ K.IsAvailable s β b Y i X)
    (hb : 1 ≤ b i) (hl : 1 ≤ Real.log (b i))
    {r : ℝ} (hr : r = (√(b i))⁻¹ * Real.log (b i) ^ 8)
    (hru : r ≤ s.u i) (hu : s.u i ≤ 1) (hδ : s.δ i ≤ (b i)⁻¹)
    (q : Config (X.Grp i) n) (hq : ∀ e, ‖(X.per i).diff q e‖ ≤ r) :
    X.observed K.grid b (X.gibbs β) i q ≤ Real.exp (
      (Y i).vol * Fintype.card (X.Grp i) + (320 * C + 1) * Fintype.card (X.Grp i) *
      (b i)⁻¹ * Real.log (b i) ^ 32 - b i * SpinRough.restoredKinetic (X.per i) K.geom i q) := by
  by_cases hi : i = 0
  · subst i
    rw [TorusChain.observed, TorusChain.gibbs, ← hβ, bare_restored (X.per 0) hv hc,
      hY, zero_mul, zero_add]
    apply Real.exp_le_exp.mpr
    have hC : 0 ≤ C := by simpa using hv.bound 0 0 ∅
    linarith [show 0 ≤ (320 * C + 1) * Fintype.card (X.Grp 0) * (b 0)⁻¹ *
      Real.log (b 0) ^ 32 by positivity]
  · obtain ⟨F, V, hF, _, _, _, hform⟩ :=
      (hav.resolve_left hi) i le_rfl 0 (fun z _ _ => by unfold euclNorm; positivity)
    rw [hform]
    exact short_densityForm_le (X.per i) K i (ha i) hb hl hv.pos.2.2 hr hru hu hδ hF q hq

end SigmaModel.LocPinUpperAux
