module

public import SigmaModel.Proofs.Lift.Equivariance.Algebra
public import SigmaModel.Proofs.Lift.Equivariance.Cutoff
public import SigmaModel.Statements.Lift.UncutEquivariance
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! LiftOneEquivariance, L3990 and L4003–L4020. -/

public section

open scoped Matrix
open Filter
namespace SigmaModel.LiftOneProof

variable {n L : ℕ} [NeZero L] (D : LiftStepData n L) (X : TorusChain) (i : ℕ)

private theorem fold_correction (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n)
    (B : LiftLabel (X.Grp (i + 1)) n → ℝ) (x : X.Grp i) (τ : Bg.RotPlane n) :
    ((D.kernel X i q V - prediction D X i) *ᵥ B) (x, τ) =
      X.liftCutoff D.grid D.strength D.nextStrength i x q V *
        (D.uncutCorrection (completeQ D X i x q V) (completeV D X i x V) *ᵥ
          fun j => B (pull D X i x j.1, j.2)) (auxAnchor D X i x, τ) := by
  classical
  rw [Matrix.mulVec, dotProduct]
  simp_rw [kernel_entry, mul_assoc, ← Finset.mul_sum]
  congr 1
  rw [Matrix.mulVec, dotProduct]
  conv_lhs => rw [Fintype.sum_prod_type]
  conv_rhs => rw [Fintype.sum_prod_type]
  simp only [Finset.sum_mul]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ρ _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp only [ite_mul, zero_mul]
  rw [Finset.sum_eq_single (pull D X i x j)]
  · simp
  · intro y _ hy
    simp [Ne.symm hy]
  · simp

private theorem aux_pred_const {A : ℕ → ℝ} (hg : D.grid.IsRegular A)
    (hc : D.grid.IsCovariance D.form D.covariance)
    (q : Config (AuxFine D) n) (V : Config (AuxCoarse D) n) (a : Bg.RotPlane n → ℝ) :
    D.chartPrediction q V *ᵥ (fun x => a x.2) = fun x => a x.2 :=
  plane_constant _ (folded_pred_row hg hc _ _ _) a

private theorem aux_correction_const {A : ℕ → ℝ} (hg : D.grid.IsRegular A)
    (hc : D.grid.IsCovariance D.form D.covariance)
    (q : Config (AuxFine D) n) (V : Config (AuxCoarse D) n)
    (h : ∀ a : Bg.RotPlane n → ℝ, D.uncut q V *ᵥ (fun x => a x.2) = fun x => a x.2)
    (a : Bg.RotPlane n → ℝ) :
    D.uncutCorrection q V *ᵥ (fun x => a x.2) = 0 := by
  have he := h a
  rw [LiftStepData.uncut, Matrix.add_mulVec, aux_pred_const D hg hc] at he
  exact add_left_cancel (he.trans (add_zero _).symm)

private theorem aux_correction_rotate (q : Config (AuxFine D) n) (V : Config (AuxCoarse D) n)
    (r : Amb n ≃ₗᵢ[ℝ] Amb n) (B : LiftLabel (AuxCoarse D) n → ℝ)
    (h : D.uncut (rotConfig r q) (rotConfig r V) *ᵥ liftConj r B =
      liftConj r (D.uncut q V *ᵥ B)) :
    D.uncutCorrection (rotConfig r q) (rotConfig r V) *ᵥ liftConj r B =
      liftConj r (D.uncutCorrection q V *ᵥ B) := by
  simp only [LiftStepData.uncut, Matrix.add_mulVec, LiftStepData.chartPrediction,
    plane_rotate, conj_add] at h
  exact add_left_cancel h

private structure Ready {A : ℕ → ℝ} where
  regular : D.grid.IsRegular A
  covariance : D.grid.IsCovariance D.form D.covariance
  period : LiftPatchPeriod D X i
  log : 1 < Real.log D.strength
  small : 2 * Real.log D.strength < Real.sqrt D.strength
  uncut : ∀ q : Config (AuxFine D) n, ∀ V : Config (AuxCoarse D) n,
    (∀ y, 0 < inner ℝ (V (D.chart.parent y) : Amb n) (q y : Amb n)) →
    (∀ a : Bg.RotPlane n → ℝ, D.uncut q V *ᵥ (fun Y => a Y.2) = fun x => a x.2) ∧
    ∀ (r : Amb n ≃ₗᵢ[ℝ] Amb n) (B : LiftLabel (AuxCoarse D) n → ℝ),
      D.uncut (rotConfig r q) (rotConfig r V) *ᵥ liftConj r B =
        liftConj r (D.uncut q V *ᵥ B)

private theorem cut_constant {A : ℕ → ℝ} (h : Ready D X i (A := A))
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n)
    (a : Bg.RotPlane n → ℝ) (x : LiftLabel (X.Grp i) n) :
    (D.kernel X i q V *ᵥ fun Y => a Y.2) x = a x.2 := by
  let P := prediction D X i
  have hp : P *ᵥ (fun Y => a Y.2) = fun x => a x.2 :=
    plane_constant _ (folded_pred_row h.regular h.covariance _ _ _) a
  have hk : D.kernel X i q V = P + (D.kernel X i q V - P) := by abel
  rw [hk, Matrix.add_mulVec, hp, Pi.add_apply, fold_correction]
  by_cases hχ : X.liftCutoff D.grid D.strength D.nextStrength i x.1 q V = 0
  · simp [hχ]
  · have hpos := completion_positive D X i h.regular.lawful h.period q V x.1
      h.log h.small hχ
    have hu := (h.uncut _ _ hpos).1
    rw [aux_correction_const D h.regular h.covariance _ _ hu a]
    simp

private theorem correction_rotate {A : ℕ → ℝ} (h : Ready D X i (A := A))
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n)
    (r : Amb n ≃ₗᵢ[ℝ] Amb n) (B : LiftLabel (X.Grp (i + 1)) n → ℝ) :
    (D.kernel X i (rotConfig r q) (rotConfig r V) - prediction D X i) *ᵥ liftConj r B =
      liftConj r ((D.kernel X i q V - prediction D X i) *ᵥ B) := by
  funext ⟨x, τ⟩
  rw [fold_correction, cutoff_rotate, completeQ_rotate, completeV_rotate, ← conj_pull]
  rw [conj_apply]
  simp_rw [fold_correction]
  by_cases hχ : X.liftCutoff D.grid D.strength D.nextStrength i x q V = 0
  · simp [hχ]
  · have hpos := completion_positive D X i h.regular.lawful h.period q V x
      h.log h.small hχ
    have hu := (h.uncut _ _ hpos).2 r (fun j => B (pull D X i x j.1, j.2))
    rw [aux_correction_rotate D _ _ r _ hu, conj_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ρ _
    ring

private theorem cut_rotate {A : ℕ → ℝ} (h : Ready D X i (A := A))
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n)
    (r : Amb n ≃ₗᵢ[ℝ] Amb n) (B : LiftLabel (X.Grp (i + 1)) n → ℝ) :
    D.kernel X i (rotConfig r q) (rotConfig r V) *ᵥ liftConj r B =
      liftConj r (D.kernel X i q V *ᵥ B) := by
  let P := prediction D X i
  have hk : D.kernel X i q V = P + (D.kernel X i q V - P) := by abel
  have hk' : D.kernel X i (rotConfig r q) (rotConfig r V) =
      P + (D.kernel X i (rotConfig r q) (rotConfig r V) - P) := by abel
  calc
    _ = P *ᵥ liftConj r B +
        (D.kernel X i (rotConfig r q) (rotConfig r V) - P) *ᵥ liftConj r B := by
      nth_rw 1 [hk']
      rw [Matrix.add_mulVec]
    _ = liftConj r (P *ᵥ B) + liftConj r ((D.kernel X i q V - P) *ᵥ B) := by
      rw [correction_rotate D X i h, show P *ᵥ liftConj r B = liftConj r (P *ᵥ B) from
        plane_rotate _ r B]
    _ = _ := by rw [← conj_add, ← Matrix.add_mulVec, ← hk]

private theorem eventually_scale (L : ℕ) :
    ∀ᶠ b : ℝ in atTop, 1 < Real.log b ∧ (L : ℝ) ≤ Real.log b ^ 14 ∧
      2 * Real.log b < Real.sqrt b := by
  have h := (isLittleO_log_rpow_rpow_atTop 1 (show 0 < (1 / 2 : ℝ) by norm_num)).def
    (show 0 < (1 / 4 : ℝ) by norm_num)
  filter_upwards [h, Real.tendsto_log_atTop.eventually_gt_atTop (max 1 (L : ℝ)),
    eventually_ge_atTop (1 : ℝ)] with b hb hl hb1
  have hs : 1 < Real.log b := (le_max_left _ _).trans_lt hl
  have hL : (L : ℝ) < Real.log b := (le_max_right _ _).trans_lt hl
  rw [Real.rpow_one, ← Real.sqrt_eq_rpow, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (zero_lt_one.trans hs), abs_of_nonneg (Real.sqrt_nonneg _)] at hb
  refine ⟨hs, hL.le.trans (by
    calc
      Real.log b = Real.log b ^ 1 := by ring
      _ ≤ Real.log b ^ 14 := pow_le_pow_right₀ hs.le (by norm_num)), ?_⟩
  nlinarith only [hb, Real.sqrt_pos.2 (zero_lt_one.trans_le hb1)]

end SigmaModel.LiftOneProof

namespace SigmaModel

open LiftOneProof

theorem LiftOneEquivariance.proof_of (hUncut : LiftUncutEquivariance.Stmt) :
    LiftOneEquivariance.Stmt := by
  intro n hn L inst hL φ A F σpoly Bpoly d Cjet J
  obtain ⟨b₁, hb₁, hU⟩ := hUncut n hn L hL φ A F σpoly Bpoly d Cjet J
  obtain ⟨b₂, h₂⟩ := Filter.eventually_atTop.1 (eventually_scale L)
  refine ⟨max b₁ b₂, hb₁.trans_le (le_max_left _ _), ?_⟩
  intro D hb hJ hlocal hpos X i hT q V
  have hb' : b₁ ≤ D.strength := (le_max_left _ _).trans hb
  obtain ⟨hs, _, hscale⟩ := h₂ D.strength ((le_max_right _ _).trans hb)
  let h : Ready D X i (A := A) := ⟨hlocal.2.1, hlocal.2.2.2.1, hT, hs,
    hscale, hU D hb' hJ hlocal hpos⟩
  exact ⟨cut_constant D X i h q V, fun r B => cut_rotate D X i h q V r B⟩

end SigmaModel
