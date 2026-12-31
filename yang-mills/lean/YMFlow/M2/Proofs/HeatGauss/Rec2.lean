module

public import YMFlow.M2.Proofs.HeatGauss.Rec
public import YMFlow.M2.Proofs.HeatGauss.Flow
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import YMFlow.M1.Defs.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import YMFlow.M2.Statements.Heat
public import Mathlib.Logic.Equiv.Fin.Basic
public import YMFlow.M1.Statements.Gauss
public import YMFlow.Paper.Defs.S9
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Order
public import YMFlow.Lib.Gaussian.Gaussian02
public import YMFlow.Lib.Gaussian.Gaussian03
import YMFlow.Lib.SUChart.SUChart04

/-!
# x.heatgauss, helper: `u_{j,k}` solves the recursion up to constants, and agrees with `Λ_{j,k}`

From `HeatRec.Uniq` (`heatU` solves (1)) and `HeatRec.Symm` (its kernels are symmetric): `polyK` turns `MKern.lap` into
`𝓛` and `MKern.bilin` into `𝔅`; the kernels of degree `0` are dropped (constants) and the degree invariant bounds
the degrees. With `Λ` of `Flow` for `y_j = poly(Y_j)`, `compare` gives `∂Λ_{j,k} = ∂u_{j,k}`.
-/

public section

noncomputable section

open Finset MvPolynomial

namespace YMFlow.M2.Proofs.HeatGauss

open YMFlow YMFlow.M2

variable {N : ℕ} {Fi Co : Type} [Fintype Fi] [Fintype Co] [DecidableEq Fi] [DecidableEq Co]

/-- `u_{j,k} = Σ_{d<D} poly(U_{j,k,d})`. -/
@[expose] def uK (Γ : Fi → Fi → ℝ) (Y : ℕ → (d : ℕ) → MKern Fi Co N d) (D j k : ℕ) :
    MvPolynomial (MSlot Fi Co N) ℝ :=
  ∑ d ∈ range D, Lib.Gaussian.polyK (heatU Γ Y j k d)

omit [DecidableEq Fi] [DecidableEq Co] in
theorem polyK_sub' {d : ℕ} (F G : MKern Fi Co N d) :
    Lib.Gaussian.polyK (fun s => F s - G s) = Lib.Gaussian.polyK F - Lib.Gaussian.polyK G := by
  simp [Lib.Gaussian.polyK, sub_mul, Finset.sum_sub_distrib]

omit [Fintype Fi] [Fintype Co] [DecidableEq Fi] in
theorem isSymK_heatU (hSym : HeatRec.Symm N) (Γ : Fi → Fi → ℝ) (Y : ℕ → (d : ℕ) → MKern Fi Co N d)
    (j k d : ℕ) : Lib.Gaussian.IsSymK (heatU Γ Y j k d) :=
  fun π s => (hSym Fi Co Γ (fun _ _ => 0) Y).1 j k d π s

theorem polyK_heatQuad (hSym : HeatRec.Symm N) (Γ : Fi → Fi → ℝ) (Y : ℕ → (d : ℕ) → MKern Fi Co N d)
    (j k d : ℕ) :
    Lib.Gaussian.polyK (heatQuad Γ j (fun i _ => heatU Γ Y i) k d) =
      ∑ i : Fin j, ∑ a : Fin (k + 1), if 1 ≤ (i : ℕ) then ∑ p : Fin (d + 1),
        Lib.Gaussian.bilP (Lib.Gaussian.ghat Γ) (Lib.Gaussian.polyK (heatU Γ Y i a (p + 1))) (Lib.Gaussian.polyK (heatU Γ Y (j - i) (k - a) (d - p + 1)))
      else 0 := by
  unfold heatQuad
  rw [Lib.Gaussian.polyK_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Lib.Gaussian.polyK_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hi : 1 ≤ (i : ℕ)
  · simp only [hi, dif_pos, if_true]
    rw [Lib.Gaussian.polyK_sum]
    exact Finset.sum_congr rfl fun p _ =>
      Lib.Gaussian.polyK_bilin Γ _ (isSymK_heatU hSym Γ Y _ _ _) (isSymK_heatU hSym Γ Y _ _ _)
  · simp only [hi, dif_neg, not_false_eq_true, if_false, Finset.sum_const_zero]
    exact Lib.Gaussian.polyK_zero

/-- The step: `(k+1) u_{j,k+1}` is, up to constants, `𝓛 u_{j,k} - ½ Σ 𝔅(u, u)`. -/
theorem uK_rec (Γ : Fi → Fi → ℝ) (hΓ : ∀ x y, Γ x y = Γ y x) (Y : ℕ → (d : ℕ) → MKern Fi Co N d)
    (hY : HeatSeedDeg Y) (hUq : HeatRec.Uniq N) (hSym : HeatRec.Symm N) (n j : ℕ) (hj : 1 ≤ j) (hjn : j ≤ n)
    (k : ℕ) :
    PEq (uK Γ Y (n + 4) j (k + 1) * ((k : MvPolynomial (MSlot Fi Co N) ℝ) + 1))
      (Lib.Gaussian.lapP (Lib.Gaussian.ghat Γ) (uK Γ Y (n + 4) j k) - (1 / 2 : ℝ) • quadS (Lib.Gaussian.ghat Γ) (uK Γ Y (n + 4)) j k) := by
  have S := (hUq Fi Co Γ Y (heatU Γ Y)).mpr rfl
  have hvan : ∀ i, 1 ≤ i → ∀ a d, i + 2 < d → heatU Γ Y i a d = 0 := fun i hi a d hd =>
    heatU_vanish Γ Y hY i hi a d (by omega) fun h => by unfold Lib.SUChart.DegInv at h; omega
  have hA : uK Γ Y (n + 4) j (k + 1) * ((k : MvPolynomial (MSlot Fi Co N) ℝ) + 1) =
      ∑ d ∈ range (n + 4), if d = 0 then 0 else Lib.Gaussian.lapP (Lib.Gaussian.ghat Γ) (Lib.Gaussian.polyK (heatU Γ Y j k (d + 2))) -
        (1 / 2 : ℝ) • Lib.Gaussian.polyK (heatQuad Γ j (fun i _ => heatU Γ Y i) k d) := by
    unfold uK
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ => ?_
    split_ifs with hd
    · subst hd; rw [S.1, Lib.Gaussian.polyK_zero, zero_mul]
    · have e : heatU Γ Y j (k + 1) d = fun s => ((k : ℝ) + 1)⁻¹ *
          (MKern.lap Γ (heatU Γ Y j k (d + 2)) s - 2⁻¹ * heatQuad Γ j (fun i _ => heatU Γ Y i) k d s) :=
        funext (S.2.2 j k d (by omega))
      rw [e, Lib.Gaussian.polyK_const_mul, polyK_sub', Lib.Gaussian.polyK_const_mul, Lib.Gaussian.polyK_lap Γ hΓ (isSymK_heatU hSym Γ Y _ _ _),
        show ((k : MvPolynomial (MSlot Fi Co N) ℝ) + 1) = C ((k : ℝ) + 1) by simp, mul_comm, ← mul_assoc,
        ← map_mul, mul_inv_cancel₀ (by positivity), map_one, one_mul, C_mul', one_div]
  have hB : PEq (∑ d ∈ range (n + 4), if d = 0 then 0 else Lib.Gaussian.lapP (Lib.Gaussian.ghat Γ) (Lib.Gaussian.polyK (heatU Γ Y j k (d + 2))) -
        (1 / 2 : ℝ) • Lib.Gaussian.polyK (heatQuad Γ j (fun i _ => heatU Γ Y i) k d))
      (∑ d ∈ range (n + 4), (Lib.Gaussian.lapP (Lib.Gaussian.ghat Γ) (Lib.Gaussian.polyK (heatU Γ Y j k (d + 2))) -
        (1 / 2 : ℝ) • Lib.Gaussian.polyK (heatQuad Γ j (fun i _ => heatU Γ Y i) k d))) := by
    rw [Finset.sum_range_succ' _ (n + 3), Finset.sum_range_succ' (fun d => Lib.Gaussian.lapP (Lib.Gaussian.ghat Γ)
      (Lib.Gaussian.polyK (heatU Γ Y j k (d + 2))) - (1 / 2 : ℝ) • Lib.Gaussian.polyK (heatQuad Γ j (fun i _ => heatU Γ Y i) k d)) (n + 3)]
    simp only [Nat.succ_ne_zero, if_false, if_true]
    refine PEq.add' (PEq.rfl' _) (PEq.symm' ?_)
    have h2 := Lib.Gaussian.totalDegree_polyK (heatU Γ Y j k (0 + 2))
    have hL0 : (Lib.Gaussian.lapP (Lib.Gaussian.ghat Γ) (Lib.Gaussian.polyK (heatU Γ Y j k (0 + 2)))).totalDegree = 0 :=
      Nat.le_zero.1 ((Lib.Gaussian.totalDegree_lapP _ _).trans (by omega))
    have hQ0 : (Lib.Gaussian.polyK (heatQuad Γ j (fun i _ => heatU Γ Y i) k 0)).totalDegree = 0 :=
      Nat.le_zero.1 (Lib.Gaussian.totalDegree_polyK _)
    have := (PEq.zero_of_totalDegree hL0).sub' ((PEq.zero_of_totalDegree hQ0).smul' (1 / 2 : ℝ))
    rwa [smul_zero, sub_zero] at this
  have hC : ∑ d ∈ range (n + 4), (Lib.Gaussian.lapP (Lib.Gaussian.ghat Γ) (Lib.Gaussian.polyK (heatU Γ Y j k (d + 2))) -
        (1 / 2 : ℝ) • Lib.Gaussian.polyK (heatQuad Γ j (fun i _ => heatU Γ Y i) k d)) =
      Lib.Gaussian.lapP (Lib.Gaussian.ghat Γ) (uK Γ Y (n + 4) j k) -
        (1 / 2 : ℝ) • ∑ d ∈ range (n + 4), Lib.Gaussian.polyK (heatQuad Γ j (fun i _ => heatU Γ Y i) k d) := by
    rw [Finset.sum_sub_distrib, ← Finset.smul_sum]
    congr 1
    have h1 : ∑ d ∈ range (n + 4 + 2), Lib.Gaussian.polyK (heatU Γ Y j k d) = uK Γ Y (n + 4) j k := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, hvan j hj k (n + 4) (by omega),
        hvan j hj k (n + 4 + 1) (by omega)]
      simp only [Lib.Gaussian.polyK_zero, add_zero]
      rfl
    rw [← h1, Finset.sum_range_succ' _ (n + 4 + 1), Finset.sum_range_succ' _ (n + 4), S.1, Lib.Gaussian.polyK_zero,
      add_zero, Lib.Gaussian.lapP_add, Lib.Gaussian.lapP_sum, Lib.Gaussian.lapP_eq_zero _ (Lib.Gaussian.totalDegree_polyK _), add_zero]
  have hD : ∑ d ∈ range (n + 4), Lib.Gaussian.polyK (heatQuad Γ j (fun i _ => heatU Γ Y i) k d) =
      quadS (Lib.Gaussian.ghat Γ) (uK Γ Y (n + 4)) j k := by
    simp only [polyK_heatQuad hSym]
    rw [Finset.sum_comm]
    unfold quadS
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs with hi
    · refine bil_tri _ (fun d => Lib.Gaussian.polyK (heatU Γ Y i a d)) (fun d => Lib.Gaussian.polyK (heatU Γ Y (j - i) (k - a) d))
        (by simp only [S.1, Lib.Gaussian.polyK_zero]) (by simp only [S.1, Lib.Gaussian.polyK_zero]) (j + 3) (n + 4) (by omega) ?_
      intro p p' hpp
      by_cases h1 : (i : ℕ) + 2 < p + 1
      · simp only [hvan i hi a _ h1, Lib.Gaussian.polyK_zero, bilP_zero_left]
      · have hi2 := i.2
        simp only [hvan (j - i) (by omega) (k - a) (p' + 1) (by omega), Lib.Gaussian.polyK_zero, bilP_zero_right]
    · simp
  rw [hA]
  exact hB.trans' (by rw [hC, hD]; exact PEq.rfl' _)

/-- The initial value: `u_{j,0}` is the polynomial of the seed `Y_j` up to a constant. -/
theorem uK_init (Γ : Fi → Fi → ℝ) (Y : ℕ → (d : ℕ) → MKern Fi Co N d) (hY : HeatSeedDeg Y)
    (hUq : HeatRec.Uniq N) (n j : ℕ) (hj : 1 ≤ j) (hjn : j ≤ n) :
    PEq (uK Γ Y (n + 4) j 0) (Lib.Gaussian.polyF (Y j) (j + 2)) := by
  have S := (hUq Fi Co Γ Y (heatU Γ Y)).mpr rfl
  have e : Lib.Gaussian.polyF (Y j) (j + 2) = ∑ d ∈ range (n + 4), Lib.Gaussian.polyK (Y j d) := by
    unfold Lib.Gaussian.polyF
    refine Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun d _ hd => ?_
    simp only [mem_range, not_lt] at hd
    rw [hY j hj d (Or.inl (by omega)), Lib.Gaussian.polyK_zero]
  rw [e]
  unfold uK
  rw [Finset.sum_range_succ', Finset.sum_range_succ' (fun d => Lib.Gaussian.polyK (Y j d))]
  refine PEq.add' (PEq.sum' _ fun d _ => ?_) ?_
  · rw [S.2.1 j (d + 1) (by omega), Lib.Gaussian.polyK_msym]
    exact PEq.rfl' _
  · rw [S.1, Lib.Gaussian.polyK_zero]
    exact (PEq.zero_of_totalDegree (Nat.le_zero.1 (Lib.Gaussian.totalDegree_polyK _))).symm'

/-- The power series `y = Σ_{j ≥ 1} s^j poly(Y_j)`. -/
@[expose] def seedSeries (Y : ℕ → (d : ℕ) → MKern Fi Co N d) : PowerSeries (MvPolynomial (MSlot Fi Co N) ℝ) :=
  PowerSeries.mk fun j => if j = 0 then 0 else Lib.Gaussian.polyF (Y j) (j + 2)

omit [DecidableEq Fi] [DecidableEq Co] in
theorem constantCoeff_seedSeries (Y : ℕ → (d : ℕ) → MKern Fi Co N d) :
    PowerSeries.constantCoeff (seedSeries Y) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, seedSeries, PowerSeries.coeff_mk, if_pos rfl]

/-- `Λ_{j,k}` and `u_{j,k}` have the same first derivatives. -/
theorem lam_peq_uK (Γ : Fi → Fi → ℝ) (hΓ : ∀ x y, Γ x y = Γ y x) (Y : ℕ → (d : ℕ) → MKern Fi Co N d)
    (hY : HeatSeedDeg Y) (hUq : HeatRec.Uniq N) (hSym : HeatRec.Symm N) (n : ℕ) :
    ∀ j, 1 ≤ j → j ≤ n → ∀ k,
      PEq (lam (Lib.Gaussian.ghat Γ) (expS (seedSeries Y) n) n j k) (uK Γ Y (n + 4) j k) := by
  have hy := constantCoeff_seedSeries Y
  have hE := constantCoeff_expS _ hy n
  refine compare (Lib.Gaussian.ghat Γ) _ _ n ?_ (fun j hj hjn k => uK_rec Γ hΓ Y hY hUq hSym n j hj hjn k) ?_
  · intro j hj hjn k
    have h := lam_rec (Lib.Gaussian.ghat Γ) hE n j hjn k
    rw [antidiag_quadS _ _ (lam_zero (Lib.Gaussian.ghat Γ) hE n)] at h
    rw [show lam (Lib.Gaussian.ghat Γ) (expS (seedSeries Y) n) n j (k + 1) * ((k : MvPolynomial (MSlot Fi Co N) ℝ) + 1) =
      Lib.Gaussian.lapP (Lib.Gaussian.ghat Γ) (lam (Lib.Gaussian.ghat Γ) (expS (seedSeries Y) n) n j k) -
        (1 / 2 : ℝ) • quadS (Lib.Gaussian.ghat Γ) (lam (Lib.Gaussian.ghat Γ) (expS (seedSeries Y) n) n) j k by
      rw [← sub_eq_zero, ← h]; abel]
    exact PEq.rfl' _
  · intro j hj hjn
    rw [lam_time_zero (Lib.Gaussian.ghat Γ) hy n j hjn, seedSeries, PowerSeries.coeff_mk, if_neg (by omega)]
    exact (uK_init Γ Y hY hUq n j hj hjn).symm'

end YMFlow.M2.Proofs.HeatGauss
