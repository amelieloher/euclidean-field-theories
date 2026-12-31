module

public import SigmaModel.Statements.Lift.Assembly
public import SigmaModel.Proofs.Lift.Bands.CellSquare
public import SigmaModel.Proofs.Bg.Lp.Tools.MixedNorm
public import SigmaModel.Proofs.Lift.SquareSum.FiniteYoung
public import SigmaModel.Proofs.Lift.SquareSum.KernelAct

/-!
# Spatial square function for a sum of predictions

`LiftSquareSum`, L4175–L4178 and L4224–L4236. Apply the nested-cell
estimate to the gradient sum, Minkowski to each band, and finite Young on
the scale index. The band kernel is dominated uniformly for all L ≥ 2.
-/

public section

open MeasureTheory
open scoped Matrix ENNReal

namespace SigmaModel

open Bg.MixedNorm (squareNorm)

namespace LiftSquareSum

private theorem bandWeight_le {L ε : ℝ} (hL : 2 ≤ L) (hε : 0 ≤ ε) (n : ℕ) :
    L ^ (-ε * (n : ℝ)) ≤ ((2 : ℝ) ^ ε)⁻¹ ^ n := by
  calc
    _ ≤ (2 : ℝ) ^ (-ε * (n : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) hL
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hε) (Nat.cast_nonneg _))
    _ = _ := by
      rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast,
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]

private theorem gradient_sum_eq {Ω E : Type} [AddCommGroup E] [Module ℝ E]
    (X : TorusChain) (g : ℕ → StepGrid) (C : ℕ → Lattice → Lattice → ℝ)
    (i k : ℕ) (f : ∀ j : ℕ, X.Grp (i + j) → Ω → E) :
    liftSpatialGrad (X.per i).step (fun x ω => ∑ j ∈ Finset.range (k + 1),
      liftKernelAct (X.liftPred g C i j) (f j) x ω) =
      ∑ j : Fin (k + 1), liftKernelAct (X.liftGradPred g C i j) (f j) := by
  have heq : (fun x ω => ∑ j ∈ Finset.range (k + 1),
      liftKernelAct (X.liftPred g C i j) (f j) x ω) =
        ∑ j : Fin (k + 1), liftKernelAct (X.liftPred g C i j) (f j) := by
    funext x ω
    simp only [Finset.sum_apply]
    exact (Fin.sum_univ_eq_sum_range
      (fun j => liftKernelAct (X.liftPred g C i j) (f j) x ω) (k + 1)).symm
  rw [heq, ← liftKernelAct_gradKer]
  rw [liftKernelAct_finsetSum (Matrix.of (gradKer (X.per i).step)) Finset.univ
    (fun j : Fin (k + 1) => liftKernelAct (X.liftPred g C i j) (f j))]
  exact Finset.sum_congr rfl fun j _ =>
    (liftKernelAct_mul (Matrix.of (gradKer (X.per i).step)) (X.liftPred g C i j) (f j)).symm

end LiftSquareSum

open LiftSquareSum in
theorem LiftSquareSum.proof_of (hBands : LiftBands.Stmt) : LiftSquareSum.Stmt := by
  intro A F
  obtain ⟨B, ε, L₀, hB, hε, hL₀, hBands⟩ := hBands A F
  let a : ℝ := (2 : ℝ) ^ ε
  have ha : 1 < a := by
    dsimp [a]
    simpa only [Real.one_rpow] using
      Real.rpow_lt_rpow (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) < 2) hε
  let w : ℤ → ℝ := fun z => a⁻¹ ^ (z.natAbs - 1)
  obtain ⟨hw, hwMass⟩ := Bg.MixedNorm.proof.2.2.2.2.2.2.2 a ha
  change Summable w at hw
  change (∑' z, w z) = 3 + 2 / (a - 1) at hwMass
  let W : ℤ → ℝ := fun z => B * w z
  let M : ℝ := B * (3 + 2 / (a - 1))
  have hM : 0 < M := by dsimp [M]; positivity
  have hW : ∀ z, 0 ≤ W z := fun z => by
    dsimp [W, w]
    exact mul_nonneg hB.le (pow_nonneg (inv_nonneg.mpr (by linarith)) _)
  have hWs : Summable W := hw.mul_left B
  have hWM : (∑' z, W z) = M := by
    change (∑' z, B * w z) = M
    rw [tsum_mul_left, hwMass]
  refine ⟨L₀, hL₀, fun p hp => ⟨(p - 1) * M ^ 2, ?_, ?_⟩⟩
  · exact mul_pos (by linarith) (pow_pos hM _)
  intro φ L hφ hL g hg κ C hForm hTower i k X hX Ω E _ _ _ μ f hf
  have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL₀.trans hL
  let v (j : Fin (k + 1)) := liftKernelAct (X.liftGradPred g C i j) (f j)
  let d := ∑ j, v j
  have hv (j : Fin (k + 1)) (e : EdgeOf (X.Grp i)) :
      MemLp (v j e) (ENNReal.ofReal p) μ :=
    liftKernelAct_memLp _ _ (hf j (Nat.lt_succ_iff.mp j.isLt)) e
  have hd (e : EdgeOf (X.Grp i)) : MemLp (d e) (ENNReal.ofReal p) μ := by
    have hEq : d e = fun ω => ∑ j, v j e ω := by
      funext ω
      simp only [d, Finset.sum_apply]
    rw [hEq]
    exact memLp_finsetSum Finset.univ (fun j _ => hv j e)
  have hcell := LiftCellSquare.proof φ L hφ (by omega) i k X hX μ p d hp hd
  let H (h : Fin (k + 1)) := squareNorm μ p (liftKernelAct (X.liftBand g i k h) d)
  let b (j : Fin (k + 1)) := squareNorm μ p (f j)
  let e (j : Fin (k + 1)) : ℤ := (j : ℕ)
  have he : Function.Injective e := fun j l h => Fin.ext (Int.ofNat.inj h)
  have hentry (h j : Fin (k + 1)) :
      squareNorm μ p (liftKernelAct (X.liftBand g i k h) (v j)) ≤ W (e h - e j) * b j := by
    obtain ⟨_, hj⟩ := hBands φ L hφ hL hg κ C hForm hTower i k h j X
      (Nat.lt_succ_iff.mp h.isLt) (Nat.lt_succ_iff.mp j.isLt) hX μ p (f j) hp
      (hf j (Nat.lt_succ_iff.mp j.isLt))
    rw [liftKernelAct_mul] at hj
    refine hj.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    exact mul_le_mul_of_nonneg_left (bandWeight_le hL2 hε.le _) hB.le
  have hH (h : Fin (k + 1)) : H h ≤ ∑ j, W (e h - e j) * b j := by
    let K := X.liftBand g i k h
    change squareNorm μ p (liftKernelAct K (∑ j, v j)) ≤ _
    rw [liftKernelAct_finsetSum K Finset.univ v]
    refine (Bg.MixedNorm.proof.1 Ω (EdgeOf (X.Grp i)) (Fin (k + 1)) E μ p
      (fun j => liftKernelAct K (v j)) (by linarith)
      (fun j x => liftKernelAct_memLp K (v j) (hv j) x)).trans ?_
    exact Finset.sum_le_sum fun j _ => hentry h j
  have hsq : (∑ h, H h ^ 2) ≤ M ^ 2 * ∑ j, b j ^ 2 := by
    calc
      _ ≤ ∑ h : Fin (k + 1), (∑ j, W (e h - e j) * b j) ^ 2 :=
        Finset.sum_le_sum fun h _ => pow_le_pow_left₀ (Real.sqrt_nonneg _) (hH h) _
      _ ≤ _ := by
        simpa only [hWM] using Tools.finite_convolution_square_le e e he he W hW hWs b
  have hcells : squareNorm μ p d ^ 2 ≤ (p - 1) * ∑ h, H h ^ 2 := by
    have hEq := Fin.sum_univ_eq_sum_range
      (fun h => squareNorm μ p (liftKernelAct (X.liftBand g i k h) d) ^ 2) (k + 1)
    change (∑ h, H h ^ 2) = _ at hEq
    rw [hEq]
    exact hcell
  have hbEq : (∑ j, b j ^ 2) =
      ∑ j ∈ Finset.range (k + 1), squareNorm μ p (f j) ^ 2 :=
    Fin.sum_univ_eq_sum_range (fun j => squareNorm μ p (f j) ^ 2) (k + 1)
  dsimp only
  rw [gradient_sum_eq X g C i k f]
  refine ⟨hd, ?_⟩
  change squareNorm μ p d ^ 2 ≤ _
  rw [← hbEq, mul_assoc]
  exact hcells.trans (mul_le_mul_of_nonneg_left hsq (by linarith))

end SigmaModel
