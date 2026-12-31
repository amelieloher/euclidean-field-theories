module

public import YMFlow.M1.Proofs.Data.PartD
public import YMFlow.M1.Statements.Laws
import YMFlow.Lib.OneStep.OneStep05

/-!
# Statement 6.4(d), last clause
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace YMFlow.M1.Data

open YMFlow

variable {N : ℕ} {ε : ℝ}

theorem beta_rpow_pos_le {β : ℝ} (h : 3 ≤ β) :
    0 < β ^ (-(1 / 2 : ℝ)) ∧ β ^ (-(1 / 2 : ℝ)) ≤ 1 :=
  ⟨Real.rpow_pos_of_pos (by linarith) _,
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)⟩

/-- `β W̃_m(exp(sA))` is the torus sum of the terms `β a'_Y ∘ θ_x` of the admissible family. -/
theorem Wt_eq {K : Construction N ε} {Cj : ℕ → ℝ} (F : Flow K) (m : ℕ) (hm : F.Def m)
    (W : LocalTerms N K.c Cj) (hWa : W.a = F.Wterm m hm)
    (hWt : ∀ U, F.Wt m hm U = torusSum (F.Wterm m hm) U) (s : ℝ)
    (A : Field (Torus (F.side m)) (Lie N)) :
    F.βs m * F.Wt m hm (expField (s • A)) = ∑ x : Pt (Torus (F.side m)), ∑' Y : Finset (Link ℤ),
      F.βs m * torusTerm (W.a Y) x (expField (s • A)) := by
  rw [hWt, hWa]
  unfold torusSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← tsum_mul_left]
  rfl

theorem partDW (hS : Facts.SU.Stmt N) (hE : Facts.Calc.ExpBoundsStmt N) (K : Construction N ε)
    (hN : Normal.Stmt N ε K) : Data.PartDW N ε K := by
  obtain ⟨Cm, hC⟩ := Lib.OneStep.exists_CmProp hE 6
  obtain ⟨-, -, Cj, -, hd⟩ := hN
  intro D hD
  refine ⟨∑ j ∈ Finset.range 6, |Lib.OneStep.CW K.c Cm D j 0 (Cj (j + 1))|, ?_⟩
  intro F m hm j hj A e₁ Xs hXs
  obtain ⟨d, hWa, -, -, hWt, -⟩ := hd F m hm
  obtain ⟨hs0, hs1⟩ := beta_rpow_pos_le d.three_le
  have hCW : Lib.OneStep.CW K.c Cm D j 0 (Cj (j + 1)) ≤ ∑ j ∈ Finset.range 6, |Lib.OneStep.CW K.c Cm D j 0 (Cj (j + 1))| :=
    (le_abs_self _).trans (Finset.single_le_sum (f := fun j => |Lib.OneStep.CW K.c Cm D j 0 (Cj (j + 1))|)
      (fun _ _ => abs_nonneg _) (Finset.mem_range.2 hj))
  have hβ : 0 < F.βs m := by linarith [d.three_le]
  refine (torus_bound_W d.W (F.βs m) _ hS hC hs0 hs1 _
    (fun A' => Wt_eq F m hm d.W hWa hWt _ A') (by omega) D hD A e₁ Xs hXs).trans ?_
  refine ENNReal.ofReal_le_ofReal ?_
  rw [abs_of_pos hβ]
  have hp : 0 ≤ F.βs m * (F.βs m ^ (-(1 / 2 : ℝ))) ^ (j + 1) := by positivity
  calc F.βs m * (F.βs m ^ (-(1 / 2 : ℝ))) ^ (j + 1) * Lib.OneStep.CW K.c Cm D j 0 (Cj (j + 1))
      ≤ F.βs m * (F.βs m ^ (-(1 / 2 : ℝ))) ^ (j + 1) * _ := mul_le_mul_of_nonneg_left hCW hp
    _ = _ := by ring

end YMFlow.M1.Data
