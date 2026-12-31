module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.PSeries
public import YMFlow.M3.Statements.Common
public import YMFlow.Lib.Ward.Ward08

/-!
# YMFlow.Lib.Ward.RJ1

Library subject `Ward`: declarations used by other proofs and the proof declarations they need,
copied here unchanged except for their names. Sources:

- `YMFlow.M3.Proofs.Reduction.Pair`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Ward

open YMFlow
variable {N : ℕ} {c₀ : ℝ} {Cj₀ : ℕ → ℝ}

theorem kap_inv (e : Link ℤ) : YMFlow.Lib.Laplace.th1 (linkSites.inv e) = -YMFlow.Lib.Laplace.th1 e := by
  obtain ⟨x, d⟩ := e
  simp only [YMFlow.Lib.Laplace.th1, linkSites, unit]
  split_ifs with h
  · subst h; simp
  · simp

theorem kU_inv (e : Link ℤ) :
    YMFlow.Lib.Misc.kU (midpt (linkSites.inv e)) (ptR (linkSites.inv e).1) = YMFlow.Lib.Misc.kU (midpt e) (ptR e.1) + YMFlow.Lib.Laplace.th1 e := by
  obtain ⟨x, d⟩ := e
  simp only [YMFlow.Lib.Misc.kU, YMFlow.Lib.Laplace.th1, midpt, ptR, linkSites, unit]
  fin_cases d <;> simp [ptR]
  ring

theorem tgt_inv (e : Link ℤ) : (linkSites.inv e).tgt = -e.1 := by
  simp [linkSites, Link.tgt]

theorem fst_inv (e : Link ℤ) : (linkSites.inv e).1 = -e.tgt := by
  simp [linkSites, Link.tgt]; abel

/-- **`𝒟` is odd under the inversion.** -/
theorem Dmat_inv (X : Lie N) (t : ℝ) (e : Link ℤ) (x : Pt ℤ) :
    YMFlow.Lib.SUChart.Dmat X t (linkSites.inv e) (-x) = -YMFlow.Lib.SUChart.Dmat X t e x := by
  unfold YMFlow.Lib.SUChart.Dmat
  rw [YMFlow.Lib.SUChart.Upsilon_eq, YMFlow.Lib.SUChart.Upsilon_eq, kU_inv, kap_inv, tgt_inv, fst_inv]
  have e1 : (-e.1 = -x) ↔ e.1 = x := neg_inj
  have e2 : (-e.tgt = -x) ↔ e.tgt = x := neg_inj
  simp only [e1, e2]
  have hx := YMFlow.Lib.Misc.tgt_ne e
  by_cases h1 : e.1 = x
  · have h2 : ¬ e.tgt = x := fun h => hx (h1.trans h.symm)
    simp only [h1, h2, if_true, if_false, one_smul, zero_smul, sub_zero, zero_sub, mul_neg, mul_one, neg_neg]
    rw [← YMFlow.Lib.SUChart.ex_add]
    congr 1; ring
  · by_cases h2 : e.tgt = x
    · simp only [h1, h2, if_true, if_false, one_smul, zero_smul, sub_zero, zero_sub, mul_neg, mul_one]
      rw [add_mul, YMFlow.Lib.SUChart.ex_add]
    · simp [h1, h2]

theorem Dker0_inv (X : Lie N) (n : Fin 3) (e : Link ℤ) (x : Pt ℤ) :
    Dker0 X n (linkSites.inv e) (-x) = -Dker0 X n e x := by
  rw [YMFlow.Lib.SUChart.Dker0_apply, YMFlow.Lib.SUChart.Dker0_apply]
  funext α β
  simp only [YMFlow.Lib.Taylor.tcM_Scaling, Dmat_inv, Matrix.neg_apply]
  exact YMFlow.Lib.Torus.taylorCoeff_fun_neg _ _

/-- **`𝒮𝒟*` commutes with the inversion** if `𝒮` does. -/
theorem nOf_inv (X : Lie N) {S : TKer N (Pt ℤ) (Pt ℤ)} (hS : S.CommInversion ptSites ptSites) :
    (YMFlow.M3.nOf X S).CommInversion ptSites linkSites := by
  intro n x e
  have key : ∀ a b : Fin 3, ∑' y, S a (-x) y * (Dker0 X).adj b y (linkSites.inv e) =
      -∑' y, S a x y * (Dker0 X).adj b y e := fun a b => by
    rw [← (Equiv.neg (Pt ℤ)).tsum_eq, ← tsum_neg]
    refine tsum_congr fun y => ?_
    have h1 := hS a x y
    simp only [ptSites, one_mul, one_smul] at h1
    show S a (-x) (-y) * ((Dker0 X) b (linkSites.inv e) (-y)).transpose = -(S a x y * ((Dker0 X) b e y).transpose)
    rw [Dker0_inv, h1, Matrix.transpose_neg, mul_neg]
  have e1 : (S.mul (Dker0 X).adj) n (-x) (linkSites.inv e) = -(S.mul (Dker0 X).adj) n x e := by
    unfold TKer.mul
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs
    · exact key a b
    · exact neg_zero.symm
  show ((1 : ℝ) * -1) • (S.mul (Dker0 X).adj) n (-x) (linkSites.inv e) = (S.mul (Dker0 X).adj) n x e
  rw [e1, one_mul, neg_smul, one_smul, neg_neg]

/-- Polynomial growth of the coefficients from a bound by powers of the weights. -/
theorem poly_of_gg {S S' : Type} {dS : SiteData S} {dS' : SiteData S'} {F : TKer N S S'}
    (h : GG (wS dS) (wS dS') (tl F.lab)) : F.PolyGrowth dS dS' := by
  obtain ⟨K, C, hC, hk⟩ := h
  refine ⟨max C (2 * K), fun n s s' α β => ?_⟩
  have a0 := YMFlow.Lib.Misc.enorm4_nonneg (dS.pos s)
  have b0 := YMFlow.Lib.Misc.enorm4_nonneg (dS'.pos s')
  set B := 1 + enorm4 (dS.pos s) + enorm4 (dS'.pos s')
  have hB : 1 ≤ B := by linarith
  have h1 : |F n s s' α β| ≤ C * (wS dS (s, α) ^ K * wS dS' (s', β) ^ K) :=
    (abs_le_n3 (tl F.lab (s, α) (s', β)) n).trans (hk (s, α) (s', β))
  have h2 : wS dS (s, α) ^ K * wS dS' (s', β) ^ K ≤ B ^ (2 * K) := by
    rw [pow_mul, sq, mul_pow]
    unfold wS
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) K)
      (pow_le_pow_left₀ (by positivity) (by linarith) K) (by positivity) (by positivity)
  have h3 : B ^ (2 * K) ≤ B ^ (max C (2 * K)) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hB (by push_cast; exact le_max_right _ _)
  calc |F n s s' α β| ≤ C * B ^ (max C (2 * K)) :=
        h1.trans (mul_le_mul_of_nonneg_left (h2.trans h3) hC)
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

end YMFlow.Lib.Ward
