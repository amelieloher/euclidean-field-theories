module

public import YMFlow.M1.Proofs.Data.WBound
public import YMFlow.M1.Defs.Derivs
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import YMFlow.Lib.Graphs.Graphs07
import YMFlow.Lib.OneStep.OneStep04
public import YMFlow.Lib.OneStep.OneStep05
import YMFlow.Lib.Series.Series01
import YMFlow.Lib.Torus.Torus08

/-!
# (e.everyfield) for the terms `β a'_Y ∘ θ_x`
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace YMFlow.M1.Data

open YMFlow

variable {N : ℕ}

theorem W_every {c0 : ℝ} {Cj : ℕ → ℝ} (W : LocalTerms N c0 Cj) {L : ℕ+} (κ s : ℝ)
    (hS : Facts.SU.Stmt N) {Cm : ℝ} (hC : Lib.OneStep.CmProp N 6 Cm) (hs0 : 0 < s) (hs1 : s ≤ 1)
    (A : Field (Torus L) (Lie N)) (e₁ : Link (Torus L)) (R' : ℝ) (hR : 0 ≤ R') {j : ℕ} (hj : j < 6) :
    everyFieldSum (torusDecompOf L W.a κ s) A e₁ R' j ≤
      ENNReal.ofReal (|κ| * s ^ (j + 1) * Lib.OneStep.CW c0 Cm 0 j R' (Cj (j + 1))) := by
  classical
  have hc := Lib.OneStep.coverTerms_torus L W.a κ s W.dep (fun Y V => Lib.OneStep.contDiffAt_of_isCk W Y V 6)
  have hsupp : ∀ i : Pt (Torus L) × Finset (Link ℤ), (torusDecompOf L W.a κ s).supp i =
      torusImage i.1 i.2 := hc.supp
  set P : Pt (Torus L) × Finset (Link ℤ) → Prop := fun i => e₁ ∈ (torusDecompOf L W.a κ s).supp i ∧
    ∃ f ∈ (torusDecompOf L W.a κ s).supp i, R' ≤ (ldist e₁ f : ℝ) with hP
  rw [Lib.Series.everyFieldSum_eq (torusDecompOf L W.a κ s) A e₁ R' j P (fun i => Iff.rfl)]
  refine W_sum_le W κ s hS hC hs0 hs1 (by omega) 0 le_rfl A e₁ R' hR P (fun i hi => ?_)
  obtain ⟨he, f, hf, hRf⟩ := hi
  rw [hsupp] at he hf
  exact hRf.trans ((Nat.cast_le.2 (Lib.Torus.ldist_le_sdiam he hf)).trans
    (Nat.cast_le.2 (Lib.Graphs.sdiam_torusImage_le i.1 i.2)))

theorem W_every_conv {c0 : ℝ} {Cj : ℕ → ℝ} (W : LocalTerms N c0 Cj) {L : ℕ+} (β : ℝ) (hβ : 3 ≤ β)
    (hS : Facts.SU.Stmt N) {Cm : ℝ} (hC : Lib.OneStep.CmProp N 6 Cm)
    (A : Field (Torus L) (Lie N)) (e₁ : Link (Torus L)) (R' : ℝ) (hR : 0 ≤ R') {j : ℕ} (hj : j < 6) :
    everyFieldSum (torusDecompOf L W.a β (β ^ (-(1 / 2 : ℝ)))) A e₁ R' j ≤
      ENNReal.ofReal (Lib.OneStep.CWtot c0 Cm Cj * β * Real.exp (-((c0 / 2) * R') / (1 + Real.log β ^ 2))) := by
  have hβ0 : 0 < β := by linarith
  have hs0 : 0 < β ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hβ0 _
  have hs1 : β ^ (-(1 / 2 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  refine (W_every W β _ hS hC hs0 hs1 A e₁ R' hR hj).trans ?_
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Lib.OneStep.CW_R, abs_of_pos hβ0]
  have hsp : (β ^ (-(1 / 2 : ℝ))) ^ (j + 1) ≤ 1 := pow_le_one₀ hs0.le hs1
  have hex : Real.exp (-(c0 * R') / 2) ≤ Real.exp (-((c0 / 2) * R') / (1 + Real.log β ^ 2)) := by
    apply Real.exp_le_exp.2
    have hc0 := W.c_pos
    have h1 : 0 ≤ c0 * R' := mul_nonneg hc0.le hR
    have h2 : (c0 / 2) * R' / (1 + Real.log β ^ 2) ≤ (c0 * R') / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [sq_nonneg (Real.log β)]
    have e2 : -(c0 * R') / 2 = -((c0 * R') / 2) := by ring
    have e3 : -((c0 / 2) * R') / (1 + Real.log β ^ 2) = -((c0 / 2) * R' / (1 + Real.log β ^ 2)) := by ring
    rw [e2, e3]
    linarith
  have hCW := Lib.OneStep.CW_le_tot c0 Cm Cj hj
  have hexp0 : 0 ≤ Real.exp (-(c0 * R') / 2) := (Real.exp_pos _).le
  have h1 : β * (β ^ (-(1 / 2 : ℝ))) ^ (j + 1) ≤ β := by nlinarith
  have hd : 0 ≤ Lib.OneStep.CWtot c0 Cm Cj * Real.exp (-((c0 / 2) * R') / (1 + Real.log β ^ 2)) :=
    mul_nonneg (Lib.OneStep.CWtot_nonneg _ _ _) (Real.exp_pos _).le
  have hbd : Lib.OneStep.CW c0 Cm 0 j 0 (Cj (j + 1)) * Real.exp (-(c0 * R') / 2) ≤
      Lib.OneStep.CWtot c0 Cm Cj * Real.exp (-((c0 / 2) * R') / (1 + Real.log β ^ 2)) := by
    by_cases hsg : 0 ≤ Lib.OneStep.CW c0 Cm 0 j 0 (Cj (j + 1))
    · exact mul_le_mul hCW hex hexp0 (Lib.OneStep.CWtot_nonneg _ _ _)
    · push Not at hsg
      exact (mul_nonpos_of_nonpos_of_nonneg hsg.le hexp0).trans hd
  have hk : 0 ≤ β * (β ^ (-(1 / 2 : ℝ))) ^ (j + 1) := by positivity
  calc β * (β ^ (-(1 / 2 : ℝ))) ^ (j + 1) * (Lib.OneStep.CW c0 Cm 0 j 0 (Cj (j + 1)) * Real.exp (-(c0 * R') / 2))
      ≤ β * (β ^ (-(1 / 2 : ℝ))) ^ (j + 1) *
        (Lib.OneStep.CWtot c0 Cm Cj * Real.exp (-((c0 / 2) * R') / (1 + Real.log β ^ 2))) :=
        mul_le_mul_of_nonneg_left hbd hk
    _ ≤ β * (Lib.OneStep.CWtot c0 Cm Cj * Real.exp (-((c0 / 2) * R') / (1 + Real.log β ^ 2))) :=
        mul_le_mul_of_nonneg_right h1 hd
    _ = _ := by ring

end YMFlow.M1.Data
