module

public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Normed.Group.Tannery
public import YMFlow.M1.Statements.Facts
public import YMFlow.M2.Statements.Contraction
public import YMFlow.M2.Statements.OneLoop
public import YMFlow.Lib.Laplace.Laplace06
public import YMFlow.Lib.Misc.Misc24
public import YMFlow.Lib.Misc.Misc25
public import YMFlow.Lib.OneStep.OneStep02
public import YMFlow.Lib.Resolvent.Resolvent03
public import YMFlow.Lib.SUChart.SUChart07
public import YMFlow.Lib.Series.Series03
public import YMFlow.Lib.Series.Series05
public import YMFlow.Lib.Series.Series07

/-!
# YMFlow.Lib.Misc.Misc26

Library subject `Misc`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M2.Proofs.Covariant.TrS`
- `YMFlow.M2.Proofs.ThirdStep.Pull`
- `YMFlow.M2.Proofs.CriticalField.Stat`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Misc

open YMFlow Complex Set MeasureTheory Filter Topology Metric
open scoped ComplexOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **Uniform spectral bounds** on a compact parameter set. -/
theorem spec_unif [Nonempty ι] {J : Set ℝ} (hJ : IsCompact J) {O : ℝ → TKernel ι ι} {c C : ℝ}
    (hc : 0 < c) (hC : 0 ≤ C) (hb : ∀ s ∈ J, ∀ w i j, ‖(O s).toC 0 0 w i j‖ ≤ C * Real.exp (-(c * pdist w 0)))
    (hca : ∀ w i j, ContinuousOn (fun s => (O s).toC 0 0 w i j) J)
    (hpd : ∀ s ∈ J, ∀ k, (msym (O s) k).PosDef) :
    ∃ L H : ℝ, 0 < L ∧ L ≤ H ∧ ∀ s ∈ J, L ≤ (O s).specLo ∧ (O s).specHi ≤ H := by
  have hsym := sym_contOn hc hb hca
  obtain ⟨B1, -, hB1⟩ := frob_unif hJ (g := fun M => M) (a := fun s w => (O s).toC 0 0 w) hsym
  obtain ⟨B2, hB2, hB2'⟩ := frob_unif hJ (g := fun M => M⁻¹) (a := fun s w => (O s).toC 0 0 w)
    (inv_contOn hsym fun q hq => (hpd q.1 hq.1 q.2).isUnit)
  refine ⟨B2⁻¹, max B1 B2⁻¹, inv_pos.2 hB2, le_max_right _ _, fun s hs => ⟨?_, ?_⟩⟩
  · have hed : YMFlow.Lib.Series.ED fun w => (O s).toC 0 0 w := ⟨c, C, hc, hC, hb s hs⟩
    have hpos := specLo_pos hed (hpd s hs)
    unfold TKernel.specLo at hpos ⊢
    have hle : (⨆ k, frobC ((((O s).toC 0).symbol0 k)⁻¹)) ≤ B2 :=
      ciSup_le fun k => hB2' s hs k
    exact inv_anti₀ (inv_pos.1 hpos) hle
  · exact (ciSup_le fun k => hB1 s hs k).trans (le_max_left _ _)

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open scoped ENNReal NNReal
open YMFlow YMFlow.M2
variable {N : ℕ}
variable {ε : ℝ} {K : Construction N ε}

/-- The sup form: `‖J^*d‖_{e,D} ≤ C sup_f ‖d‖_{f,D}`. -/
theorem pull_le_sup (hP : _root_.YMFlow.M2.Pullback.Stmt N ε K) {D : ℝ} (hD : 0 ≤ D) {c CJ : ℝ}
    (hc : 0 < c) (hCJ : 0 ≤ CJ) (hJ : ∀ m, YMFlow.Lib.Resolvent.KDecay (Jseq K.params m) K.b c CJ)
    (hJ0 : ∀ m f e, |Jseq K.params m f e| ≤ CJ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℕ) (d : (Fin 3 → Link ℤ) → (Fin 3 → Lie N) → ℝ) (e : Link ℤ),
      YMFlow.M2.coefRowNorm (l' := 2) (YMFlow.Lib.OneStep.pullC (Jseq K.params m) d) e D ≤
        ENNReal.ofReal C * ⨆ f : Link ℤ, YMFlow.M2.coefRowNorm (l' := 2) d f D := by
  obtain ⟨C, hC, h⟩ := pull_le hP hD hJ0
  refine ⟨C * (YMFlow.Lib.Series.bigB c CJ D).toReal, by positivity, fun m d e => (h m d e).trans ?_⟩
  rw [ENNReal.ofReal_mul hC.le, ENNReal.ofReal_toReal (YMFlow.Lib.Series.bigB_ne_top hc _ _), mul_assoc]
  refine mul_le_mul_right ?_ _
  calc ∑' f : Link ℤ, ENNReal.ofReal (|Jseq K.params m f e| *
        (1 + (pdist f.1 (coarseZ K.b e.1) : ℝ)) ^ D) * YMFlow.M2.coefRowNorm (l' := 2) d f D
      ≤ ∑' f : Link ℤ, ENNReal.ofReal (|Jseq K.params m f e| *
        (1 + 2 * (pdist f.1 (coarseZ K.b e.1) : ℝ)) ^ D) * ⨆ f : Link ℤ, YMFlow.M2.coefRowNorm (l' := 2) d f D :=
        ENNReal.tsum_le_tsum fun f => mul_le_mul' (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (by
            linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ (pdist f.1 (coarseZ K.b e.1) : ℝ))]) hD)
            (abs_nonneg _)))
          (le_iSup (fun f => YMFlow.M2.coefRowNorm (l' := 2) d f D) f)
    _ = (∑' f : Link ℤ, ENNReal.ofReal (|Jseq K.params m f e| *
        (1 + 2 * (pdist f.1 (coarseZ K.b e.1) : ℝ)) ^ D)) * ⨆ f : Link ℤ, YMFlow.M2.coefRowNorm (l' := 2) d f D :=
        ENNReal.tsum_mul_right
    _ ≤ _ := mul_le_mul_left (YMFlow.Lib.Series.col_le hc hCJ (hJ m) e) _

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Filter Topology
variable {N : ℕ} {ε : ℝ} {c : ℝ} {Cj : ℕ → ℝ}

theorem magField_th1 (X : Lie N) (s : ℝ) (e : Link ℤ) :
    magField X s e = expSU ((s * YMFlow.Lib.Laplace.th1 e) • X) := by
  simp only [magField, YMFlow.Lib.Laplace.th1]
  split_ifs <;> simp [YMFlow.Lib.SUChart.expSU_zero']

end YMFlow.Lib.Misc
