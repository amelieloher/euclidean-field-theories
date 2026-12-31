module

public import YMFlow.M1.Proofs.Hessian.Thresh
public import YMFlow.M1.Statements.OneStep
public import YMFlow.M1.Statements.Compare
import YMFlow.Lib.Graphs.Graphs01
import YMFlow.Lib.Graphs.Graphs06
import YMFlow.Lib.LatticeSym.LatticeSym01

/-!
# Hessian, helper: the assembly of Statement 6.15

(a) is `Vof_Bfld`; (b) is `Afld_tree` and the bound on `|A|` on `{χ ≠ 0}`; (c1) is `hess_bridge`; (c2) is
`pointwise_bound` and Statement 6.9(a).
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal Matrix.Norms.Frobenius

namespace YMFlow.M1.Hessian

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)}
  {c₁ : ℝ} {χ₀ : ℝ → ℝ} {D : ℝ}

theorem hessian_stmt (hSU : YMFlow.Facts.SU.Stmt N) (hE : YMFlow.Facts.Calc.ExpBoundsStmt N)
    (hA : YMFlow.CondLaw.PartA N ε K) (hC : YMFlow.CondLaw.PartC N ε K)
    (hJ : YMFlow.Jensen.PartA N ε K) : _root_.YMFlow.Hessian.Stmt N ε K := by
  intro c₁ hc χ₀ hχ H D hD
  obtain ⟨AJ, hAJ3, hAJ⟩ := hJ c₁ hc χ₀ D hD
  obtain ⟨AN, hAN3, hAN⟩ := exists_num K H D
  refine ⟨max AJ AN, le_trans hAJ3 (le_max_left _ _), ?_⟩
  intro F m hm1 S hA'
  have hNum := hAN F m hm1 c₁ χ₀ S (le_trans (le_max_right _ _) hA')
  have hJb := hAJ F m hm1 S (le_trans (le_max_left _ _) hA')
  have hcont : Continuous χ₀ := hχ.1.continuous
  have hN : 0 < N := by have := K.two_le_N; omega
  refine ⟨fun V hV => Vof_Bfld hc S hNum.hα hV, ?_, ?_⟩
  · intro V _ U hchi
    refine ⟨hNum.hs, fun e he => Lib.Graphs.Afld_tree S hc hN U V e he, fun e => ?_⟩
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hNum.hs]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Lib.Graphs.norm_Afld_lt S hχ hNum.hL U V hchi e).le
      hNum.hs.le) hNum.hr
  · intro e₁ e₂ X₁ X₂ h1 h2 hX1 hX2
    have hZ1 : pdist e₁.1 S.o ≤ ⌊Real.log (F.βs m) ^ 4⌋₊ := Nat.le_floor h1
    have hZ2 : pdist e₂.1 S.o ≤ ⌊Real.log (F.βs m) ^ 4⌋₊ := Nat.le_floor h2
    have hX : ∀ i, ‖(![X₁, X₂] : Fin 2 → Lie N) i‖ ≤ 1 := by
      intro i; fin_cases i
      · exact hX1
      · exact hX2
    have hcube : ∀ i, LinkOfCubeT S.o S.RY (![e₁, e₂] i) := by
      intro i
      refine Lib.LatticeSym.linkOfCube_of_pdist ?_
      have := hNum.hR
      fin_cases i
      · show pdist e₁.1 S.o + 1 ≤ S.RY
        omega
      · show pdist e₂.1 S.o + 1 ≤ S.RY
        omega
    refine ⟨fun V hV => ?_, ?_⟩
    · exact (hess_bridge S V ![e₁, e₂] ![X₁, X₂] hA hE hNum.hα hX hcube).1.contDiffAt
    · -- the `‖·‖_{1,𝒰}` bound
      unfold EventSetting.norm1U
      have hprob : ∀ V, IsProbabilityMeasure (F.condLaw m hm1 V) := fun V => ((hA F m hm1).2.1 V).1
      have hpt : ∀ V ∈ S.𝒰, ‖dirDeriv (fun B' => S.hOf B' V) (S.Bfld V) ![e₁, e₂] ![X₁, X₂] -
          (S.avg (_root_.YMFlow.Hessian.scoreL2 F m hm1 H S.s e₁ e₂ X₁ X₂) V -
            S.avg (fun A B => _root_.YMFlow.Hessian.scoreL F m hm1 H S.s e₁ X₁ A B *
              _root_.YMFlow.Hessian.scoreL F m hm1 H S.s e₂ X₂ A B) V +
            S.avg (_root_.YMFlow.Hessian.scoreL F m hm1 H S.s e₁ X₁) V *
              S.avg (_root_.YMFlow.Hessian.scoreL F m hm1 H S.s e₂ X₂) V)‖ₑ ≤
          ENNReal.ofReal (F.βs m ^ 2) *
            F.condAvgNN m hm1 (fun q => S.bad.indicator (fun _ => (1 : ℝ≥0∞)) (q.1, V)) V := by
        intro V hV
        have hb := pointwise_bound S hc hχ hcont hA hC hSU hE H hNum.hα hNum.hL hNum.hs hNum.hbig
          hNum.hδ hNum.hR e₁ e₂ X₁ X₂ hZ1 hZ2 hX1 hX2 V hV
        haveI := hprob V
        have hfin : F.condAvgNN m hm1 (fun q => S.bad.indicator (fun _ => (1 : ℝ≥0∞)) (q.1, V)) V ≠ ⊤ := by
          unfold Flow.condAvgNN
          refine ne_top_of_le_ne_top (b := ∫⁻ _p, (1 : ℝ≥0∞) ∂(F.condLaw m hm1 V)) (by simp) ?_
          exact lintegral_mono fun p => Set.indicator_le_self' (fun _ _ => zero_le) _
        rw [Real.enorm_eq_ofReal_abs]
        have hβ := ENNReal.toReal_nonneg (a := F.condAvgNN m hm1
          (fun q => S.bad.indicator (fun _ => (1 : ℝ≥0∞)) (q.1, V)) V)
        calc ENNReal.ofReal _ ≤ ENNReal.ofReal (F.βs m ^ 2 * (F.condAvgNN m hm1
              (fun q => S.bad.indicator (fun _ => (1 : ℝ≥0∞)) (q.1, V)) V).toReal) :=
            ENNReal.ofReal_le_ofReal (hb.trans (mul_le_mul_of_nonneg_right hNum.hC hβ))
          _ = _ := by
            rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_toReal hfin]
      calc (∫⁻ V in S.𝒰, ‖_‖ₑ ∂(F.law (m + 1) hm1)) / F.law (m + 1) hm1 S.𝒰
          ≤ (∫⁻ V in S.𝒰, ENNReal.ofReal (F.βs m ^ 2) *
              F.condAvgNN m hm1 (fun q => S.bad.indicator (fun _ => (1 : ℝ≥0∞)) (q.1, V)) V
              ∂(F.law (m + 1) hm1)) / F.law (m + 1) hm1 S.𝒰 :=
            ENNReal.div_le_div_right (setLIntegral_mono' S.𝒰_meas hpt) _
        _ = ENNReal.ofReal (F.βs m ^ 2) * S.mean1U (fun V => F.condAvgNN m hm1
              (fun q => S.bad.indicator (fun _ => (1 : ℝ≥0∞)) (q.1, V)) V) := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_div_assoc]
            rfl
        _ ≤ ENNReal.ofReal (F.βs m ^ 2) * ENNReal.ofReal (Real.exp
              (Real.log (F.βs m) ^ D - Real.log (F.βs m) ^ (D + 1))) :=
            mul_le_mul_right hJb _
        _ = _ := by rw [← ENNReal.ofReal_mul (sq_nonneg _)]

end YMFlow.M1.Hessian
