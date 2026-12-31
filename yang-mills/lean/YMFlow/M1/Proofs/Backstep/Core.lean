module

public import YMFlow.M1.Proofs.Backstep.T4
public import YMFlow.M1.Proofs.Backstep.Small
public import YMFlow.M1.Statements.Step
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import YMFlow.Lib.Graphs.Graphs01
import YMFlow.Lib.Misc.Misc09
import YMFlow.Lib.Misc.Misc10
import YMFlow.Lib.Misc.Misc20
public import YMFlow.Lib.Misc.PJ1
import YMFlow.Lib.OneStep.OneStep01
import YMFlow.Lib.Poly.Poly01

/-!
# Backstep, helper: the left side of Statement 8.7 for one setting (Steps 1-7 without the asymptotics)

For a setting of Definition 6.6 (centre `0`, the tree gauge of the cube) and the bounds of the other
statements as hypotheses, the left side is at most
`M·J + (K₂ + K₄ + K₅) + (N²-1)^4 P_z + M_off·e`.
-/

open scoped ENNReal

@[expose] public section

noncomputable section

namespace YMFlow.M1.Backstep

open MeasureTheory YMFlow

variable {N : ℕ}

theorem abs_eval_le_one {d : ℕ} {P : Poly N d} {ν : ℝ} (hν : 0 ≤ ν) (hP : P.wnorm ν ≤ 1)
    {A : Field ℤ (Lie N)} {M : ℝ} (hA : ∀ e, ‖A e‖ ≤ M) : |P.eval A| ≤ (1 + M) ^ d := by
  have h0 : P.wnorm 0 ≤ 1 := (Lib.OneStep.wnorm_mono_Backstep P hν).trans hP
  have hne : P.wnorm 0 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top h0
  have hM : 0 ≤ M := (norm_nonneg _).trans (hA ((0 : Pt ℤ), 0))
  refine (Lib.Poly.abs_eval_le hne hA).trans ?_
  have : (P.wnorm 0).toReal ≤ 1 :=
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by rwa [ENNReal.ofReal_one])
  calc _ ≤ 1 * (1 + M) ^ d := by gcongr
    _ = _ := one_mul _

variable {ε : ℝ} {K : Construction N ε} {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)} {c₁ : ℝ}
  {χ₀ : ℝ → ℝ}

/-- The bound on `𝒰` for one `V`. -/
theorem core_on (hCL : CondLaw.PartA N ε K) (S : EventSetting F m hm1 c₁ χ₀ 10)
    (hT : TreeGauge.TStmt N) (hTr : TreeGauge.TransferStmt N) (hc : LogRadius N c₁)
    (hχ : CutoffSpec χ₀) (hN : 2 ≤ N) (ho : S.o = 0) (hg : ∀ V, S.g V = torusTreeGauge 0 S.RY V)
    (h4 : 4 * S.RY < (F.side m : ℕ)) (h4' : 4 * S.RY < (F.side (m + 1) : ℕ))
    (hα : 0 < F.βs m) (hL : 0 < Real.log (F.βs m))
    (hbig : 2 * Real.log (F.βs m) ^ (2 * (10 : ℝ) + 7) < S.s⁻¹)
    {cW Ctp ν : ℝ} (hTP : ∀ (R : ℕ) (rA : ℝ), 1 ≤ R → 1 ≤ rA →
      ∀ P : Poly N 4, P.wnorm ν ≠ ⊤ → P.VanishesOnGrad →
      ∀ A : Field ℤ (Lie N), {e | A e ≠ 0}.Finite → (∀ e, ‖A e‖ ≤ rA) →
      ∀ s : ℝ, 0 < s → s ≤ cW / (R * rA) →
        (∀ e, InBox R e → absSU (loopHol (expField (s • A)) 0 e.1 e.2) < c₁) ∧
        |P.eval (boxRestrict R (Wlog s c₁ A)) - P.eval A| ≤
          Ctp * (P.wnorm ν).toReal * (((R : ℝ) * rA) ^ (4 + 1) * s + rA ^ 4 * Real.exp (-(ν * R / 2))))
    {rA : ℝ} (hAr : 2 * Real.log (F.βs m) ^ (2 * (10 : ℝ) + 7) ≤ rA) (hrA : 1 ≤ rA)
    (hsW : S.s ≤ cW / (S.RY * rA))
    (P : Poly N 4) (hν : 0 ≤ ν) (hP : P.wnorm ν ≤ 1) (hgrad : P.VanishesOnGrad) {X₀ : Lie N}
    (hX₀ : ‖X₀‖ = 1) {Mb : ℝ}
    (hBm : Measurable (Bfield (F.βs m) c₁ X₀ S.RY : F.Fine m → Field ℤ (Lie N)))
    (hBmb : ∀ (U : F.Fine m) e, ‖Bfield (F.βs m) c₁ X₀ S.RY U e‖ ≤ Mb)
    {β' x9 : ℝ} (hx9 : x9 < Real.sqrt β') (Q : Poly N 4)
    (hJQ : ∀ B, GrowsPoly B → Jexp K.params m 1 P B = Q.eval B) (hQ : Q.wnorm 0 ≠ ⊤)
    (hϱ : 1 ≤ (Real.sqrt β')⁻¹ * S.s⁻¹) {K₄ : ℝ}
    (V : F.Coarse m) (hV : V ∈ S.𝒰) (hB'U : ∀ e, ‖Bfield β' c₁ X₀ S.RY V e‖ ≤ x9)
    (hbr : |(∫ x, (PX P (Lib.Misc.Xset K.b S.RY)).eval (periodic (F.side m)
          (JLT K.params (F.side (m + 1)) (F.side m) (F.Kt m hm1.prev) (S.Bfld V) + fieldOfCoord x))
          ∂(ProbabilityTheory.multivariateGaussian 0 (covMatT (N := N) (F.GammaL m hm1)))) -
        gaussPolyExpGen P (((Kseq K.params m).jmap K.params).act (Lib.Misc.boxField S.RY (S.Bfld V)))
          (scalarCov ((Kseq K.params m).gamma K.params))| ≤ K₄) :
    ‖(∫ q, P.eval (Bfield (F.βs m) c₁ X₀ S.RY q.1) ∂(F.condLaw m hm1 V)) -
        Q.eval (Bfield β' c₁ X₀ S.RY V)‖ₑ ≤
      ENNReal.ofReal ((1 + Mb) ^ 4) *
          F.condAvgNN m hm1 (fun q => S.bad.indicator (fun _ => (1 : ℝ≥0∞)) (q.1, V)) V +
        ENNReal.ofReal (max Ctp 0 * (((S.RY : ℝ) * rA) ^ (4 + 1) * S.s +
            rA ^ 4 * Real.exp (-(ν * S.RY / 2))) +
          (K₄ + (((Real.sqrt β')⁻¹ * S.s⁻¹) ^ 4 - 1) * (Q.wnormNC 0).toReal * (1 + x9) ^ 4)) +
        ENNReal.ofReal (((N : ℝ) ^ 2 - 1) ^ 4) *
          ‖S.avg (localEval (floc F m S.RY P)) V -
            F.ZExp m hm1 (localEval (floc F m S.RY P)) (S.Bfld V)‖ₑ := by
  have hprob := ((hCL F m hm1).2.1 V).1
  have hrA0 : 0 ≤ rA := by linarith
  have hK₂ : 0 ≤ max Ctp 0 * (((S.RY : ℝ) * rA) ^ (4 + 1) * S.s +
      rA ^ 4 * Real.exp (-(ν * S.RY / 2))) := by
    have : 0 ≤ S.s := (Real.rpow_pos_of_pos hα _).le
    have : 0 ≤ max Ctp 0 := le_max_right _ _
    positivity
  have hPX : (PX P (Lib.Misc.Xset K.b S.RY)).wnorm ν ≤ 1 := (wnorm_polyRestr_le P _ _ ν).trans hP
  have h1 := onU_bound S hc hχ hL hN V hV hprob P hBm (M := (1 + Mb) ^ 4) (Mg := (1 + rA) ^ 4)
    (fun U => abs_eval_le_one hν hP (hBmb U))
    (fun U hU => abs_eval_le_one hν hPX fun e => (Lib.Graphs.norm_Afld_lt S hχ hL U V hU _).le.trans hAr)
    hK₂ (fun U hU => T2_bound S hT hTr hc hχ (by omega) ho hg h4 hα hL hbig hTP hAr hrA hsW P hP
      hgrad X₀ U V hU) (Q.eval (Bfield β' c₁ X₀ S.RY V))
  have h2 := T4_bound S hT hN ho hg h4' hX₀ hx9 V hV hB'U P hbr Q hJQ hQ hϱ
  refine h1.trans ?_
  have hK45 := (abs_nonneg _).trans h2
  have h2' : ‖((N : ℝ) ^ 2 - 1) ^ 4 * F.ZExp m hm1 (localEval (floc F m S.RY P)) (S.Bfld V) -
      Q.eval (Bfield β' c₁ X₀ S.RY V)‖ₑ ≤
      ENNReal.ofReal (K₄ + (((Real.sqrt β')⁻¹ * S.s⁻¹) ^ 4 - 1) * (Q.wnormNC 0).toReal *
        (1 + x9) ^ 4) := by
    rw [Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal h2
  rw [ENNReal.ofReal_add hK₂ hK45]
  calc _ ≤ _ + _ + _ + ENNReal.ofReal (K₄ + (((Real.sqrt β')⁻¹ * S.s⁻¹) ^ 4 - 1) *
        (Q.wnormNC 0).toReal * (1 + x9) ^ 4) := by gcongr
    _ = _ := by ring

/-- **Steps 1-7**: the left side of Statement 8.7 for one setting. -/
theorem core (hCL : CondLaw.PartA N ε K) (S : EventSetting F m hm1 c₁ χ₀ 10)
    (hT : TreeGauge.TStmt N) (hTr : TreeGauge.TransferStmt N) (hc : LogRadius N c₁)
    (hχ : CutoffSpec χ₀) (hN : 2 ≤ N) (ho : S.o = 0) (hg : ∀ V, S.g V = torusTreeGauge 0 S.RY V)
    (h4 : 4 * S.RY < (F.side m : ℕ)) (h4' : 4 * S.RY < (F.side (m + 1) : ℕ))
    (hα : 0 < F.βs m) (hL : 0 < Real.log (F.βs m))
    (hbig : 2 * Real.log (F.βs m) ^ (2 * (10 : ℝ) + 7) < S.s⁻¹)
    {cW Ctp ν : ℝ} (hTP : ∀ (R : ℕ) (rA : ℝ), 1 ≤ R → 1 ≤ rA →
      ∀ P : Poly N 4, P.wnorm ν ≠ ⊤ → P.VanishesOnGrad →
      ∀ A : Field ℤ (Lie N), {e | A e ≠ 0}.Finite → (∀ e, ‖A e‖ ≤ rA) →
      ∀ s : ℝ, 0 < s → s ≤ cW / (R * rA) →
        (∀ e, InBox R e → absSU (loopHol (expField (s • A)) 0 e.1 e.2) < c₁) ∧
        |P.eval (boxRestrict R (Wlog s c₁ A)) - P.eval A| ≤
          Ctp * (P.wnorm ν).toReal * (((R : ℝ) * rA) ^ (4 + 1) * s + rA ^ 4 * Real.exp (-(ν * R / 2))))
    {rA : ℝ} (hAr : 2 * Real.log (F.βs m) ^ (2 * (10 : ℝ) + 7) ≤ rA) (hrA : 1 ≤ rA)
    (hsW : S.s ≤ cW / (S.RY * rA))
    (P : Poly N 4) (hν : 0 ≤ ν) (hP : P.wnorm ν ≤ 1) (hgrad : P.VanishesOnGrad) {X₀ : Lie N}
    (hX₀ : ‖X₀‖ = 1) {Mb : ℝ}
    (hBm : Measurable (Bfield (F.βs m) c₁ X₀ S.RY : F.Fine m → Field ℤ (Lie N)))
    (hBmb : ∀ (U : F.Fine m) e, ‖Bfield (F.βs m) c₁ X₀ S.RY U e‖ ≤ Mb)
    {β' x9 Mb' : ℝ} (hx9 : x9 < Real.sqrt β') (hx90 : 0 ≤ x9)
    (hB'm : Measurable (Bfield β' c₁ X₀ S.RY : F.Coarse m → Field ℤ (Lie N)))
    (hB'b : ∀ (V : F.Coarse m) e, ‖Bfield β' c₁ X₀ S.RY V e‖ ≤ Mb')
    (hB'U : ∀ V ∈ S.𝒰, ∀ e, ‖Bfield β' c₁ X₀ S.RY V e‖ ≤ x9)
    (Q : Poly N 4) (hJQ : ∀ B, GrowsPoly B → Jexp K.params m 1 P B = Q.eval B)
    (hQnc : Q.wnormNC 0 ≠ ⊤) (hϱ : 1 ≤ (Real.sqrt β')⁻¹ * S.s⁻¹) {K₄ : ℝ} (hK₄ : 0 ≤ K₄)
    (hbr : ∀ V ∈ S.𝒰, |(∫ x, (PX P (Lib.Misc.Xset K.b S.RY)).eval (periodic (F.side m)
          (JLT K.params (F.side (m + 1)) (F.side m) (F.Kt m hm1.prev) (S.Bfld V) + fieldOfCoord x))
          ∂(ProbabilityTheory.multivariateGaussian 0 (covMatT (N := N) (F.GammaL m hm1)))) -
        gaussPolyExpGen P (((Kseq K.params m).jmap K.params).act (Lib.Misc.boxField S.RY (S.Bfld V)))
          (scalarCov ((Kseq K.params m).gamma K.params))| ≤ K₄)
    {J Pz e : ℝ} (hJ0 : 0 ≤ J) (hP0 : 0 ≤ Pz) (he0 : 0 ≤ e)
    (hJ : S.mean1U (fun V => F.condAvgNN m hm1
      (fun q => S.bad.indicator (fun _ => (1 : ℝ≥0∞)) (q.1, V)) V) ≤ ENNReal.ofReal J)
    (hPz : S.norm1U (fun V => S.avg (localEval (floc F m S.RY P)) V -
      F.ZExp m hm1 (localEval (floc F m S.RY P)) (S.Bfld V)) ≤ ENNReal.ofReal Pz)
    (hcompl : F.law (m + 1) hm1 S.𝒰ᶜ ≤ ENNReal.ofReal e) :
    ∫⁻ p, ‖F.condNext m hm1 (fun U => P.eval (Bfield (F.βs m) c₁ X₀ S.RY U)) p -
        Jexp K.params m 1 P (Bfield β' c₁ X₀ S.RY p.2)‖ₑ ∂(F.jointLaw m hm1) ≤
      ENNReal.ofReal ((1 + Mb) ^ 4 * J +
        (max Ctp 0 * (((S.RY : ℝ) * rA) ^ (4 + 1) * S.s + rA ^ 4 * Real.exp (-(ν * S.RY / 2))) +
          (K₄ + (((Real.sqrt β')⁻¹ * S.s⁻¹) ^ 4 - 1) * (Q.wnormNC 0).toReal * (1 + x9) ^ 4)) +
        ((N : ℝ) ^ 2 - 1) ^ 4 * Pz +
        ((1 + Mb) ^ 4 + (Q.wnorm 0).toReal * (1 + Mb') ^ 4) * e) := by
  classical
  have hQ : Q.wnorm 0 ≠ ⊤ := wnorm_zero_ne_top le_rfl hQnc
  have hH : ∀ V, Jexp K.params m 1 P (Bfield β' c₁ X₀ S.RY V) = Q.eval (Bfield β' c₁ X₀ S.RY V) :=
    fun V => hJQ _ (Lib.Poly.growsPoly_of_bound (hB'b V))
  have hfb : ∀ U : F.Fine m, |P.eval (Bfield (F.βs m) c₁ X₀ S.RY U)| ≤ (1 + Mb) ^ 4 :=
    fun U => abs_eval_le_one hν hP (hBmb U)
  rw [lintegral_congr fun p => by rw [hH p.2]]
  rw [Lib.Misc.reduce_lhs hCL F m hm1 (f := fun U => P.eval (Bfield (F.βs m) c₁ X₀ S.RY U))
    ((Lib.Misc.measurable_eval P).comp hBm) hfb (H := fun V => Q.eval (Bfield β' c₁ X₀ S.RY V))
    ((Lib.Misc.measurable_eval Q).comp hB'm)]
  haveI := Lib.Misc.isProbabilityMeasure_law F (m + 1) hm1
  have hMb : 0 ≤ (1 + Mb) ^ 4 := by
    have : 0 ≤ 1 + Mb := by
      have := (norm_nonneg _).trans (hBmb (fun _ => 1) ((0 : Pt ℤ), 0)); linarith
    positivity
  have hK₂ : 0 ≤ max Ctp 0 * (((S.RY : ℝ) * rA) ^ (4 + 1) * S.s +
      rA ^ 4 * Real.exp (-(ν * S.RY / 2))) := by
    have : 0 ≤ S.s := (Real.rpow_pos_of_pos hα _).le
    have : 0 ≤ max Ctp 0 := le_max_right _ _
    have : 0 ≤ rA := by linarith
    positivity
  have hK₅ : 0 ≤ (((Real.sqrt β')⁻¹ * S.s⁻¹) ^ 4 - 1) * (Q.wnormNC 0).toReal * (1 + x9) ^ 4 := by
    have h1 : 0 ≤ ((Real.sqrt β')⁻¹ * S.s⁻¹) ^ 4 - 1 := by
      have := one_le_pow₀ (n := 4) hϱ; linarith
    have h2 : 0 ≤ 1 + x9 := by linarith
    positivity
  have hZ1 : Measurable fun V => F.condAvgNN m hm1
      (fun q => S.bad.indicator (fun _ => (1 : ℝ≥0∞)) (q.1, V)) V := by
    have hg : Measurable fun r : (F.Fine m × Ω (F.side (m + 1))) × F.Coarse m =>
        S.bad.indicator (fun _ => (1 : ℝ≥0∞)) (r.1.1, r.2) :=
      (measurable_const.indicator (Lib.Misc.measurableSet_bad hc S)).comp
        ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
    exact ((hCL F m hm1).2.2.2.1 _ hg).1
  refine Lib.Misc.lintegral_split_le S hMb (cN_pos hN).le hJ0 hP0 (by positivity) (by positivity) he0
    (fun V => ?_) (fun V hV => ?_) hZ1 hJ hPz hcompl
  · haveI := ((hCL F m hm1).2.1 V).1
    rw [Real.enorm_eq_ofReal_abs]
    refine ENNReal.ofReal_le_ofReal ((abs_sub _ _).trans (add_le_add ?_ ?_))
    · have := norm_integral_le_of_norm_le_const (μ := F.condLaw m hm1 V)
        (f := fun q => P.eval (Bfield (F.βs m) c₁ X₀ S.RY q.1)) (C := (1 + Mb) ^ 4)
        (Filter.Eventually.of_forall fun q => by rw [Real.norm_eq_abs]; exact hfb q.1)
      rwa [probReal_univ, mul_one, Real.norm_eq_abs] at this
    · exact Lib.Poly.abs_eval_le hQ (hB'b V)
  · exact core_on hCL S hT hTr hc hχ hN ho hg h4 h4' hα hL hbig hTP hAr hrA hsW P hν hP hgrad hX₀
      hBm hBmb hx9 Q hJQ hQ hϱ V hV (hB'U V hV) (hbr V hV)

end YMFlow.M1.Backstep
