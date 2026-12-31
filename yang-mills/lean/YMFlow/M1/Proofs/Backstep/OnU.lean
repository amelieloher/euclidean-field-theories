module

public import YMFlow.M1.Proofs.Backstep.Norms
public import YMFlow.M1.Defs.Event
public import YMFlow.M1.Defs.Gauge
public import Mathlib.Data.ZMod.ValMinAbs
public import YMFlow.M1.Defs.Nodes
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
public import YMFlow.M1.Statements.Energy
public import YMFlow.M1.Statements.Local
public import YMFlow.M1.Proofs.Backstep.Bridge
public import YMFlow.Lib.Misc.PJ1
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
import YMFlow.Lib.Graphs.Graphs01
import YMFlow.Lib.Graphs.Graphs05
import YMFlow.Lib.Misc.Misc09
import YMFlow.Lib.Misc.Misc20
import YMFlow.Lib.Misc.Misc27
import YMFlow.Lib.OneStep.OneStep04
import YMFlow.Lib.Poly.Poly01

/-!
# Backstep, helper: the conditional expectation on `𝒰` (Steps 3, 4 and 6 of the note)

With the local polynomial `f = (N²-1)^{-4} (P_X)_{loc}` (`X` the links of `Ŷ` outside the tree):
`(N²-1)^4 ⟨f⟩ = 𝓔_V[χ P_X(per A)]`, `(N²-1)^4 E[f(J^ΛB + Z^Λ)] = E[P_X(per(J^ΛB + Z^Λ))]`, and where
`χ ≠ 0`, `|P(B_{m'}) - P_X(per A)| ≤ C((R r_A)^5 s + r_A^4 e^{-νR/2})` (Statement 8.3).
-/

open scoped ENNReal

@[expose] public section

noncomputable section

namespace YMFlow.M1.Backstep

open MeasureTheory YMFlow

variable {N d : ℕ}

theorem eval_PX_of_vanish (P : Poly N d) (X : Set (Link ℤ)) {A : Field ℤ (Lie N)}
    (hA : ∀ e, e ∉ X → A e = 0) : (PX P X).eval A = P.eval A := by
  unfold Poly.eval
  refine Finset.sum_congr rfl fun l _ => tsum_congr fun es => ?_
  by_cases h : allIn X l es
  · rw [PX_coef_of P X h]
  · rw [PX_coef_of_not P X h]
    obtain ⟨i, hi⟩ : ∃ i, es i ∉ X := by
      by_contra h'
      push Not at h'
      exact h h'
    rw [(P.coef l es).map_coord_zero i (hA _ hi)]
    rfl

/-- The links of `Ŷ` outside the tree, as a finite set. -/
def Xfin (b R : ℕ) : Finset (Link ℤ) := by
  classical
  exact (Lib.Misc.hatLinks b R).filter (fun e => ¬ inTree b e)

theorem mem_Xfin {b R : ℕ} {e : Link ℤ} : e ∈ Xfin b R ↔ e ∈ Lib.Misc.Xset b R := by
  classical
  unfold Xfin Lib.Misc.Xset
  rw [Finset.mem_filter, Lib.Misc.mem_hatLinks]
  rfl

variable {ε : ℝ} {K : Construction N ε}

/-- The local polynomial `(N²-1)^{-4} (P_X)_{loc}`. -/
def floc (F : Flow K) (m R : ℕ) (P : Poly N 4) :
    MvPolynomial (LocalVar K.b (F.side (m + 1)) (F.side m) N) ℝ :=
  ((N ^ 2 - 1 : ℝ) ^ 4)⁻¹ • (PX P (Lib.Misc.Xset K.b R)).toLocal K.b (F.side (m + 1)) (F.side m) (Xfin K.b R)

theorem localEval_floc (F : Flow K) {m : ℕ} (hm1 : F.Def (m + 1)) (R : ℕ) (P : Poly N 4)
    (A : Field (Torus (F.side m)) (Lie N)) (B : Field (Torus (F.side (m + 1))) (Lie N)) :
    localEval (floc F m R P) A B =
      ((N ^ 2 - 1 : ℝ) ^ 4)⁻¹ * (PX P (Lib.Misc.Xset K.b R)).eval (periodic (F.side m) A) := by
  unfold floc localEval
  rw [MvPolynomial.smul_eval]
  congr 1
  have hdvd : K.b ∣ (F.side m : ℕ) := ⟨_, F.side_succ hm1⟩
  refine localEval_toLocal_eq _ _ (fun l es h => PX_coef_out P _ ?_) (fun e he => ?_) A B
  · obtain ⟨i, hi⟩ := h
    exact ⟨i, fun h' => hi (mem_Xfin.2 h')⟩
  · rw [Lib.Graphs.inTreeT_projLink_iff hdvd]
    exact (mem_Xfin.1 he).2

variable {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)} {c₁ : ℝ} {χ₀ : ℝ → ℝ}

/-- **Step 6**, pointwise: where `χ ≠ 0`, `|P(B_{m'}) - P_X(per A)| ≤ C((R r_A)^5 s + r_A^4 e^{-νR/2})`. -/
theorem T2_bound (S : EventSetting F m hm1 c₁ χ₀ 10) (hT : TreeGauge.TStmt N)
    (hTr : TreeGauge.TransferStmt N) (hc : LogRadius N c₁) (hχ : CutoffSpec χ₀) (hN : 0 < N)
    (ho : S.o = 0) (hg : ∀ V, S.g V = torusTreeGauge 0 S.RY V) (h4 : 4 * S.RY < (F.side m : ℕ))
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
    (P : Poly N 4) (hP : P.wnorm ν ≤ 1) (hgrad : P.VanishesOnGrad) (X₀ : Lie N)
    (U : Field (Torus (F.side m)) (SU N)) (V : Field (Torus (F.side (m + 1))) (SU N))
    (hχ0 : S.chi U V ≠ 0) :
    |P.eval (Bfield (F.βs m) c₁ X₀ S.RY U) -
        (PX P (Lib.Misc.Xset K.b S.RY)).eval (periodic (F.side m) (S.Afld U V))| ≤
      max Ctp 0 * (((S.RY : ℝ) * rA) ^ (4 + 1) * S.s + rA ^ 4 * Real.exp (-(ν * S.RY / 2))) := by
  classical
  have hs : 0 < S.s := Real.rpow_pos_of_pos hα _
  have hfin : {e | Lib.Misc.Az S U V e ≠ 0}.Finite := by
    refine (Lib.Misc.hatLinks K.b S.RY).finite_toSet.subset fun e he => ?_
    by_contra h
    refine he ?_
    simp only [Lib.Misc.Az]
    rw [if_neg (fun h' => h (Lib.Misc.mem_hatLinks.2 h'))]
  have hbd : ∀ e, ‖Lib.Misc.Az S U V e‖ ≤ rA := fun e => by
    unfold Lib.Misc.Az
    split_ifs
    · exact (Lib.Graphs.norm_Afld_lt S hχ hL U V hχ0 _).le.trans hAr
    · rw [norm_zero]; linarith
  obtain ⟨hsm, hbd2⟩ := hTP S.RY rA S.RY_pos hrA P (ne_top_of_le_ne_top ENNReal.one_ne_top hP)
    hgrad (Lib.Misc.Az S U V) hfin hbd S.s hs hsW
  rw [Lib.Misc.Bfield_eq_Wlog S hT hTr hc hχ ho hg h4 hα hL hbig U V hχ0 X₀ hsm]
  have h1 : P.eval (Lib.Misc.Az S U V) =
      (PX P (Lib.Misc.Xset K.b S.RY)).eval (periodic (F.side m) (S.Afld U V)) := by
    rw [← eval_PX_of_vanish P (Lib.Misc.Xset K.b S.RY) (fun e he => Lib.Misc.Az_of_not_X S hc hN U V he)]
    refine Lib.Poly.eval_congr_on _ (Lib.Misc.Xset K.b S.RY) (fun l es h => PX_coef_out P _ h) fun e he => ?_
    simp only [Lib.Misc.Az, periodic, if_pos he.1]
  rw [← h1]
  refine hbd2.trans ?_
  have hX : 0 ≤ ((S.RY : ℝ) * rA) ^ (4 + 1) * S.s + rA ^ 4 * Real.exp (-(ν * S.RY / 2)) := by
    have : 0 ≤ rA := by linarith
    positivity
  have hw : (P.wnorm ν).toReal ≤ 1 :=
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact hP)
  have hw0 : 0 ≤ (P.wnorm ν).toReal := ENNReal.toReal_nonneg
  calc Ctp * (P.wnorm ν).toReal * _ ≤ max Ctp 0 * (P.wnorm ν).toReal * _ := by
        gcongr; exact le_max_left _ _
    _ ≤ max Ctp 0 * 1 * _ := by gcongr
    _ = _ := by rw [mul_one]

theorem cN_pos (hN : 2 ≤ N) : 0 < ((N : ℝ) ^ 2 - 1) ^ 4 := by
  have : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have : (4 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
  exact pow_pos (by linarith) _

theorem avg_floc {D : ℝ} (S : EventSetting F m hm1 c₁ χ₀ D) (P : Poly N 4) (hN : 2 ≤ N)
    (V : Field (Torus (F.side (m + 1))) (SU N)) :
    ((N : ℝ) ^ 2 - 1) ^ 4 * S.avg (localEval (floc F m S.RY P)) V =
      ∫ q, S.chi q.1 V * (PX P (Lib.Misc.Xset K.b S.RY)).eval (periodic (F.side m) (S.Afld q.1 V))
        ∂(F.condLaw m hm1 V) := by
  have hc := (cN_pos hN).ne'
  unfold EventSetting.avg
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
  simp only [localEval_floc F hm1, smul_eq_mul]
  rw [mul_left_comm, mul_inv_cancel_left₀ hc]

theorem ZExp_floc (R : ℕ) (P : Poly N 4) (hN : 2 ≤ N) (B : Field (Torus (F.side (m + 1))) (Lie N)) :
    ((N : ℝ) ^ 2 - 1) ^ 4 * F.ZExp m hm1 (localEval (floc F m R P)) B =
      ∫ x, (PX P (Lib.Misc.Xset K.b R)).eval (periodic (F.side m)
          (JLT K.params (F.side (m + 1)) (F.side m) (F.Kt m hm1.prev) B + fieldOfCoord x))
        ∂(ProbabilityTheory.multivariateGaussian 0 (covMatT (N := N) (F.GammaL m hm1))) := by
  have hc := (cN_pos hN).ne'
  unfold Flow.ZExp gaussExpT
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [localEval_floc F hm1]
  rw [mul_inv_cancel_left₀ hc]
  rfl

/-- **Steps 3, 4 and 6** for one `V ∈ 𝒰`. -/
theorem onU_bound {D : ℝ} (S : EventSetting F m hm1 c₁ χ₀ D) (hc : LogRadius N c₁)
    (hχ : CutoffSpec χ₀) (hL : 0 < Real.log (F.βs m)) (hN : 2 ≤ N)
    (V : Field (Torus (F.side (m + 1))) (SU N)) (hV : V ∈ S.𝒰)
    (hprob : IsProbabilityMeasure (F.condLaw m hm1 V))
    (P : Poly N 4) {Bm : Field (Torus (F.side m)) (SU N) → Field ℤ (Lie N)} (hBm : Measurable Bm)
    {M Mg K₂ : ℝ} (hfb : ∀ U, |P.eval (Bm U)| ≤ M)
    (hgb : ∀ U, S.chi U V ≠ 0 →
      |(PX P (Lib.Misc.Xset K.b S.RY)).eval (periodic (F.side m) (S.Afld U V))| ≤ Mg)
    (hK₂ : 0 ≤ K₂)
    (hT2 : ∀ U, S.chi U V ≠ 0 →
      |P.eval (Bm U) - (PX P (Lib.Misc.Xset K.b S.RY)).eval (periodic (F.side m) (S.Afld U V))| ≤ K₂)
    (H : ℝ) :
    ‖(∫ q, P.eval (Bm q.1) ∂(F.condLaw m hm1 V)) - H‖ₑ ≤
      ENNReal.ofReal M * F.condAvgNN m hm1 (fun q => S.bad.indicator (fun _ => (1 : ℝ≥0∞)) (q.1, V)) V +
        ENNReal.ofReal K₂ +
        ENNReal.ofReal (((N : ℝ) ^ 2 - 1) ^ 4) *
          ‖S.avg (localEval (floc F m S.RY P)) V -
            F.ZExp m hm1 (localEval (floc F m S.RY P)) (S.Bfld V)‖ₑ +
        ‖((N : ℝ) ^ 2 - 1) ^ 4 * F.ZExp m hm1 (localEval (floc F m S.RY P)) (S.Bfld V) - H‖ₑ := by
  classical
  set c : ℝ := ((N : ℝ) ^ 2 - 1) ^ 4
  set av := S.avg (localEval (floc F m S.RY P)) V
  set Z := F.ZExp m hm1 (localEval (floc F m S.RY P)) (S.Bfld V)
  set G := ∫ q, P.eval (Bm q.1) ∂(F.condLaw m hm1 V)
  have hc0 : 0 ≤ c := (cN_pos hN).le
  have hχm : Measurable fun q : F.Fine m × Ω (F.side (m + 1)) => S.chi q.1 V :=
    (Lib.Misc.measurable_chi hc hχ.1.continuous S V).comp measurable_fst
  have hPm : Measurable fun q : F.Fine m × Ω (F.side (m + 1)) =>
      (PX P (Lib.Misc.Xset K.b S.RY)).eval (periodic (F.side m) (S.Afld q.1 V)) :=
    (Lib.Misc.measurable_eval _).comp ((measurable_pi_lambda _ fun e => measurable_pi_apply _).comp
      ((Lib.Misc.measurable_Afld hc S V).comp measurable_fst))
  set g : F.Fine m × Ω (F.side (m + 1)) → ℝ := fun q =>
    if S.chi q.1 V = 0 then 0 else (PX P (Lib.Misc.Xset K.b S.RY)).eval (periodic (F.side m) (S.Afld q.1 V))
  have hgm : Measurable g :=
    Measurable.ite (hχm (measurableSet_singleton 0)) measurable_const hPm
  have hA : c * av = ∫ q, S.chi q.1 V * g q ∂(F.condLaw m hm1 V) := by
    rw [avg_floc S P hN V]
    refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
    by_cases h : S.chi q.1 V = 0
    · simp [g, h]
    · simp [g, h]
  have h1 : ‖G - c * av‖ₑ ≤ ENNReal.ofReal M *
      F.condAvgNN m hm1 (fun q => S.bad.indicator (fun _ => (1 : ℝ≥0∞)) (q.1, V)) V +
      ENNReal.ofReal K₂ := by
    rw [hA]
    refine (Lib.Misc.split_cutoff _ ((Lib.Misc.measurable_eval P).comp (hBm.comp measurable_fst)) hχm hgm
      (M := M) (Mg := max Mg 0) (fun q => hfb q.1)
      (fun q => ⟨Lib.OneStep.chi_nonneg S hχ q.1 V, Lib.OneStep.chi_le_one S hχ q.1 V⟩) (fun q => ?_) hK₂
      (fun q hq => ?_)).trans ?_
    · by_cases h : S.chi q.1 V = 0
      · simp [g, h]
      · simp only [g, if_neg h]; exact (hgb q.1 h).trans (le_max_left _ _)
    · simp only [g, if_neg hq]; exact hT2 q.1 hq
    · gcongr
      exact lintegral_mono fun q => Lib.OneStep.one_sub_chi_le_bad S hχ hL q.1 V hV
  have h2 : ‖c * av - c * Z‖ₑ = ENNReal.ofReal c * ‖av - Z‖ₑ := by
    rw [← mul_sub, enorm_mul, Real.enorm_eq_ofReal hc0]
  calc ‖G - H‖ₑ = ‖(G - c * av) + (c * av - c * Z) + (c * Z - H)‖ₑ := by ring_nf
    _ ≤ ‖G - c * av‖ₑ + ‖c * av - c * Z‖ₑ + ‖c * Z - H‖ₑ :=
        (enorm_add_le _ _).trans (add_le_add (enorm_add_le _ _) le_rfl)
    _ ≤ _ := by rw [h2]; gcongr

end YMFlow.M1.Backstep
