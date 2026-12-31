module

public import YMFlow.M2.Proofs.BypartsP.SliceMain
public import YMFlow.M1.Defs.Common
public import YMFlow.M1.Defs.Derivs
public import YMFlow.M1.Statements.Facts
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
public import YMFlow.M1.Statements.Step
public import YMFlow.M1.Defs.Event
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import YMFlow.Lib.Haar.Haar01
public import YMFlow.Lib.Graphs.Graphs03
public import YMFlow.Lib.Graphs.Graphs05
import YMFlow.Lib.Graphs.Graphs06
public import YMFlow.Lib.Misc.Misc04
import YMFlow.Lib.Misc.Misc08
public import YMFlow.Lib.Misc.Misc09
import YMFlow.Lib.Misc.Misc11
import YMFlow.Lib.Misc.Misc13
import YMFlow.Lib.Misc.Misc20
import YMFlow.Lib.Resolvent.Resolvent01

/-!
# BypartsP, helper (adapted from M1 Byparts; `P_{e'}` is any continuous `P`): the bound of one link for the conditional law

`Ψ_{e'}(U) = χ(U)(g(Â) P_{e'}(Â, B) - ∂_{e'}g(Â))` with `Â = Â(U)`; the average of `Ψ_{e'}(U')` under
`P̃_V` is bounded by the average of the majorant `GI`: a unit vector `w` with `‖∫Ψ‖ = ⟨∫Ψ, w⟩`, the
tree form (Statement 6.7(d)), the resampling of the link `e'` and the inequality of one link.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.BypartsP

open MeasureTheory Metric YMFlow
open scoped ENNReal

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)} {c₁ : ℝ}
  {χ₀ : ℝ → ℝ} {D : ℝ} (S : EventSetting F m hm1 c₁ χ₀ D)

/-- The vector integrand of one link. -/
def PsiL (g : Field (Torus (F.side m)) (Lie N) → ℝ) (P : Field (Torus (F.side m)) (Lie N) → Lie N)
    (e' : Link (Torus (F.side m))) (U : F.Fine m) : Lie N :=
  Lib.Misc.chiHat_Hessian S U • (g (Lib.Misc.Ahat S U) • P (Lib.Misc.Ahat S U) - coordGrad g (Lib.Misc.Ahat S U) e')

theorem inner_PsiL (g : Field (Torus (F.side m)) (Lie N) → ℝ)
    (P : Field (Torus (F.side m)) (Lie N) → Lie N) (e' : Link (Torus (F.side m))) (v : Lie N)
    (U : F.Fine m) : inner ℝ (PsiL S g P e' U) v = PhiI S g P e' v U := by
  simp only [PsiL, PhiI, real_inner_smul_left, inner_sub_left]

theorem measurable_PsiL (hc : LogRadius N c₁) (hχ : Continuous χ₀)
    {g : Field (Torus (F.side m)) (Lie N) → ℝ} (hg : ContDiff ℝ 1 g)
    (P : Field (Torus (F.side m)) (Lie N) → Lie N) (hP : Continuous P) (e' : Link (Torus (F.side m))) :
    Measurable (PsiL S g P e') := by
  have hA := Lib.Misc.measurable_Ahat hc S
  have h1 : Continuous fun A => g A • P A :=
    hg.continuous.smul hP
  exact (Lib.Misc.measurable_chiHat hc hχ S).smul
    ((h1.measurable.comp hA).sub ((Lib.Misc.measurable_coordGrad hg.continuous e').comp hA))

theorem PsiL_bdd (hχ : CutoffSpec χ₀) (hL : 0 < Real.log (F.βs m))
    {g : Field (Torus (F.side m)) (Lie N) → ℝ} (hg : ContDiff ℝ 1 g)
    (P : Field (Torus (F.side m)) (Lie N) → Lie N) (hP : Continuous P) (e' : Link (Torus (F.side m))) :
    ∃ M : ℝ, ∀ U, ‖PsiL S g P e' U‖ ≤ M := by
  set Ks : Set (Field (Torus (F.side m)) (Lie N)) :=
    Set.univ.pi fun _ => closedBall (0 : Lie N) (2 * Lib.Misc.L7 S)
  have hK : IsCompact Ks := isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have hcont : Continuous fun A => g A • P A - coordGrad g A e' :=
    (hg.continuous.smul hP).sub (Lib.Misc.continuous_coordGrad hg e')
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max M 0, fun U => ?_⟩
  by_cases h0 : Lib.Misc.chiHat_Hessian S U = 0
  · simp [PsiL, h0]
  · have hmem : Lib.Misc.Ahat S U ∈ Ks := fun e _ => by
      rw [mem_closedBall_zero_iff]; exact (Lib.Graphs.norm_Ahat_lt_of_chiHat S hχ hL h0 e).le
    have h1 := hM _ hmem
    unfold PsiL
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Lib.Graphs.chiHat_nonneg S hχ U)]
    calc Lib.Misc.chiHat_Hessian S U * ‖g (Lib.Misc.Ahat S U) • P (Lib.Misc.Ahat S U) - coordGrad g (Lib.Misc.Ahat S U) e'‖
        ≤ 1 * max M 0 :=
          mul_le_mul (Lib.Graphs.chiHat_le_one S hχ U) (h1.trans (le_max_left _ _)) (norm_nonneg _)
            zero_le_one
      _ = max M 0 := one_mul _

/-- The tree form of the inequality of one link. -/
theorem tree_link (hc : LogRadius N c₁) (hχ : CutoffSpec χ₀) (hL : 0 < Real.log (F.βs m))
    (V : F.Coarse m) {g : Field (Torus (F.side m)) (Lie N) → ℝ} (hg : ContDiff ℝ 1 g)
    (P : Field (Torus (F.side m)) (Lie N) → Lie N) (hP : Continuous P) {G : F.Fine m → ℝ} (hGc : Continuous G)
    (e' : FreeT K.b (F.side m)) (v : Lie N) (Fb Cχ η CL : ℝ)
    (h : ∀ U : F.Fine m, (∀ e, inTreeT K.b e → U e = 1) →
      ‖∫ W, Lib.Graphs.wV S V (Function.update U e'.1 W) * PhiI S g P e'.1 v (Function.update U e'.1 W)
          ∂haarSU N‖ₑ ≤
        ∫⁻ W, ENNReal.ofReal (Lib.Graphs.wV S V (Function.update U e'.1 W) *
          Lib.Graphs.GI S G e'.1 Fb Cχ η CL (Function.update U e'.1 W)) ∂haarSU N) :
    ‖∫ U, Lib.Graphs.wV S V U * PhiI S g P e'.1 v U ∂treeHaar K.b (F.side m)‖ₑ ≤
      ∫⁻ U, ENNReal.ofReal (Lib.Graphs.wV S V U) * ENNReal.ofReal (Lib.Graphs.GI S G e'.1 Fb Cχ η CL U)
        ∂treeHaar K.b (F.side m) := by
  haveI : IsProbabilityMeasure (haarSU N) := isProbabilityMeasure_haarSU N
  haveI : IsFiniteMeasure (treeHaar (N := N) K.b (F.side m)) := by
    rw [Lib.Resolvent.treeHaar_eq]; infer_instance
  obtain ⟨Mw, hMw⟩ := Lib.Graphs.wV_le S V
  obtain ⟨M, hM⟩ := PhiI_bdd S hχ hL hg P hP e'.1 v
  have hmeas : Measurable fun U => Lib.Graphs.wV S V U * PhiI S g P e'.1 v U :=
    (Lib.Graphs.measurable_wV S V).mul (measurable_PhiI S hc hχ.1.continuous hg P hP e'.1 v)
  have hint : Integrable (fun U => Lib.Graphs.wV S V U * PhiI S g P e'.1 v U) (treeHaar K.b (F.side m)) := by
    refine (integrable_const (Mw * M)).mono' hmeas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun U => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Lib.Graphs.wV_nonneg S V U)]
    exact mul_le_mul (hMw U) (hM U) (abs_nonneg _) ((Lib.Graphs.wV_nonneg S V U).trans (hMw U))
  refine Lib.Resolvent.enorm_integral_treeHaar_le e' hint
    (((Lib.Graphs.measurable_wV S V).ennreal_ofReal).mul
      (Lib.Graphs.measurable_GI S hc hχ.1.continuous hGc e'.1 Fb Cχ η CL).ennreal_ofReal) fun U hU => ?_
  simp_rw [← ENNReal.ofReal_mul (Lib.Graphs.wV_nonneg S V _)]
  exact h U hU

/-- **The bound of one link** for the conditional law. -/
theorem cond_link (hA : CondLaw.PartA N ε K) (hD : CondLaw.PartD N ε K) (hc : LogRadius N c₁)
    (hχ : CutoffSpec χ₀) (hL : 0 < Real.log (F.βs m)) (V : F.Coarse m)
    {g : Field (Torus (F.side m)) (Lie N) → ℝ} (hg : ContDiff ℝ 1 g)
    (P : Field (Torus (F.side m)) (Lie N) → Lie N) (hP : Continuous P) {G : F.Fine m → ℝ} (hGc : Continuous G)
    (e' : FreeT K.b (F.side m)) (Fb Cχ η CL : ℝ)
    (h : ∀ v : Lie N, ‖v‖ ≤ 1 → ∀ U : F.Fine m, (∀ e, inTreeT K.b e → U e = 1) →
      ‖∫ W, Lib.Graphs.wV S V (Function.update U e'.1 W) * PhiI S g P e'.1 v (Function.update U e'.1 W)
          ∂haarSU N‖ₑ ≤
        ∫⁻ W, ENNReal.ofReal (Lib.Graphs.wV S V (Function.update U e'.1 W) *
          Lib.Graphs.GI S G e'.1 Fb Cχ η CL (Function.update U e'.1 W)) ∂haarSU N) :
    ‖∫ p, PsiL S g P e'.1 (Lib.Misc.Uprime S V p.1) ∂(F.condLaw m hm1 V)‖ₑ ≤
      ∫⁻ p, ENNReal.ofReal (Lib.Graphs.GI S G e'.1 Fb Cχ η CL (Lib.Misc.Uprime S V p.1)) ∂(F.condLaw m hm1 V) := by
  haveI := ((hA F m hm1).2.1 V).1
  obtain ⟨M, hM⟩ := PsiL_bdd S hχ hL hg P hP e'.1
  have hmeas := (measurable_PsiL S hc hχ.1.continuous hg P hP e'.1).comp (Lib.Graphs.measurable_Uprime_fst S V)
  have hint : Integrable (fun p => PsiL S g P e'.1 (Lib.Misc.Uprime S V p.1)) (F.condLaw m hm1 V) :=
    (integrable_const M).mono' hmeas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => hM _)
  set I := ∫ p, PsiL S g P e'.1 (Lib.Misc.Uprime S V p.1) ∂(F.condLaw m hm1 V)
  obtain ⟨w, hw, hwI⟩ := Lib.Misc.exists_unit_inner I
  have h1 : inner ℝ I w = ∫ p, PhiI S g P e'.1 w (Lib.Misc.Uprime S V p.1) ∂(F.condLaw m hm1 V) := by
    rw [real_inner_comm, ← integral_inner hint w]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    simp only []; rw [real_inner_comm, inner_PsiL]
  have h2 : ‖I‖ₑ ≤ ‖∫ p, PhiI S g P e'.1 w (Lib.Misc.Uprime S V p.1) ∂(F.condLaw m hm1 V)‖ₑ := by
    rw [enorm_eq_nnnorm, enorm_eq_nnnorm, ← ENNReal.coe_le_coe.symm.trans Iff.rfl]
    rw [← NNReal.coe_le_coe, coe_nnnorm, coe_nnnorm, hwI, h1]
    exact le_abs_self _
  refine h2.trans (Lib.Graphs.enorm_integral_le_of_tree S hA hD V (measurable_PhiI S hc hχ.1.continuous hg P hP e'.1 w)
    (Lib.Graphs.measurable_GI S hc hχ.1.continuous hGc e'.1 Fb Cχ η CL).ennreal_ofReal ?_)
  exact tree_link S hc hχ hL V hg P hP hGc e' w Fb Cχ η CL (h w hw)

end YMFlow.M2.Proofs.BypartsP
