module

public import Phi44Eps.Statements.S7.FlowStatements
import Mathlib.Tactic.Abel
import Phi44Eps.Proofs.S5.FreeInequalities.Invariant
import Phi44Eps.Proofs.S5.FreeLaws.Embed
import Phi44Eps.Proofs.S5.FreeState.Main
import Phi44Eps.Proofs.S7.Flow.Signs
import Phi44Eps.Proofs.S7.Running.Sums
import Phi44Eps.Proofs.S7.Scaled.Reindex
import Phi44Eps.Proofs.S7.Series.Kernel
import Phi44Eps.Proofs.S7.Series.Shape

/-!
# Symmetries of the measures `P_R` and `μ_{n,R}` on the lattice

Paper `paper/phi44eps.tex`, lines 226–234. The free state is invariant under translations and under `x ↦ -x`, and a cumulant does not depend on the order of the points. So `P_R` and `μ_{n,R}` are even, and `μ_{n,R}` does not
change if the points are permuted and the configuration is moved back to the representative with its first point at the origin. The total mass of `μ_{2,R}` is `6g_R` (line 232).
-/

public section

open Finset MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.CutoffData

variable {ε : ℝ} {g : ℝ≥0∞} {lam R : ℝ}

private theorem scaled_neg (R : ℝ) (x : Site) : scaledSite R (-x) = -scaledSite R x := by
  ext k
  simp [scaledSite, siteToSpace]

private theorem scaled_sub (R : ℝ) (x y : Site) : scaledSite R (x - y) = scaledSite R x - scaledSite R y := by
  ext k
  simp [scaledSite, siteToSpace, mul_sub]

private theorem cumulant_neg (hp : IsFlowParam ε g lam) (hR : 0 < R) {ι : Type} [Fintype ι] [DecidableEq ι] (x : ι → Site) :
    signedCumulant (cutLaw ε g lam R 0) (fun i => -x i) = signedCumulant (cutLaw ε g lam R 0) x := by
  have hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5) := ⟨hp.1, hp.2.1.trans (by norm_num)⟩
  have hJ := FlowSeries.isInteractionKernel_cutKernel hε lam hR
  have hm : (cutLaw ε g lam R 0).map (fun φ x => φ (-x)) = cutLaw ε g lam R 0 :=
    (freeStateInvariant.1 g (-lam) _ 0 hp.2.2 hJ le_rfl (freeStateLimit g (-lam) _ hp.2.2 hJ).1).2 (AddEquiv.neg Site) fun x => hJ.1 x
  have h := FreeLaws.signedCumulant_map (cutLaw ε g lam R 0) (fun z : Site => -z) x
  rw [hm] at h
  exact h.symm

/-- `P_R` is even. -/
theorem runningProfile_even (hp : IsFlowParam ε g lam) (hR : 0 < R) : (runningProfile ε g lam R).map (fun x => -x) = runningProfile ε g lam R := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_map hf measurable_neg, lintegral_runningProfile, lintegral_runningProfile, ← (Equiv.neg Site).tsum_eq]
  refine tsum_congr fun x => ?_
  rw [Equiv.neg_apply, scaled_neg, neg_neg, profileWeight, profileWeight, Scaled.twoPoint_neg hp hR]

private def negPinned (m : ℕ) : PinnedFamily Site m ≃ PinnedFamily Site m where
  toFun x := ⟨fun i => -x.1 i, fun i hi => by simp [x.2 i hi]⟩
  invFun x := ⟨fun i => -x.1 i, fun i hi => by simp [x.2 i hi]⟩
  left_inv x := Subtype.ext (funext fun i => neg_neg _)
  right_inv x := Subtype.ext (funext fun i => neg_neg _)

/-- `μ_{n,R}` is even. -/
theorem runningShape_even (hp : IsFlowParam ε g lam) (hR : 0 < R) (n : ℕ) : (runningShape ε g lam R n).map (fun z => -z) = runningShape ε g lam R n := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_map hf measurable_neg, lintegral_runningShape, lintegral_runningShape, ← (negPinned (2 * n)).tsum_eq]
  refine tsum_congr fun x => ?_
  have h1 : shapeWeight ε g lam R (negPinned (2 * n) x).1 = shapeWeight ε g lam R x.1 := by
    have h := cumulant_neg hp hR x.1
    simp only [shapeWeight, negPinned, Equiv.coe_fn_mk, h]
  rw [h1]
  congr 2
  funext i
  simp only [negPinned, Equiv.coe_fn_mk, Pi.neg_apply, scaled_neg, neg_neg]

private theorem val_zero {m : ℕ} [NeZero m] {i : Fin m} (hi : i.val = 0) : i = 0 := Fin.ext (by simpa using hi)

private def permPinned {m : ℕ} [NeZero m] (σ : Equiv.Perm (Fin m)) : PinnedFamily Site m ≃ PinnedFamily Site m where
  toFun x := ⟨fun i => x.1 (σ i) - x.1 (σ 0), fun i hi => by simp [val_zero hi]⟩
  invFun x := ⟨fun i => x.1 (σ.symm i) - x.1 (σ.symm 0), fun i hi => by simp [val_zero hi]⟩
  left_inv x := Subtype.ext (funext fun i => by simp [x.2 0 (by simp)])
  right_inv x := Subtype.ext (funext fun i => by simp [x.2 0 (by simp)])

/-- `μ_{n,R}` does not depend on the order of the points. -/
theorem runningShape_perm (hp : IsFlowParam ε g lam) (hR : 0 < R) (n : ℕ) [NeZero (2 * n)] (σ : Equiv.Perm (Fin (2 * n))) :
    (runningShape ε g lam R n).map (fun z => pinConfig fun i => z (σ i)) = runningShape ε g lam R n := by
  have hm : Measurable fun z : Fin (2 * n) → Space => pinConfig fun i => z (σ i) := by unfold pinConfig; fun_prop
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_map hf hm, lintegral_runningShape, lintegral_runningShape,
    ← (permPinned σ).tsum_eq fun y => ENNReal.ofReal (shapeWeight ε g lam R y.1) * f fun i => scaledSite R (y.1 i)]
  refine tsum_congr fun x => ?_
  have h1 : shapeWeight ε g lam R (permPinned σ x).1 = shapeWeight ε g lam R x.1 := by
    have h2 := Scaled.cumulant_translate hp hR (fun i => x.1 (σ i)) (-x.1 (σ 0))
    have h3 := FlowEquations.signedCumulant_comp_equiv (cutLaw ε g lam R 0) σ x.1
    simp only [← sub_eq_add_neg] at h2
    simp only [shapeWeight, permPinned, Equiv.coe_fn_mk, h2]
    rw [← h3]
    rfl
  rw [h1]
  congr 2
  funext i
  simp only [permPinned, Equiv.coe_fn_mk, pinConfig, scaled_sub]

/-- The total mass of `μ_{2,R}` is `6g_R` (line 232). -/
theorem runningShape_two_mass (hp : IsFlowParam ε g lam) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤) :
    runningShape ε g lam R 2 Set.univ = ENNReal.ofReal (6 * runningCoupling ε g lam R) := by
  have H := shapeSeries ε g lam R hp hR hχ
  obtain ⟨h0, c, hc, hs⟩ := H.shape 2 (by norm_num)
  have hs' : Summable fun x : PinnedFamily Site (2 * 2) => signedCumulant (cutLaw ε g lam R 0) x.1 := by
    refine hs.of_nonneg_of_le (fun x => h0 x.1) fun x => le_mul_of_one_le_right (h0 x.1) (Real.one_le_exp (mul_nonneg hc.le ?_))
    exact Real.iSup_nonneg fun i => norm_nonneg (siteToSpace (x.1 i))
  obtain ⟨w, hw⟩ : ∃ w, w = R ^ ε / cutChi ε g lam R ^ (2 * 2) := ⟨_, rfl⟩
  have hw0 : 0 ≤ w := hw ▸ div_nonneg (Real.rpow_nonneg hR.le _) (pow_nonneg H.chi_pos.le _)
  have h1 : runningShape ε g lam R 2 Set.univ = ∑' x : PinnedFamily Site (2 * 2), ENNReal.ofReal (w * signedCumulant (cutLaw ε g lam R 0) x.1) := by
    rw [← lintegral_one, lintegral_runningShape]
    refine tsum_congr fun x => ?_
    rw [mul_one, shapeWeight_fin, runningShape_two_exponent, hw]
  have h2 := ENNReal.ofReal_tsum_of_nonneg (fun x : PinnedFamily Site (2 * 2) => mul_nonneg hw0 (h0 x.1)) (hs'.mul_left w)
  rw [h1, ← h2, tsum_mul_left, FlowRunning.coupling_eq, FlowRunning.cumulantSum, hw]
  congr 1
  have h3 := H.chi_pos.ne'
  field_simp
  ring

end Phi44Eps.Proofs.CutoffData
