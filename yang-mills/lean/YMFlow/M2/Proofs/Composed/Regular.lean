module

public import YMFlow.M2.Proofs.Composed.Chain
public import YMFlow.Lib.Haar.Haar01
import YMFlow.Lib.Misc.Misc04
import YMFlow.Lib.Misc.Misc07
import YMFlow.Lib.Misc.Misc10
public import YMFlow.Lib.Taylor.Taylor05
import YMFlow.Lib.Taylor.Taylor13
public import YMFlow.Lib.Taylor.Taylor15
public import YMFlow.Lib.Taylor.Taylor18

/-!
# Regularity of `τ_{k,m}` (p.composed, 02:207, 02:219)

For `k < j`, `p_{k,j+1}(U,V) = ∫ p_{j,j+1}(W,V) dP_U(W)` with the finite measure `P_U = p_{k,j}(U,W) dW`, and this
is `cst · Gabs(P_U ⊗ ω)` (`transDens_Gabs`). So `p_{k,m}`, `τ_{k,m}` form a `Trans` for every `k < m` (`trans_all`),
and `Flow.TransRegular k m` holds (`transRegular`).
-/

@[expose] public section

noncomputable section

open scoped Topology ContDiff ENNReal
open Filter MeasureTheory

namespace YMFlow.M2.Proofs.Composed

open YMFlow

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

section Mid

variable (F : Flow K) {k j : ℕ} (hkj : k < j) (hm : F.Def (j + 1))

/-- The measure `p_{k,j}(U, W) dW` on the fields of the level `j`. -/
def PU (U : F.Fine k) : Measure (F.Fine j) :=
  (haarField (F.side j)).withDensity fun W => ENNReal.ofReal (F.transDens k j hm.prev hkj U W)

theorem integrable_q (U : F.Fine k) :
    Integrable (fun W => F.transDens k j hm.prev hkj U W) (haarField (F.side j)) := by
  obtain ⟨hq, c, A, hc, hb⟩ := chain F k j hm.prev hkj
  haveI := isProbabilityMeasure_haarField N (F.side j)
  exact Lib.Misc.integrable_of_bdd (hq.comp (f := fun W => (U, W)) (by fun_prop)) (B := A) fun W => by
    rw [abs_of_pos (hc.trans_le (hb U W).1)]; exact (hb U W).2

theorem isFinite_PU (U : F.Fine k) : IsFiniteMeasure (PU F hkj hm U) :=
  isFiniteMeasure_withDensity_ofReal (integrable_q F hkj hm U).2

theorem PU_real_univ (U : F.Fine k) :
    (PU F hkj hm U).real Set.univ = ∫ W, F.transDens k j hm.prev hkj U W ∂(haarField (F.side j)) := by
  obtain ⟨-, c, A, hc, hb⟩ := chain F k j hm.prev hkj
  rw [measureReal_def, PU, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_q F hkj hm U)
      (Eventually.of_forall fun W => (hc.trans_le (hb U W).1).le),
    ENNReal.toReal_ofReal (integral_nonneg fun W => (hc.trans_le (hb U W).1).le)]

theorem PU_real_bounds :
    ∃ c A : ℝ, 0 < c ∧ ∀ U, c ≤ (PU F hkj hm U).real Set.univ ∧ (PU F hkj hm U).real Set.univ ≤ A := by
  obtain ⟨-, c, A, hc, hb⟩ := chain F k j hm.prev hkj
  haveI := isProbabilityMeasure_haarField N (F.side j)
  refine ⟨c, A, hc, fun U => ?_⟩
  rw [PU_real_univ]
  constructor
  · have := integral_mono (integrable_const c) (integrable_q F hkj hm U) fun W => (hb U W).1
    simpa using this
  · have := integral_mono (integrable_q F hkj hm U) (integrable_const A) fun W => (hb U W).2
    simpa using this

theorem neZero_PU (U : F.Fine k) : NeZero (PU F hkj hm U) := by
  obtain ⟨c, A, hc, hb⟩ := PU_real_bounds F hkj hm
  refine ⟨fun h0 => ?_⟩
  have := (hb U).1
  rw [h0] at this
  simp at this
  linarith

theorem integral_PU (U : F.Fine k) (f : F.Fine j → ℝ) :
    ∫ W, f W ∂(PU F hkj hm U) =
      ∫ W, f W * F.transDens k j hm.prev hkj U W ∂(haarField (F.side j)) := by
  obtain ⟨hq, c, A, hc, hb⟩ := chain F k j hm.prev hkj
  exact Lib.Taylor.integral_tilt_aux (g := fun W => F.transDens k j hm.prev hkj U W)
    (hq.comp (f := fun W => (U, W)) (by fun_prop)) fun W => (hc.trans_le (hb U W).1).le

/-- `p_{k,j+1}(U,V) = cst · Gabs(P_U ⊗ ω)(V)`. -/
theorem transDens_Gabs (hk : k < j + 1) (U : F.Fine k) (V : F.Coarse j) :
    F.transDens k (j + 1) hm hk U V = Lib.Taylor.cst F j *
      Lib.Haar.Gabs ((PU F hkj hm U).prod (omegaLaw (F.side (j + 1)))) (F.βs j)
        (fun x => Lib.Taylor.Wq F j hm x.1 x.2) V := by
  haveI := isFinite_PU F hkj hm U
  have hm1 : Measurable fun x : F.Fine j × Ω (F.side (j + 1)) =>
      ∑ e, rho (V e * Lib.Taylor.Wq F j hm x.1 x.2 e) :=
    Finset.measurable_sum _ fun e _ => (continuous_rho N).measurable.comp
      (measurable_const.mul ((measurable_pi_apply e).comp (Lib.Taylor.measurable_Wq2 F j hm)))
  have hm2 : Measurable fun x : F.Fine j × Ω (F.side (j + 1)) =>
      Real.exp (-(F.βs j * ∑ e, rho (V e * Lib.Taylor.Wq F j hm x.1 x.2 e))) := by fun_prop
  have hi : Integrable (fun x : F.Fine j × Ω (F.side (j + 1)) =>
      Real.exp (-(F.βs j * ∑ e, rho (V e * Lib.Taylor.Wq F j hm x.1 x.2 e))))
      ((PU F hkj hm U).prod (omegaLaw (F.side (j + 1)))) := by
    refine Lib.Misc.integrable_of_bdd hm2 (B := 1) fun x => ?_
    rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    exact neg_nonpos.2 (mul_nonneg (Lib.Taylor.beta_nonneg F hm)
      (Lib.Haar.sum_rho_mem_Icc fun e => V e * Lib.Taylor.Wq F j hm x.1 x.2 e).1)
  rw [transDens_lt F hkj hm hk]
  unfold Lib.Haar.Gabs
  rw [integral_prod _ hi, integral_PU, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun W => ?_)
  simp only [transStep_eq, Lib.Taylor.Xi_eq]
  unfold Lib.Haar.Gabs
  ring

include hkj in
theorem regFam_mid (hk : k < j + 1) : Lib.Taylor.RegFam (F.transDens k (j + 1) hm hk) := by
  obtain ⟨c, A, hc, hb⟩ := PU_real_bounds F hkj hm
  have e : F.transDens k (j + 1) hm hk = fun U V => Lib.Taylor.cst F j *
      Lib.Haar.Gabs ((PU F hkj hm U).prod (omegaLaw (F.side (j + 1)))) (F.βs j)
        (fun x => Lib.Taylor.Wq F j hm x.1 x.2) V :=
    funext fun U => funext fun V => transDens_Gabs F hkj hm hk U V
  rw [e]
  refine Lib.Taylor.RegFam.const_mul (regFam_Gabs_fin (fun U => (PU F hkj hm U).prod (omegaLaw _))
    (fun U => by haveI := isFinite_PU F hkj hm U; infer_instance) (M := A) (fun U => ?_) (F.βs j)
    (Lib.Taylor.measurable_Wq2 F j hm)) _
  haveI := isFinite_PU F hkj hm U
  rw [measureReal_def, ← Set.univ_prod_univ, Measure.prod_prod, measure_univ (μ := omegaLaw (F.side (j + 1))), mul_one,
    ← measureReal_def]
  exact (hb U).2

include hkj in
theorem trans_mid (hk : k < j + 1) :
    Lib.Taylor.Trans (F.transDens k (j + 1) hm hk) (F.tauKM k (j + 1) hm hk) := by
  obtain ⟨hq, c, A, hc, hb⟩ := chain F k (j + 1) hm hk
  have hr := regFam_mid F hkj hm hk
  refine ⟨hr, hr.neg_log hc hb, fun V => hq.comp (f := fun U => (U, V)) (by fun_prop),
    ⟨c, A, hc, hb⟩, fun U V => ?_⟩
  unfold Flow.tauKM
  rw [neg_neg, Real.exp_log (hc.trans_le (hb U V).1)]

end Mid

theorem trans_all (F : Flow K) {k m : ℕ} (hm : F.Def m) (hk : k < m) :
    Lib.Taylor.Trans (F.transDens k m hm hk) (F.tauKM k m hm hk) := by
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hkj | rfl
  · exact trans_mid F hkj hm hk
  · exact Lib.Taylor.trans_step F k hm hk

/-- The clauses of `Flow.TransRegular`. -/
theorem transRegular (F : Flow K) {k m : ℕ} (hm : F.Def m) (hk : k < m) :
    F.TransRegular k m hm hk := by
  have h := trans_all F hm hk
  haveI := Lib.Misc.isProbabilityMeasure_law F k (F.def_of_le hm hk.le)
  obtain ⟨C, _, hC⟩ := h.regτ.deriv_bounds
  have h2 : (2 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
    have : ((2 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.2 le_top
    exact this
  refine ⟨fun U V => h.pos U V, fun U => Lib.Taylor.isCk_of_contDiff fun V =>
      (h.regτ.smooth U V).of_le h2, fun V => ?_, C, fun V B =>
      ⟨h.regτ.measurable_vDeriv h.measτ V B, h.regτ.measurable_vHess h.measτ V B, fun U =>
        ⟨(Lib.Taylor.contDiff_curve (h.regτ.smooth U V) B).of_le h2,
          (hC U V B).1, (hC U V B).2⟩⟩⟩
  have hE := Lib.Misc.isEnergy_energyAt F k (F.def_of_le hm hk.le)
  exact Lib.Taylor.isLaw_tilt h hE.1 hE.2 V

end YMFlow.M2.Proofs.Composed
