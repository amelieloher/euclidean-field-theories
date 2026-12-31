module

public import YMFlow.M2.Proofs.Composed.Regular
import YMFlow.Lib.Misc.Misc04
import YMFlow.Lib.Misc.Misc10
import YMFlow.Lib.Taylor.Taylor05
import YMFlow.Lib.Taylor.Taylor13
public import YMFlow.Lib.Taylor.Taylor15
import YMFlow.Lib.Taylor.Taylor18

/-!
# The law of total variance (p.composed, 02:219-227)

For `k < j`, `m = j + 1`: `E_U` is the law of `U_j` given `U_k = U`, `U_m = V` (`tilt (PU U) p V`). The tower
property `E^{(j)}_V[g] = E^{(k)}_V[E_U[g]]` (`tower`), the derivatives `∂_Bτ_{k,m}(U,V) = E_U[∂_Bτ]` and
`Hess τ_{k,m}(U,V) = E_U[Hess τ] - var_U[∂_Bτ]`, and the identity
`E^{(k)}[Hess τ_{k,m}] - var^{(k)}[∂_Bτ_{k,m}] = E^{(j)}[Hess τ] - var^{(j)}[∂_Bτ]` (`total_variance`).
-/

@[expose] public section

noncomputable section

open scoped Topology ContDiff ENNReal
open Filter MeasureTheory

namespace YMFlow.M2.Proofs.Composed

open YMFlow

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

theorem lawGiven_eq (F : Flow K) {k m : ℕ} (hm : F.Def m) (hk : k < m)
    (V : Field (Torus (F.side m)) (SU N)) :
    F.lawGiven k m hm hk V = Lib.Taylor.tilt (F.law k (F.def_of_le hm hk.le)) (F.transDens k m hm hk) V := rfl

section Total

variable (F : Flow K) {k j : ℕ} (hkj : k < j) (hm : F.Def (j + 1)) (hk : k < j + 1)
  (V : F.Coarse j)

/-- The law of `U_j` given `U_k = U` and `U_{j+1} = V`. -/
abbrev EU (U : F.Fine k) : Measure (F.Fine j) :=
  Lib.Taylor.tilt (PU F hkj hm U) (F.transDens j (j + 1) hm (Nat.lt_succ_self j)) V

include hk in
theorem ZZ_PU (U : F.Fine k) :
    Lib.Taylor.ZZ (PU F hkj hm U) (F.transDens j (j + 1) hm (Nat.lt_succ_self j)) V =
      F.transDens k (j + 1) hm hk U V := by
  unfold Lib.Taylor.ZZ
  rw [integral_PU, transDens_lt F hkj hm hk]
  refine integral_congr_ae (Eventually.of_forall fun W => ?_)
  dsimp only
  rw [transDens_self, mul_comm]

theorem isProb_EU (U : F.Fine k) : IsProbabilityMeasure (EU F hkj hm V U) := by
  haveI := isFinite_PU F hkj hm U
  haveI := neZero_PU F hkj hm U
  exact (YMFlow.M2.Proofs.Composed.Trans.isProb (Lib.Taylor.trans_step F j hm (Nat.lt_succ_self j))) V

theorem inner_eq (g : F.Fine j → ℝ) (U : F.Fine k) :
    ∫ W, g W * F.transDens j (j + 1) hm (Nat.lt_succ_self j) W V *
        F.transDens k j hm.prev hkj U W ∂(haarField (F.side j)) =
      F.transDens k (j + 1) hm hk U V * ∫ W, g W ∂(EU F hkj hm V U) := by
  haveI := isFinite_PU F hkj hm U
  haveI := neZero_PU F hkj hm U
  have hp := Lib.Taylor.trans_step F j hm (Nat.lt_succ_self j)
  have hr := trans_mid F hkj hm hk
  rw [(YMFlow.M2.Proofs.Composed.Trans.integral_tilt hp (ν := PU F hkj hm U)) V g, ZZ_PU F hkj hm hk V U, ← mul_assoc,
    mul_inv_cancel₀ (hr.pos U V).ne', one_mul, integral_PU]

theorem num_eq {g : F.Fine j → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ W, |g W| ≤ C) :
    ∫ W, g W * F.transDens j (j + 1) hm (Nat.lt_succ_self j) W V ∂(F.law j hm.prev) =
      ∫ U, (∫ W, g W ∂(EU F hkj hm V U)) * F.transDens k (j + 1) hm hk U V
        ∂(F.law k (F.def_of_le hm hk.le)) := by
  have hp := Lib.Taylor.trans_step F j hm (Nat.lt_succ_self j)
  obtain ⟨c, A, hc, hb⟩ := hp.bdd
  rw [integral_law_chain F hm.prev hkj (φ := fun W => g W *
    F.transDens j (j + 1) hm (Nat.lt_succ_self j) W V) (hg.mul (hp.meas V)) (C := C * A) fun W => ?_]
  · refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    dsimp only
    rw [inner_eq F hkj hm hk V g U, mul_comm]
  · rw [abs_mul, abs_of_pos (hp.pos W V)]
    exact mul_le_mul (hC W) (hb W V).2 (hp.pos W V).le ((abs_nonneg _).trans (hC W))

include hkj in
theorem ZZ_chain :
    Lib.Taylor.ZZ (F.law j hm.prev) (F.transDens j (j + 1) hm (Nat.lt_succ_self j)) V =
      Lib.Taylor.ZZ (F.law k (F.def_of_le hm hk.le)) (F.transDens k (j + 1) hm hk) V := by
  have h := num_eq F hkj hm hk V (g := fun _ => (1 : ℝ)) measurable_const (C := 1) fun _ => by simp
  unfold Lib.Taylor.ZZ
  simp only [one_mul] at h
  rw [h]
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  haveI := isProb_EU F hkj hm V U
  simp

/-- The tower property: `E^{(j)}_V[g] = E^{(k)}_V[E_U[g]]`. -/
theorem tower {g : F.Fine j → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ W, |g W| ≤ C) :
    ∫ W, g W ∂(Lib.Taylor.tilt (F.law j hm.prev) (F.transDens j (j + 1) hm (Nat.lt_succ_self j)) V) =
      ∫ U, (∫ W, g W ∂(EU F hkj hm V U))
        ∂(Lib.Taylor.tilt (F.law k (F.def_of_le hm hk.le)) (F.transDens k (j + 1) hm hk) V) := by
  haveI := Lib.Misc.isProbabilityMeasure_law F j hm.prev
  haveI := Lib.Misc.isProbabilityMeasure_law F k (F.def_of_le hm hk.le)
  rw [(YMFlow.M2.Proofs.Composed.Trans.integral_tilt (Lib.Taylor.trans_step F j hm (Nat.lt_succ_self j))) V g,
    (YMFlow.M2.Proofs.Composed.Trans.integral_tilt (trans_mid F hkj hm hk)) V, num_eq F hkj hm hk V hg hC, ZZ_chain F hkj hm hk V]

include hk in
theorem measurable_E {g : F.Fine j → ℝ} (hg : Measurable g) :
    Measurable fun U => ∫ W, g W ∂(EU F hkj hm V U) := by
  haveI := isProbabilityMeasure_haarField N (F.side j)
  have hp := Lib.Taylor.trans_step F j hm (Nat.lt_succ_self j)
  have hr := trans_mid F hkj hm hk
  obtain ⟨hq, -⟩ := chain F k j hm.prev hkj
  have e : (fun U => ∫ W, g W ∂(EU F hkj hm V U)) = fun U =>
      (F.transDens k (j + 1) hm hk U V)⁻¹ * ∫ W, g W *
        F.transDens j (j + 1) hm (Nat.lt_succ_self j) W V *
          F.transDens k j hm.prev hkj U W ∂(haarField (F.side j)) := by
    funext U
    rw [inner_eq F hkj hm hk V g U, ← mul_assoc, inv_mul_cancel₀ (hr.pos U V).ne', one_mul]
  rw [e]
  have hf : Measurable fun y : F.Fine k × F.Fine j =>
      g y.2 * F.transDens j (j + 1) hm (Nat.lt_succ_self j) y.2 V * F.transDens k j hm.prev hkj y.1 y.2 :=
    ((hg.comp measurable_snd).mul ((hp.meas V).comp measurable_snd)).mul hq
  exact ((hr.meas V).inv).mul
    (hf.stronglyMeasurable.integral_prod_right' (ν := haarField (F.side j))).measurable

theorem bound_E {g : F.Fine j → ℝ} {C : ℝ} (hC : ∀ W, |g W| ≤ C) (U : F.Fine k) :
    |∫ W, g W ∂(EU F hkj hm V U)| ≤ C := by
  haveI := isProb_EU F hkj hm V U
  have := norm_integral_le_of_norm_le_const (μ := EU F hkj hm V U) (C := C)
    (Eventually.of_forall fun W => by rw [Real.norm_eq_abs]; exact hC W)
  simpa using this

end Total

/-- `∫ (f - E f)² = ∫ f² - (E f)²` for a probability measure. -/
theorem var_expand {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {f : X → ℝ} (hf : Integrable f μ) (hf2 : Integrable (fun x => f x ^ 2) μ) :
    ∫ x, (f x - ∫ y, f y ∂μ) ^ 2 ∂μ = ∫ x, f x ^ 2 ∂μ - (∫ x, f x ∂μ) ^ 2 := by
  have h := Lib.Taylor.cov_expand hf hf (by simpa only [pow_two] using hf2)
  simp only [← pow_two] at h
  exact h

/-- The algebra of the law of total variance. -/
theorem total_abstract {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] (μk : Measure X)
    (μj : Measure Y) [IsProbabilityMeasure μk] [IsProbabilityMeasure μj] (f h : Y → ℝ)
    (Ef Eff Eh a hess : X → ℝ) (ha : ∀ U, a U = Ef U)
    (hhess : ∀ U, hess U = Eh U - (Eff U - Ef U ^ 2)) (iEf : Integrable Ef μk)
    (iEff : Integrable Eff μk) (iEh : Integrable Eh μk) (iEf2 : Integrable (fun U => Ef U ^ 2) μk)
    (if1 : Integrable f μj) (if2 : Integrable (fun W => f W ^ 2) μj)
    (t1 : ∫ W, h W ∂μj = ∫ U, Eh U ∂μk) (t2 : ∫ W, f W ^ 2 ∂μj = ∫ U, Eff U ∂μk)
    (t3 : ∫ W, f W ∂μj = ∫ U, Ef U ∂μk) :
    ∫ U, hess U ∂μk - ∫ U, (a U - ∫ U', a U' ∂μk) ^ 2 ∂μk =
      ∫ W, h W ∂μj - ∫ W, (f W - ∫ W', f W' ∂μj) ^ 2 ∂μj := by
  have e1 : Ef = a := (funext ha).symm
  have e2 : hess = fun U => Eh U - (Eff U - Ef U ^ 2) := funext hhess
  subst e1 e2
  beta_reduce
  have i3 : Integrable (fun U => Eff U - Ef U ^ 2) μk := iEff.sub iEf2
  rw [var_expand iEf iEf2, var_expand if1 if2, integral_sub iEh i3, integral_sub iEff iEf2, t1, t2, t3]
  ring

section Var

variable (F : Flow K) {k j : ℕ} (hkj : k < j) (hm : F.Def (j + 1)) (hk : k < j + 1)
  (V : F.Coarse j) (B : Field (Torus (F.side (j + 1))) (Lie N))

theorem vDeriv_mid (U : F.Fine k) :
    HS.vDeriv (F.tauKM k (j + 1) hm hk U) V B =
      ∫ W, HS.vDeriv (F.tauKM j (j + 1) hm (Nat.lt_succ_self j) W) V B ∂(EU F hkj hm V U) := by
  haveI := isFinite_PU F hkj hm U
  haveI := neZero_PU F hkj hm U
  have hp := Lib.Taylor.trans_step F j hm (Nat.lt_succ_self j)
  have hr := trans_mid F hkj hm hk
  exact (YMFlow.M2.Proofs.Composed.Trans.vDeriv_energy hp (ν := PU F hkj hm U)) V B (H := F.tauKM k (j + 1) hm hk U)
    (fun V' => by rw [ZZ_PU F hkj hm hk V' U, hr.hexp]) (hr.regτ.smooth U V)

theorem vHess_mid (U : F.Fine k) :
    HS.vHess (F.tauKM k (j + 1) hm hk U) V B =
      ∫ W, HS.vHess (F.tauKM j (j + 1) hm (Nat.lt_succ_self j) W) V B ∂(EU F hkj hm V U) -
        (∫ W, HS.vDeriv (F.tauKM j (j + 1) hm (Nat.lt_succ_self j) W) V B *
            HS.vDeriv (F.tauKM j (j + 1) hm (Nat.lt_succ_self j) W) V B ∂(EU F hkj hm V U) -
          (∫ W, HS.vDeriv (F.tauKM j (j + 1) hm (Nat.lt_succ_self j) W) V B ∂(EU F hkj hm V U)) ^ 2) := by
  haveI := isFinite_PU F hkj hm U
  haveI := neZero_PU F hkj hm U
  haveI := isProb_EU F hkj hm V U
  have hp := Lib.Taylor.trans_step F j hm (Nat.lt_succ_self j)
  have hr := trans_mid F hkj hm hk
  rw [(YMFlow.M2.Proofs.Composed.Trans.vHess_energy hp (ν := PU F hkj hm U)) V B (H := F.tauKM k (j + 1) hm hk U)
    (fun V' => by rw [ZZ_PU F hkj hm hk V' U, hr.hexp]) (hr.regτ.smooth U V)]
  have hs1 : Integrable (fun W => HS.vDeriv (F.tauKM j (j + 1) hm (Nat.lt_succ_self j) W) V B)
      (EU F hkj hm V U) := (hp.memLp_score V B).integrable le_rfl
  simp only [pow_two]
  rw [Lib.Taylor.cov_expand hs1 hs1 (hp.integrable_mul_score V B hs1)]

include hkj in
/-- The law of total variance (02:224-226). -/
theorem total_variance :
    ∫ U, HS.vHess (F.tauKM k (j + 1) hm hk U) V B
        ∂(Lib.Taylor.tilt (F.law k (F.def_of_le hm hk.le)) (F.transDens k (j + 1) hm hk) V) -
      ∫ U, (HS.vDeriv (F.tauKM k (j + 1) hm hk U) V B - ∫ U', HS.vDeriv (F.tauKM k (j + 1) hm hk U') V B
          ∂(Lib.Taylor.tilt (F.law k (F.def_of_le hm hk.le)) (F.transDens k (j + 1) hm hk) V)) ^ 2
        ∂(Lib.Taylor.tilt (F.law k (F.def_of_le hm hk.le)) (F.transDens k (j + 1) hm hk) V) =
    ∫ W, HS.vHess (F.tauKM j (j + 1) hm (Nat.lt_succ_self j) W) V B
        ∂(Lib.Taylor.tilt (F.law j hm.prev) (F.transDens j (j + 1) hm (Nat.lt_succ_self j)) V) -
      ∫ W, (HS.vDeriv (F.tauKM j (j + 1) hm (Nat.lt_succ_self j) W) V B -
          ∫ W', HS.vDeriv (F.tauKM j (j + 1) hm (Nat.lt_succ_self j) W') V B
            ∂(Lib.Taylor.tilt (F.law j hm.prev) (F.transDens j (j + 1) hm (Nat.lt_succ_self j)) V)) ^ 2
        ∂(Lib.Taylor.tilt (F.law j hm.prev) (F.transDens j (j + 1) hm (Nat.lt_succ_self j)) V) := by
  have hp := Lib.Taylor.trans_step F j hm (Nat.lt_succ_self j)
  have hr := trans_mid F hkj hm hk
  haveI := Lib.Misc.isProbabilityMeasure_law F j hm.prev
  haveI := Lib.Misc.isProbabilityMeasure_law F k (F.def_of_le hm hk.le)
  haveI := (YMFlow.M2.Proofs.Composed.Trans.isProb hp (ν := F.law j hm.prev)) V
  haveI := (YMFlow.M2.Proofs.Composed.Trans.isProb hr (ν := F.law k (F.def_of_le hm hk.le))) V
  obtain ⟨C, hC⟩ := hp.bound_score V B
  have hfm := hp.regτ.measurable_vDeriv hp.measτ V B
  have hhm := hp.regτ.measurable_vHess hp.measτ V B
  have hffC : ∀ W, |HS.vDeriv (F.tauKM j (j + 1) hm (Nat.lt_succ_self j) W) V B ^ 2| ≤ C * C :=
    fun W => by
      rw [pow_two, abs_mul]
      exact mul_le_mul (hC W).1 (hC W).1 (abs_nonneg _) ((abs_nonneg _).trans (hC W).1)
  have iE : ∀ {g : F.Fine j → ℝ}, Measurable g → ∀ {C' : ℝ}, (∀ W, |g W| ≤ C') →
      Integrable (fun U => ∫ W, g W ∂(EU F hkj hm V U))
        (Lib.Taylor.tilt (F.law k (F.def_of_le hm hk.le)) (F.transDens k (j + 1) hm hk) V) := fun hg _ hC' =>
    Lib.Misc.integrable_of_bdd (measurable_E F hkj hm hk V hg) (bound_E F hkj hm V hC')
  have hEf2 : Integrable (fun U => (∫ W, HS.vDeriv (F.tauKM j (j + 1) hm (Nat.lt_succ_self j) W) V B
      ∂(EU F hkj hm V U)) ^ 2) (Lib.Taylor.tilt (F.law k (F.def_of_le hm hk.le)) (F.transDens k (j + 1) hm hk) V) :=
    Lib.Misc.integrable_of_bdd ((measurable_E F hkj hm hk V hfm).pow_const 2) (B := C * C) fun U => by
      rw [pow_two, abs_mul]
      have := bound_E F hkj hm V (fun W => (hC W).1) U
      exact mul_le_mul this this (abs_nonneg _) ((abs_nonneg _).trans this)
  have hf2m : Measurable fun W => HS.vDeriv (F.tauKM j (j + 1) hm (Nat.lt_succ_self j) W) V B ^ 2 :=
    hfm.pow_const 2
  refine total_abstract _ _ _ _ _ _ _ _ _ (fun U => vDeriv_mid F hkj hm hk V B U)
    (fun U => by rw [vHess_mid F hkj hm hk V B U]; simp only [pow_two])
    (iE hfm (C' := C) fun W => (hC W).1) (iE hf2m hffC) (iE hhm (C' := C) fun W => (hC W).2) hEf2
    ((hp.memLp_score V B).integrable le_rfl) (Lib.Misc.integrable_of_bdd hf2m hffC)
    (tower F hkj hm hk V hhm (C := C) fun W => (hC W).2) (tower F hkj hm hk V hf2m hffC)
    (tower F hkj hm hk V hfm (C := C) fun W => (hC W).1)

end Var

end YMFlow.M2.Proofs.Composed
