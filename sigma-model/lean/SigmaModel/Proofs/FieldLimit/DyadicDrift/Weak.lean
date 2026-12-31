module

public import SigmaModel.Proofs.FieldLimit.DyadicDrift.Score
public import SigmaModel.Proofs.FieldLimit.ScoreTransport.Coefficients
public import SigmaModel.Proofs.Point.Return.HistoryReturn
public import SigmaModel.Proofs.Point.Return.ErrorColumns
public import SigmaModel.Proofs.Point.Return.Field
public import SigmaModel.Proofs.Point.Lifted.Averages

/-! Stopped-history weak score identity and forward moments, L8051–L8059. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.FieldDyadicDrift

variable {n L k : ℕ} [NeZero L] {t : ℕ → ℕ} [∀ i, NeZero (t i)]

local notation "X" => rectChain t t
local notation "Ω" => Config (Site (t 0) (t 0)) n
local notation "Ξ" => TorusChain.LocHistory (rectChain t t) k n

private theorem error_measurable {Y : TorusChain} (hn : 3 ≤ n) (g : ℕ → StepGrid) (Ag : ℕ → ℝ)
    (b : ℕ → ℝ) (β : ℝ) (hr : ∀ j < k, (g j).IsRegular Ag ∧ 0 < b j)
    (D : ℕ → LiftStepData n L) (hs : ∀ j < k, LiftSmoothKernel ((D j).kernel Y j))
    (A : Y.LocHistory k n → LiftLabel (Y.Grp k) n → ℝ) (hA : Measurable A) :
    Measurable (Y.pointLiftErrors g b β D k le_rfl A) := by
  classical
  rw [show Y.pointLiftErrors g b β D k le_rfl A =
    fun q => ∑ j : Fin k, ∑ a, A q a * Y.liftHistoryError D g b β j
      (fun v => Y.pointLiftedArray D v (j.val+1) k (by omega) (Pi.single a 1)) q
      from funext (PointReturn.errors_columns D g b β le_rfl A hs)]
  exact Finset.measurable_sum _ fun j _ => Finset.measurable_sum _ fun a _ =>
    ((measurable_pi_apply a).comp hA).mul
      (PointReturn.column_measurable D g Ag b β le_rfl (by omega) hr hs j a)

theorem stopped_weak (hn : 3 ≤ n) (ht : 3 ≤ t 0) {β p : ℝ}
    (hβ : 0 < β) (hp : 2 < p) (g : ℕ → StepGrid) (Ag : ℕ → ℝ) (b : ℕ → ℝ)
    (hc : (X).IsCompatible g k) (hr : ∀ j < k, (g j).IsRegular Ag ∧ 0 < b j)
    (D : ℕ → LiftStepData n L) (hs : ∀ j < k, LiftSmoothKernel ((D j).kernel X j))
    (o : Lattice) (w : Lattice →₀ ℝ) (i : Fin n) (Q : Finset (Site (t 0) (t 0)))
    (B : ℝ)
    (hE : let A := (X).fieldRotation (J := k) (Fin.last k) o w (EuclideanSpace.single i 1)
      let E := (X).pointLiftErrors g b β D k le_rfl A
      MemLp E (ENNReal.ofReal p) ((X).locHistoryLaw g b β k) ∧
        eLpNorm E (ENNReal.ofReal p) ((X).locHistoryLaw g b β k) ≤ ENNReal.ofReal B) :
    let A := (X).fieldRotation (J := k) (Fin.last k) o w (EuclideanSpace.single i 1)
    let E := (X).pointLiftErrors g b β D k le_rfl A
    let f := fun q : Ξ => ∑ z ∈ w.support, w z *
      (X).fieldScore g b β k (((X).per k).proj (o + z)) (q (Fin.last k)) i
    let U := (X).pointLifted g b (fun q => (X).pointLiftedArray D q 0 k (Nat.zero_le _)) A
    let e := (X).liftHat g b E
    let S := (X).liftHat g b f
    let μ := torusLaw β (t 0) (t 0) n
    (∀ q x, x ∉ Q → U q x = 0) →
    Measurable U ∧ MemLp U 2 μ ∧ Measurable S ∧ MemLp S 2 μ ∧
      Measurable e ∧ MemLp e 2 μ ∧ PointWeakIdentity β Q μ S e U ∧
      eLpNorm (fun η => (eLpNorm (fun q => e (glue Q q η)) 2 (condLaw β Q η)).toReal)
        (ENNReal.ofReal p) μ ≤ ENNReal.ofReal B := by
  classical
  intro A E f U e S μ hsupport
  let ν := (X).locHistoryLaw (n := n) g b β k
  let : IsProbabilityMeasure ν := (LocHistoryMarginals.proof n hn g Ag b β k X hc hr).1
  let : IsProbabilityMeasure μ := isProbabilityMeasure_torusLaw (by omega) β _ _
  have hν₀ := LocReflectionProof.rectangular_marginal_zero (n := n) t t g b β (by omega)
  have hA : (X).IsLocFuture k A := by
    refine ⟨(X).fieldRotation_measurable (Fin.last k) o w _, ?_⟩
    intro q q' hh
    unfold A TorusChain.fieldRotation
    rw [hh (Fin.last k) (by simp)]
  have hfscore := marginal_score hn g b β Ag hc hr ((X).fieldCoarseWeight k o w) i
  have hfe (q : Ξ) : f q = ∑ x, (X).fieldCoarseWeight k o w x *
      (X).fieldScore g b β k x (q (Fin.last k)) i :=
    (coarse_score_sum o w (fun x => (X).fieldScore g b β k x (q (Fin.last k)) i)).symm
  have hfcont : Continuous f := by
    rw [funext hfe]
    exact hfscore.1.comp (continuous_apply (Fin.last k))
  have hf : (X).IsLocFuture k f := ⟨hfcont.measurable, fun q q' hh => by
    simp only [f, hh (Fin.last k) (by simp)]⟩
  have hfL := hfcont.memLp_of_hasCompactSupport (μ := ν) (p := 2)
    (HasCompactSupport.of_compactSpace _)
  have hAcont : Continuous A := by
    apply continuous_pi
    intro a
    unfold A TorusChain.fieldRotation pointRotation
    fun_prop
  have hAL := hAcont.memLp_of_hasCompactSupport (μ := ν) (p := 2)
    (HasCompactSupport.of_compactSpace _)
  have hw : ∀ᵐ h ∂ν, SpinWeakDivergence (pointInputLaw X g b β k h)
      (fun q x => liftGenerator (A (Function.update h (Fin.last k) q)) x (q x))
      (fun q => f (Function.update h (Fin.last k) q)) := by
    filter_upwards [] with h
    simp only [pointInputLaw, dite_eq_right (lt_irrefl k), hfe]
    have hinst : (X).fintype k = (inferInstance : Fintype (Site (t k) (t k))) :=
      Subsingleton.elim _ _
    simpa only [A, TorusChain.fieldRotation, Function.update_self, Fin.val_last, hinst] using
      hfscore.2
  have hAm : Measurable (PointReturn.inputArray A) := (PointReturn.inputArray_future A hA).1
  have hAL' (a : LiftLabel ((X).Grp (0+k)) n) :
      MemLp (fun q => PointReturn.inputArray A q a) (ENNReal.ofReal 2) ν := by
    simpa only [ENNReal.ofReal_ofNat, PointReturn.inputArray] using
      (memLp_pi_iff.mp hAL) (cast (congrArg (fun j => LiftLabel ((X).Grp j) n)
        (Nat.zero_add k)) a)
  have hU := PointLifted.averaged_moments hn g b Ag β hr D k le_rfl hs 2 (by norm_num)
    (PointReturn.inputArray A) hAm hAL'
  have hU' := PointReturn.field_measurable_memLp D g b β A _ rfl hU.1 hU.2
  have heM : Measurable E := error_measurable hn g Ag b β hr D hs A hA.1
  have heL : MemLp E 2 ν := hE.1.mono_exponent
    (by exact_mod_cast ENNReal.ofReal_le_ofReal hp.le)
  have hehat := Tools.liftHat_memLp X g b Ag (by omega) β hr p (by linarith) E hE.1
  have hfhat := Tools.liftHat_memLp X g b Ag (by omega) β hr 2 (by norm_num)
    f (by simpa using hfL)
  rw [hν₀] at hehat hfhat
  have he₂ := hehat.1.mono_exponent (by exact_mod_cast ENNReal.ofReal_le_ofReal hp.le)
  have heMeas := CostLabelTwo.liftHat_measurable Ag (by omega) β hr heM
  have hfMeas := CostLabelTwo.liftHat_measurable Ag (by omega) β hr hf.1
  have hglobal := PointAdjointTelescope.proof n L hn t ht g Ag b β hβ k k le_rfl hc hr
    D A f (fun j hj => PointReturn.kernel_cOne (hs j hj)) hA hf hAL hfL heL hw
  have hweak := PointWeak.proof n (t 0) hn ht β hβ Q S e U hfMeas heMeas hU'.1
    (by simpa using hfhat.1) he₂ hU'.2 hsupport hglobal
  refine ⟨hU'.1, hU'.2, hfMeas, by simpa using hfhat.1, heMeas, he₂, hweak, ?_⟩
  have herr := (PointReturnError.proof n (t 0) hn ht β p hβ hp.le Q e heMeas hehat.1).trans
    (hehat.2.trans hE.2)
  obtain ⟨κ, hκ, hκe⟩ := CostTraceLow.has_conditional_kernel (by omega : 0 < n) β Q
  have hm := heMeas.comp (Bg.LawKernel.continuous_glue_joint Q).measurable
  have hsη (η : Ω) : AEStronglyMeasurable (fun q => e (glue Q q η)) (condLaw β Q η) :=
    (heMeas.comp (continuous_glue Q η).measurable).aestronglyMeasurable
  have hnorm : Measurable fun η =>
      eLpNorm (fun q => e (glue Q q η)) 2 (condLaw β Q η) := by
    simp_rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      (hsη _), ← hκe]
    exact ((hm.enorm.pow_const _).lintegral_kernel_prod_right' (κ := κ)).pow_const _
  refine le_trans (eLpNorm_mono_enorm hnorm.ennreal_toReal.aestronglyMeasurable fun η => ?_) herr
  simp only [Real.enorm_eq_ofReal_abs, abs_of_nonneg ENNReal.toReal_nonneg]
  exact ENNReal.ofReal_toReal_le

end SigmaModel.FieldDyadicDrift

