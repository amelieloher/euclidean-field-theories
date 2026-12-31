module

public import Phi44.Defs.S12.Setup
public import Phi44.Statements.Foundations.S8b.FlowDomain
public import Phi44.Statements.Foundations.S12.Existence
import Phi44.Proofs.S12.Testing.Pairing
import Phi44.Proofs.S8a.StepA.BlockActions
import Phi44.Proofs.S8b.Exports.CentralVariance
import Phi44.Proofs.S8b.Exports.Momentum
import Phi44.Proofs.S8b.Exports.PredictionAsChain
import Phi44.Proofs.S7.Ref.Form
import Phi44.Proofs.S1011.Cov.BlockWave
import Mathlib.MeasureTheory.Constructions.Pi

/-! The sector of the backward expectation, paper lines 4314 and 4347. -/

open Filter MeasureTheory Complex
open scoped ENNReal Topology Matrix ContDiff

namespace Phi44.Proofs.S12Testing

private abbrev shift {N : ℕ} (a : TorusSite N) (φ : TorusField N) : TorusField N :=
  fun x => φ (x + a)

private theorem character_add {N : ℕ} [NeZero N] (k a v : TorusSite N) :
    formWave k (a + v) = formWave k a * formWave k v := by
  simp only [formWave_char, Pi.add_apply, mul_add, Finset.sum_add_distrib, AddChar.map_add_eq_mul]

private theorem character_neg_shift {N : ℕ} [NeZero N] (k a : TorusSite N) :
    exp (-(wavePhase k (-a) * I)) = formWave k a := by
  have he := character_add k (-a) a
  rw [neg_add_cancel, show formWave k 0 = 1 by rw [formWave_char]; simp] at he
  rw [exp_neg]
  change (formWave k (-a))⁻¹ = formWave k a
  exact inv_eq_of_mul_eq_one_right he.symm

private theorem scale_character {s N : ℕ} [NeZero s] [NeZero N]
    (p : TorusSite (s * N)) (a : TorusSite N) :
    exp (-(wavePhase p (scaleSite s a) * I)) =
      exp (-(wavePhase (foldMomentum p : TorusSite N) a * I)) := by
  let j : TorusSite N := foldMomentum p
  obtain ⟨k, hk⟩ := exports_aliasIndex_exists p
  change covariance_aliasIndex j k = p at hk
  have ha (d : Fin 4) : (scaleSite s a d).val = (a d).val * s := by
    rw [scaleSite, ZMod.val_natCast, Nat.mod_eq_of_lt]
    rw [Nat.mul_comm s N]
    exact Nat.mul_lt_mul_of_pos_right (ZMod.val_lt (a d)) (NeZero.pos s)
  let n : ℕ := ∑ d, (k d).val * (a d).val
  have he : wavePhase p (scaleSite s a) = wavePhase j a + 2 * Real.pi * n := by
    rw [← hk]
    simp only [wavePhase, covariance_aliasIndex_val, ha, n]
    push_cast
    have h : (∑ d : Fin 4, ((j d).val + N * (k d).val : ℝ) * ((a d).val * s)) =
        (s : ℝ) * (∑ d : Fin 4, ((j d).val : ℝ) * (a d).val) +
          (s : ℝ) * N * (∑ d : Fin 4, ((k d).val : ℝ) * (a d).val) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h]
    field_simp [Nat.cast_ne_zero.mpr (NeZero.ne s), Nat.cast_ne_zero.mpr (NeZero.ne N)]
  change _ = exp (-(wavePhase j a * I))
  rw [he, ofReal_add, add_mul, neg_add, exp_add]
  have hphase : (((2 * Real.pi * n : ℝ) : ℂ) * I) = (n : ℂ) * (2 * Real.pi * I) := by
    push_cast
    ring
  rw [hphase, exp_neg (↑n * (2 * ↑Real.pi * I)), exp_nat_mul, exp_two_pi_mul_I, one_pow, inv_one, mul_one]

/-- A site permutation transports the normalized density and its normalizer. -/
private theorem gibbsLaw_map_shift {N : ℕ} [NeZero N]
    (a : TorusSite N) (H W : TorusField N → ℝ) (hw : ∀ φ, W (shift a φ) = H φ) :
    (gibbsLaw H).map (shift a) = gibbsLaw W := by
  let e := MeasurableEquiv.piCongrLeft (fun _ : TorusSite N => ℝ) (Equiv.addRight a).symm
  have he (φ : TorusField N) : e φ = shift a φ := by
    funext x
    simp only [e, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast,
      Equiv.symm_symm, cast_eq]
    rfl
  have hpres : MeasurePreserving e volume volume := volume_measurePreserving_piCongrLeft _ _
  have hW (φ : TorusField N) : W (e φ) = H φ := by rw [he, hw]
  have hZ : (∫ φ, Real.exp (-H φ)) = ∫ φ, Real.exp (-W φ) := by
    simpa only [Function.comp_apply, hW] using
      hpres.integral_comp' (fun φ => Real.exp (-W φ))
  rw [show shift a = e from (funext he).symm]
  refine Measure.ext_of_lintegral _ fun F _ => ?_
  rw [e.measurableEmbedding.lintegral_map]
  simp only [gibbsLaw, lintegral_tilted, hZ]
  simpa only [hW] using hpres.lintegral_comp_emb e.measurableEmbedding
    (fun φ => ENNReal.ofReal (Real.exp (-W φ) / ∫ ψ, Real.exp (-W ψ)) * F φ)

private theorem spin_posterior_shift {N : ℕ} [NeZero N]
    (mass g : ℝ) (a : TorusSite N) (y : TorusField N) :
    (spinConditionalLaw N mass g y).map (shift a) = spinConditionalLaw N mass g (shift a y) := by
  unfold spinConditionalLaw
  apply gibbsLaw_map_shift
  intro φ
  unfold spinPotential
  exact Fintype.sum_equiv (Equiv.addRight a) _ _ (fun _ => rfl)

/-- A coarse shift lifts through a block link to the shift by `b a` on the fine torus. -/
private theorem block_posterior_shift {b N : ℕ} [NeZero b] [NeZero N]
    {H : TorusField (b * N) → ℝ} (hH : IsLatticeSymmetric H)
    (a : TorusSite N) (y : TorusField N) :
    (conditionalLaw b H y).map (shift (scaleSite b a)) = conditionalLaw b H (shift a y) := by
  have hT (φ : TorusField (b * N)) :
      blockAvg b N *ᵥ shift (scaleSite b a) φ = shift a (blockAvg b N *ᵥ φ) := by
    funext u
    change (∑ x, blockAvg b N u x * φ (x + scaleSite b a)) =
      ∑ x, blockAvg b N (u + a) x * φ x
    exact Fintype.sum_equiv (Equiv.addRight (scaleSite b a)) _ _
      (fun x => by rw [Equiv.coe_addRight, stepA_block_translate])
  unfold conditionalLaw
  apply gibbsLaw_map_shift
  intro φ
  unfold conditionalPotential
  rw [hH.1 (scaleSite b a) φ, hT]
  congr 2
  exact Fintype.sum_equiv (Equiv.addRight a) _ _ (fun _ => rfl)

private theorem integral_of_shift {N : ℕ} {μ ν : Measure (TorusField N)}
    {F : TorusField N → ℂ} {a : TorusSite N} {c : ℂ}
    (hμ : μ.map (shift a) = ν) (hF : Integrable F ν)
    (hchar : ∀ᵐ φ ∂μ, F (shift a φ) = c * F φ) :
    (∫ φ, F φ ∂ν) = c * ∫ φ, F φ ∂μ := by
  have hm : Measurable (shift a) := by fun_prop
  rw [← hμ] at hF ⊢
  rw [integral_map hm.aemeasurable hF.aestronglyMeasurable, ← integral_const_mul]
  exact integral_congr_ae hchar

private theorem transport_step_symmetry {P N b : ℕ} [NeZero P] [NeZero b] [NeZero N]
    (h : P = b * N) (p : TorusSite P) {H : TorusField P → ℝ} {F : TorusField P → ℂ}
    (hH : IsLatticeSymmetric H)
    (hF : ∀ a y, ∀ᵐ φ ∂conditionalLaw b (transportEnergy h H) y,
      transportFun h F (shift a φ) = exp (-(wavePhase p (castSite h.symm a) * I)) * transportFun h F φ)
    (hI : ∀ y, Integrable (transportFun h F) (conditionalLaw b (transportEnergy h H) y))
    (a : TorusSite N) (y : TorusField N) :
    condExpStep b (transportEnergy h H) (transportFun h F) (shift a y) =
      exp (-(wavePhase (foldMomentum p : TorusSite N) a * I)) *
        condExpStep b (transportEnergy h H) (transportFun h F) y := by
  subst P
  change (∫ φ, F φ ∂conditionalLaw b H (shift a y)) = _
  unfold condExpStep
  rw [← scale_character]
  exact integral_of_shift (block_posterior_shift hH a y) (hI (shift a y)) (hF (scaleSite b a) y)


private theorem one_step_dominated (hD : ChainDomination.Stmt) {b Q M : ℕ} [NeZero b] [NeZero Q]
    {mass g : ℝ} (hg : 0 < g) (e : ℕ) (he : e ≤ M) :
    let C := depthChain b Q M mass g
    ∀ φ : TorusField (C.extSide (e + 1)), IsProbabilityMeasure (C.stepLaw e he φ) ∧
      ∃ K : ℝ≥0∞, K < ⊤ ∧ C.stepLaw e he φ ≤ K • C.extLaw e := by
  intro C φ
  have h := hD b Q M mass g hg e 0 (by omega) φ
  change IsProbabilityMeasure ((C.stepLaw (e + 0) he φ).bind Measure.dirac) ∧
    ∃ K : ℝ≥0∞, K < ⊤ ∧ (C.stepLaw (e + 0) he φ).bind Measure.dirac ≤ K • C.extLaw e at h
  rwa [Measure.bind_dirac] at h

private theorem transportFun_apply_cast {N L : ℕ} (h : N = L)
    (F : TorusField N → ℂ) (x : TorusField L) :
    transportFun h F x = F (castField h.symm x) := by
  subst L
  rfl

private theorem transportEnergy_eq_castField {N L : ℕ} (h : N = L)
    (H : TorusField N → ℝ) :
    transportEnergy h H = fun x => H (castField h.symm x) := by
  subst L
  rfl

private theorem cast_transport_memLp {N L : ℕ} [NeZero N] [NeZero L] (h : N = L)
    (F : TorusField N → ℂ) (μ : Measure (TorusField L)) :
    MemLp (transportFun h F) 2 μ ↔ MemLp F 2 (μ.map (castField h.symm)) := by
  subst L
  change MemLp F 2 μ ↔ MemLp F 2 (μ.map id)
  rw [Measure.map_id]

private theorem cast_shift {N L : ℕ} (h : N = L) (a : TorusSite L) (φ : TorusField L) :
    castField h.symm (shift a φ) = shift (castSite h.symm a) (castField h.symm φ) := by
  subst L
  rfl

private theorem cast_measurable {N L : ℕ} (h : N = L) :
    Measurable (castField h) := by
  subst L
  exact measurable_id

private theorem shift_domination (hD : ChainDomination.Stmt) {b Q M : ℕ} [NeZero b] [NeZero Q]
    {mass g : ℝ} (hg : 0 < g) (e : ℕ) (he : e ≤ M) :
    let C := depthChain b Q M mass g
    ∀ φ : TorusField (C.extSide (e + 1)), C.stepLaw e he φ ≪ C.extLaw e := by
  intro C φ
  obtain ⟨_, K, _, hK⟩ := one_step_dominated hD hg e he φ
  exact (Measure.absolutelyContinuous_of_le hK).trans Measure.smul_absolutelyContinuous

/-- Covariance of the reverse conditional expectation under coarse translations. -/
public theorem spinsTo_inSector (hD : FlowDomain.Stmt) (hC : ChainConsistency.Stmt)
    (hDom : ChainDomination.Stmt) {b Q M : ℕ} [NeZero b] [NeZero Q] {mass g : ℝ} (hg : 0 < g)
    (p : TorusSite (levelSide Q b M 0)) (F : TorusField (levelSide Q b M 0) → ℂ)
    (hF : MemLp F 2 (spinLaw b Q M mass g))
    (hS : InSector (spinLaw b Q M mass g) p F)
    (hH : ∀ j ≤ M, IsLatticeSymmetric (flowEnergy b Q M mass g j))
    (j : ℕ) (hj : j ≤ M) :
    InSector (levelLaw b Q M mass g j) (foldMomentum p)
      ((depthChain b Q M mass g).spinsTo j hj F) := by
  let C := depthChain b Q M mass g
  have hspin (a : TorusSite (levelSide Q b M 0)) :
      ∀ᵐ φ ∂C.extLaw 0, F (shift a φ) = exp (-(wavePhase p a * I)) * F φ := by
    have hs := hS (-a)
    refine hs.mono fun φ hφ => ?_
    have ht : torusShiftField (-a) φ = shift a φ := by funext x; simp [torusShiftField, shift]
    change F (torusShiftField (-a) φ) = exp (wavePhase p (-a) * I) * F φ at hφ
    have hp := (character_neg_shift p (-a)).symm
    rw [neg_neg] at hp
    change exp (wavePhase p (-a) * I) = exp (-(wavePhase p a * I)) at hp
    rw [ht, hp] at hφ
    exact hφ
  have hPred (i : ℕ) (hi : i ≤ M) : MemLp (predict b Q M mass g F i) 2 (C.extLaw (i + 1)) := by
    rw [exports_predict_eq_spinsTo b Q M mass g F i hi]
    exact spinsTo_memLp hD hC hg i hi hF
  have hz (x : TorusField (C.side 0)) : Integrable F (spinConditionalLaw (C.side 0) mass g x) := by
    obtain ⟨hp, K, hKt, hK⟩ := one_step_dominated hDom hg 0 (Nat.zero_le M) x
    let : IsProbabilityMeasure (spinConditionalLaw (C.side 0) mass g x) := hp
    exact ((hF.smul_measure hKt.ne).mono_measure hK).integrable (by norm_num)
  have hc (i : ℕ) (hi : i + 1 ≤ M) (x : TorusField (C.side (i + 1))) :
      Integrable (transportFun (levelSide_succ Q b M i hi) (predict b Q M mass g F i))
        (conditionalLaw b (stepEnergy b Q M mass g i) x) := by
    obtain ⟨hp, K, hKt, hK⟩ := one_step_dominated hDom hg (i + 1) hi x
    let e := C.side_step i (Nat.lt_of_succ_le hi)
    let μ := conditionalLaw b (C.stepEnergy i (Nat.lt_of_succ_le hi)) x
    have hEn : C.stepEnergy i (Nat.lt_of_succ_le hi) = stepEnergy b Q M mass g i := by
      rw [stepEnergy_eq b Q M mass g i hi]
      exact (transportEnergy_eq_castField (levelSide_succ Q b M i hi) _).symm
    rw [← hEn]
    have hm : MemLp (predict b Q M mass g F i) 2 (μ.map (castField e.symm)) :=
      ((hPred i (by omega)).smul_measure hKt.ne).mono_measure hK
    have hm' := (cast_transport_memLp e (predict b Q M mass g F i) μ).mpr hm
    have hprob : IsProbabilityMeasure μ := by
      exact (Measure.isProbabilityMeasure_map_iff (cast_measurable e.symm).aemeasurable).mp hp
    let hfin : IsFiniteMeasure μ := ⟨hprob.measure_univ.trans_lt ENNReal.one_lt_top⟩
    exact @MemLp.integrable _ ℂ _ μ _ _ 2 (by norm_num) _ hfin hm'
  have hall (i : ℕ) (hi : i ≤ M) (a : TorusSite (C.side i)) (y : TorusField (C.side i)) :
      predict b Q M mass g F i (shift a y) =
        exp (-(wavePhase (foldMomentum p : TorusSite (C.side i)) a * I)) *
          predict b Q M mass g F i y := by
    induction i with
    | zero =>
      have hp : (foldMomentum p : TorusSite (C.side 0)) = p := by
        funext x
        exact ZMod.cast_id _ _
      rw [hp]
      exact integral_of_shift (spin_posterior_shift mass g a y) (hz (shift a y))
        ((shift_domination hDom hg 0 (Nat.zero_le M) y).ae_le (hspin a))
    | succ i ih =>
      have hi' : i ≤ M := by omega
      let e := levelSide_succ Q b M i hi
      have hd (m : ℕ) : levelSide Q b M m ∣ levelSide Q b M 0 := by
        simp only [levelSide, Nat.sub_zero]
        exact Nat.mul_dvd_mul_left Q (pow_dvd_pow b (Nat.sub_le _ _))
      have hfold := exports_foldMomentum_foldMomentum
        (show levelSide Q b M (i + 1) ∣ levelSide Q b M i from e.symm ▸ dvd_mul_left _ _)
        (hd i) p
      have hiI := hc i hi
      rw [stepEnergy_eq b Q M mass g i hi] at hiI
      change predict b Q M mass g F (i + 1) (shift a y) =
        exp (-(wavePhase (foldMomentum p : TorusSite (levelSide Q b M (i + 1))) a * I)) *
          predict b Q M mass g F (i + 1) y
      simp only [predict, dite_eq_left hi, stepEnergy_eq b Q M mass g i hi]
      rw [← hfold]
      apply transport_step_symmetry e (foldMomentum p) (hH i hi') _ hiI a y
      intro t x
      exact ae_of_all _ fun φ => by
        simp only [transportFun_apply_cast]
        exact (congrArg (predict b Q M mass g F i) (cast_shift e t φ)).trans
          (ih hi' (castSite e.symm t) (castField e.symm φ))
  rw [← exports_predict_eq_spinsTo]
  intro a
  exact ae_of_all _ fun φ => by
    have ht : torusShiftField a φ = shift (-a) φ := by
      funext x
      exact congrArg φ (sub_eq_add_neg x a)
    have he := hall j hj (-a) φ
    change predict b Q M mass g F j (shift (-a) φ) =
      exp (-(wavePhase (foldMomentum p : TorusSite (levelSide Q b M j)) (-a) * I)) *
        predict b Q M mass g F j φ at he
    rw [character_neg_shift] at he
    exact (congrArg (predict b Q M mass g F j) ht).trans he

end Phi44.Proofs.S12Testing
