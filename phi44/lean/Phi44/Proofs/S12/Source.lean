module

public import Phi44.Statements.S12.SourceResolvent
public import Phi44.Statements.Foundations.S12.Existence
public import Phi44.Statements.Foundations.S8b.FlowDomain
public import Phi44.Statements.S8b.Exports
public import Phi44.Statements.S8b.TunedMass
import Phi44.Proofs.S8a.StepA.BlockActions
import Phi44.Proofs.S8b.Exports.CentralVariance
import Phi44.Proofs.S8b.Exports.Momentum
import Phi44.Proofs.S8b.Exports.ProjectionBounds
import Phi44.Proofs.S8b.Exports.Wave
import Phi44.Proofs.S8b.Exports.WaveGenerator
import Phi44.Proofs.S7.Ref.Form
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# The level source and its resolvent

For the source at paper line 4307, the generator and the spin prediction have the
character of the folded wave. The prediction is the same iteration of the
one-step conditional laws as in (S5), at paper lines 2484–2488.
-/

open Filter MeasureTheory Complex
open scoped ENNReal Topology Matrix ContDiff

namespace Phi44.Proofs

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
    (hμ : μ.map (shift a) = ν) (hF : Integrable F ν) (hchar : ∀ φ, F (shift a φ) = c * F φ) :
    (∫ φ, F φ ∂ν) = c * ∫ φ, F φ ∂μ := by
  have hm : Measurable (shift a) := by fun_prop
  rw [← hμ] at hF ⊢
  rw [integral_map hm.aemeasurable hF.aestronglyMeasurable]
  simpa only [Function.comp_apply, hchar] using integral_const_mul (μ := μ) c F

private theorem integral_map_castField {N N' : ℕ} (h : N = N')
    (μ : Measure (TorusField N)) (f : TorusField N' → ℂ) :
    (∫ x, f x ∂μ.map (castField h)) = ∫ x, f (castField h x) ∂μ := by
  subst N'
  exact MeasurableEmbedding.id.integral_map _

private theorem transportFun_apply_cast {N N' : ℕ} (h : N = N')
    (f : TorusField N → ℂ) (x : TorusField N') :
    transportFun h f x = f (castField h.symm x) := by
  subst N'
  rfl

private theorem transportEnergy_eq_castField {N N' : ℕ} (h : N = N')
    (H : TorusField N → ℝ) :
    transportEnergy h H = fun x => H (castField h.symm x) := by
  subst N'
  rfl

private theorem condExpUp_spins_succ (C : ObservationChain)
    (j e : ℕ) (he : 0 + (j + 1) = e) (h : e ≤ C.M)
    (F : TorusField (C.side 0) → ℂ) (x : TorusField (C.extSide (e + 1))) :
    C.condExpUp 0 (j + 2) (by omega) F
        (castField (congrArg (fun k => C.extSide (k + 1)) he.symm) x) =
      ∫ y, C.condExpUp 0 (j + 1) (by omega) F
        (castField (congrArg C.extSide he.symm) y) ∂C.stepLaw e h x := by
  subst e
  rfl

private theorem spinsTo_succ (C : ObservationChain) (j : ℕ) (h : j + 1 ≤ C.M)
    (F : TorusField (C.side 0) → ℂ) (x : TorusField (C.side (j + 1))) :
    C.spinsTo (j + 1) h F x =
      ∫ y, C.spinsTo j (by omega) F y ∂C.stepLaw (j + 1) h x := by
  unfold ObservationChain.spinsTo
  exact condExpUp_spins_succ C j (j + 1) (Nat.zero_add _) h F x

/-- The two reverse recursions use the same conditional laws, with a cast of the fine side. -/
private theorem predict_eq_spinsTo (b Q M : ℕ) [NeZero b] [NeZero Q]
    (mass g : ℝ) (F : TorusField (levelSide Q b M 0) → ℂ)
    (j : ℕ) (hj : j ≤ M) :
    predict b Q M mass g F j = (depthChain b Q M mass g).spinsTo j hj F := by
  induction j with
  | zero => rfl
  | succ j ih =>
    funext x
    rw [predict, dite_eq_left hj]
    let C := depthChain b Q M mass g
    have hc : j + 1 ≤ C.M := hj
    refine Eq.trans ?_ (spinsTo_succ C j hc F x).symm
    unfold condExpStep
    change _ = ∫ y, C.spinsTo j (by omega) F y ∂
      (conditionalLaw C.b (C.stepEnergy j (Nat.lt_of_succ_le hc)) x).map
        (castField (C.side_step j (Nat.lt_of_succ_le hc)).symm)
    rw [integral_map_castField]
    have henergy : C.stepEnergy j (Nat.lt_of_succ_le hc) = stepEnergy b Q M mass g j := by
      rw [stepEnergy_eq b Q M mass g j hj]
      exact (transportEnergy_eq_castField (levelSide_succ Q b M j hj)
        (flowEnergy b Q M mass g j)).symm
    rw [henergy]
    simp_rw [transportFun_apply_cast, ih (by omega : j ≤ M)]
    rfl

private theorem transport_step_symmetry {P N b : ℕ} [NeZero P] [NeZero b] [NeZero N]
    (h : P = b * N) (p : TorusSite P) {H : TorusField P → ℝ} {F : TorusField P → ℂ}
    (hH : IsLatticeSymmetric H)
    (hF : ∀ a y, F (shift a y) = exp (-(wavePhase p a * I)) * F y)
    (hI : ∀ y, Integrable (transportFun h F) (conditionalLaw b (transportEnergy h H) y))
    (a : TorusSite N) (y : TorusField N) :
    condExpStep b (transportEnergy h H) (transportFun h F) (shift a y) =
      exp (-(wavePhase (foldMomentum p : TorusSite N) a * I)) *
        condExpStep b (transportEnergy h H) (transportFun h F) y := by
  subst P
  change (∫ φ, F φ ∂conditionalLaw b H (shift a y)) = _
  unfold condExpStep
  rw [← scale_character]
  exact integral_of_shift (block_posterior_shift hH a y) (hI (shift a y)) (hF (scaleSite b a))

/-- Iterating the posterior shifts transports the spin character to the folded momentum. -/
private theorem predict_shift (b Q M : ℕ) [NeZero b] [NeZero Q] (mass g : ℝ)
    (p : TorusSite (levelSide Q b M 0))
    (hH : ∀ j ≤ M, IsLatticeSymmetric (flowEnergy b Q M mass g j))
    (hI0 : ∀ y, Integrable (wave p) (spinConditionalLaw (levelSide Q b M 0) mass g y))
    (hI : ∀ j (hj : j + 1 ≤ M) y,
      Integrable (transportFun (levelSide_succ Q b M j hj) (predict b Q M mass g (wave p) j))
        (conditionalLaw b (stepEnergy b Q M mass g j) y))
    (j : ℕ) (hj : j ≤ M) (a : TorusSite (levelSide Q b M j)) (y : TorusField (levelSide Q b M j)) :
    predict b Q M mass g (wave p) j (shift a y) =
      exp (-(wavePhase (foldMomentum p : TorusSite (levelSide Q b M j)) a * I)) *
        predict b Q M mass g (wave p) j y := by
  induction j with
  | zero =>
    have hp : (foldMomentum p : TorusSite (levelSide Q b M 0)) = p := by
      funext i
      exact ZMod.cast_id _ _
    rw [hp]
    exact integral_of_shift (spin_posterior_shift mass g a y) (hI0 (shift a y))
      (exports_wave_translate p a)
  | succ j ih =>
    have hj' : j ≤ M := by omega
    let e := levelSide_succ Q b M j hj
    have hd (m : ℕ) : levelSide Q b M m ∣ levelSide Q b M 0 := by
      simp only [levelSide, Nat.sub_zero]
      exact Nat.mul_dvd_mul_left Q (pow_dvd_pow b (Nat.sub_le _ _))
    have hfold := exports_foldMomentum_foldMomentum
      (show levelSide Q b M (j + 1) ∣ levelSide Q b M j from e.symm ▸ dvd_mul_left _ _)
      (hd j) p
    have hi := hI j hj
    rw [stepEnergy_eq b Q M mass g j hj] at hi
    simp only [predict, dite_eq_left hj, stepEnergy_eq b Q M mass g j hj]
    rw [← hfold]
    exact transport_step_symmetry e (foldMomentum p) (hH j hj') (ih hj') hi a y

private theorem sitePartial_shift {N : ℕ} [NeZero N] {H : TorusField N → ℝ} (hH : Differentiable ℝ H)
    (hSym : IsLatticeSymmetric H) (a x : TorusSite N) (φ : TorusField N) :
    sitePartial x H (shift a φ) = sitePartial (x + a) H φ := by
  let L : TorusField N →L[ℝ] TorusField N :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (i + a)
  have he : H ∘ L = H := funext (hSym.1 a)
  have hd := ((hH (L φ)).hasFDerivAt.comp φ L.hasFDerivAt).fderiv
  rw [he] at hd
  rw [sitePartial, sitePartial, hd, ContinuousLinearMap.comp_apply]
  congr 1
  funext i
  simp only [L, ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply, Pi.single_apply,
    add_right_cancel_iff]

private theorem generator_shift {N : ℕ} [NeZero N] {H : TorusField N → ℝ}
    (hH : Differentiable ℝ H) (hSym : IsLatticeSymmetric H)
    (p a : TorusSite N) (φ : TorusField N) :
    generator H (wave p) (torusShiftField a φ) = formWave p a * generator H (wave p) φ := by
  have hc (x : TorusSite N) : waveCoeff p x = formWave p a * waveCoeff p (x - a) := by
    change ((N : ℂ) ^ 2)⁻¹ * formWave p x =
      formWave p a * (((N : ℂ) ^ 2)⁻¹ * formWave p (x - a))
    have hx : a + (x - a) = x := by abel
    calc
      _ = ((N : ℂ) ^ 2)⁻¹ * formWave p (a + (x - a)) := by rw [hx]
      _ = _ := by rw [character_add]; ring
  have ht : torusShiftField a φ = shift (-a) φ := by
    funext x
    simp only [torusShiftField, shift, sub_eq_add_neg]
  rw [ht, exports_generator_wave, exports_generator_wave, mul_neg, Finset.mul_sum]
  congr 1
  refine Fintype.sum_equiv (Equiv.addRight (-a)) _ _ fun x => ?_
  rw [sitePartial_shift hH hSym, Equiv.coe_addRight, ← sub_eq_add_neg, hc x]
  simpa only [sub_eq_add_neg] using
    mul_left_comm (sitePartial (x - a) H φ : ℂ) (formWave p a) (waveCoeff p (x - a))

private theorem memLp_of_sqNorm {N : ℕ} {μ : Measure (TorusField N)} {F : TorusField N → ℂ}
    (hF : AEStronglyMeasurable F μ) (hfin : sqNorm μ F < ⊤) : MemLp F 2 μ := by
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) hF]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat]
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hfin.ne

/-- Adding back a scalar multiple of the square-integrable wave recovers the full observable. -/
private theorem memLp_of_perpPart {N : ℕ} {μ : Measure (TorusField N)} {Y F : TorusField N → ℂ}
    (hY : MemLp Y 2 μ) (hF : MemLp (perpPart μ Y F) 2 μ) : MemLp F 2 μ := by
  have he : F = perpPart μ Y F + (l2Inner μ Y F / ((sqNorm μ Y).toReal : ℂ)) • Y := by
    funext x
    simp only [perpPart, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sub_add_cancel]
  rw [he]
  exact hF.add (hY.const_smul _)

private theorem generator_memLp {N : ℕ} [NeZero N] {μ : Measure (TorusField N)} (k : TorusSite N)
    {H : TorusField N → ℝ} (hH : ContDiff ℝ 8 H) {W : TorusField N → ℂ}
    (hW : Continuous W) (hY : MemLp (wave k) 2 μ) (c : ℂ)
    (hForce : sqNorm μ (perpPart μ (wave k) (fun φ => generator H (wave k) φ + c * W φ)) < ⊤)
    (hWick : sqNorm μ (perpPart μ (wave k) W) < ⊤) :
    MemLp (generator H (wave k)) 2 μ := by
  have hG : Continuous (generator H (wave k)) := by
    rw [show generator H (wave k) = _ from funext (exports_generator_wave H k)]
    have hd (i : TorusSite N) : Continuous (sitePartial i H) :=
      (hH.continuous_fderiv_apply (by norm_num)).comp (continuous_id.prodMk continuous_const)
    exact (continuous_finsetSum _ fun i _ =>
      (Complex.continuous_ofReal.comp (hd i)).mul continuous_const).neg
  have hP (F : TorusField N → ℂ) (hF : Continuous F) :
      Continuous (perpPart μ (wave k) F) :=
    hF.sub (continuous_const.mul (exports_wave_contDiff k).continuous)
  have hw := memLp_of_perpPart hY (memLp_of_sqNorm (hP W hW).aestronglyMeasurable hWick)
  have hf := memLp_of_perpPart hY
    (memLp_of_sqNorm (hP _ (hG.add (continuous_const.mul hW))).aestronglyMeasurable hForce)
  convert hf.sub (hw.const_mul c) using 1
  funext φ
  exact (add_sub_cancel_right _ _).symm

/-- Membership and resolvent existence for the level source of paper line 4307. -/
public theorem sourceResolvent_of (h1 : Phi44.FlowExports.Stmt)
    (h2 : Phi44.FormResolvent.ExistsUnique.Stmt) (h3 : Phi44.WavePredictionIntegrable.Stmt)
    (_h4 : Phi44.ChainConsistency.Stmt) (_h5 : Phi44.ChainDomination.Stmt)
    (_h6 : Phi44.TunedMass.Stmt) (h7 : Phi44.FlowDomain.Stmt) : Phi44.SourceResolvent.Stmt := by
  -- Fix one admissible rate before taking the successive setup thresholds.
  obtain ⟨K₀, _, hr⟩ := h1
  obtain ⟨ρ, hρ⟩ := hr.exists
  unfold SourceResolvent.Stmt TunedSetup.Eventually
  refine Eventually.of_forall fun kap => ?_
  filter_upwards [hρ, eventually_ge_atTop (3 : ℕ)] with b hb hb3
  intro bpos hodd
  let : NeZero b := ⟨bpos.ne'⟩
  filter_upwards [hb hodd] with θ hθ
  intro Q Qpos hratio
  let : NeZero Q := ⟨Qpos.ne'⟩
  filter_upwards [hθ Q hratio] with Cbar hCbar
  filter_upwards [hCbar] with K' hK'
  obtain ⟨C, _, hsmall⟩ := hK'
  filter_upwards [hsmall, self_mem_nhdsWithin] with g hg hgpos
  have hg' : 0 < g := hgpos
  intro T M hM _Ch _μ k j hj _μj _S
  let s := Stop.last b θ M hM hb3 hodd hratio.1
  obtain ⟨r, hcoords⟩ := T.isFlowCoords M hM
  have hexp := hg M s (T.lam M) (T.isTunedMass M hM) _ r _ hcoords j hj
  let mass := T.lam M
  let Ch := depthChain b Q M mass g
  let μ := spinLaw b Q M mass g
  let μj := levelLaw b Q M mass g j
  let q : TorusSite (levelSide Q b M j) := foldMomentum k
  let H := flowEnergy b Q M mass g j
  let Y := wave q
  let P : TorusField (levelSide Q b M j) → ℂ := Ch.spinsTo j hj (wave k)
  let LY := generator H Y
  have hX := hexp.2.2.2.2.1 k
  have hY := hexp.2.2.2.1 q
  have hreg : ContDiff ℝ 8 H := (hcoords j hj mass rfl).1.2.2.1
  have hsym (i : ℕ) (hi : i ≤ M) : IsLatticeSymmetric (flowEnergy b Q M mass g i) :=
    (hcoords i hi mass rfl).1.2.2.2.2.1
  have hGibbs : HasGibbsDensity H := (h7 b Q M mass g hg').2.2.1 j hj
  have hPred : P = predict b Q M mass g (wave k) j :=
    (predict_eq_spinsTo b Q M mass g (wave k) j hj).symm
  have hP : MemLp P 2 μj := by
    rw [hPred]
    exact (hexp.2.2.2.2.2 k).1
  have hLY : MemLp LY 2 μj := by
    let W := wickCube b j (levelSide Q b M j) (T.nu M j) (s.sched j) q
    have hW : Continuous W := by
      unfold W wickCube Matrix.mulVec dotProduct
      fun_prop
    exact generator_memLp q hreg hW hY.1 (((T.nu M j ^ 2 * T.coup M j : ℝ) : ℂ))
      (hY.2.2.1.trans_lt ENNReal.ofReal_lt_top) (hY.2.2.2.2.trans_lt ENNReal.ofReal_lt_top)
  let F : TorusField (levelSide Q b M j) → ℂ := fun φ =>
    (blockSymbol ((b : ℝ) ^ j) k : ℂ) * LY φ +
      (((b : ℝ) ^ j / (sqNorm μ (wave k)).toReal : ℝ) : ℂ) * P φ
  have hF : MemLp F 2 μj := (hLY.const_mul _).add (hP.const_mul _)
  have hsrc : Ch.source k j hj = perpPart μj Y F := rfl
  have hS : Ch.source k j hj ∈ sectorPerp μj q := by
    rw [hsrc]
    refine ⟨hY.1, exports_memLp_perpPart hY.1 hF, ?_, exports_perpPart_orthogonal hY.1 hF hY.2.1⟩
    intro a
    refine ae_of_all _ fun φ => ?_
    have ht : torusShiftField a φ = shift (-a) φ := by
      funext x
      simp only [torusShiftField, shift, sub_eq_add_neg]
    have hYt : Y (torusShiftField a φ) = formWave q a * Y φ := by
      rw [ht]
      exact (exports_wave_translate q (-a) φ).trans (by rw [character_neg_shift])
    have hPt : P (torusShiftField a φ) = formWave q a * P φ := by
      obtain ⟨hI0, hI⟩ := h3 b Q M mass g hg' k
      rw [ht, hPred, predict_shift b Q M mass g k hsym hI0 hI j hj, character_neg_shift]
    change perpPart μj Y F (torusShiftField a φ) = formWave q a * perpPart μj Y F φ
    simp only [perpPart, F, hYt, hPt, show LY (torusShiftField a φ) = formWave q a * LY φ from
      generator_shift (H := H) (hreg.differentiable (by norm_num)) (hsym j hj) q a φ]
    ring
  refine ⟨hX.1, hX.2.1, hY.2.1, hS, ?_⟩
  intro σ hσ
  exact (h2 _ H hreg.continuous hGibbs q hY.1 σ hσ _ hS.2.1).1

end Phi44.Proofs
