module

public import Phi44.Statements.S12.ChainRule
public import Phi44.Statements.Foundations.S12.Existence
public import Phi44.Statements.Foundations.S8b.FlowDomain
public import Phi44.Statements.Foundations.Fnd.Gaussian
import Phi44.Proofs.Foundations.S7.Bg.Posterior
import Phi44.Proofs.Foundations.S7.Bg.Site
import Phi44.Proofs.S7.Entry.Law
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Phi44.Proofs.Foundations.S7.RefMat.ReferenceInvertible
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Forward Gaussian laws and backward disintegration

The step from the spins uses the covariance at paper line 396 and the
posterior at line 3861. For later steps, the standard noise at line 280
gives the image energy in `e.Rmap` (lines 284–285).
The composed forward law is `e.liftlaw` (lines 3829–3838).
-/

open MeasureTheory ProbabilityTheory Matrix Set
open scoped Matrix RealInnerProductSpace ENNReal

namespace Phi44.Proofs

private theorem bind_map_prod {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (μ : Measure α) (ν : Measure β) [SFinite ν]
    (f : α × β → γ) (hf : Measurable f) :
    μ.bind (fun x => ν.map fun y => f (x, y)) = (μ.prod ν).map f := by
  have hm : Measurable (fun x => ν.map fun y => f (x, y)) := by
    rw [Measure.measurable_measure]
    intro s hs
    convert measurable_measure_prodMk_left (ν := ν) (hf hs) using 1
    funext x
    exact Measure.map_apply (hf.comp measurable_prodMk_left) hs
  ext s hs
  rw [Measure.bind_apply hs hm.aemeasurable, Measure.map_apply hf hs,
    Measure.prod_apply (hf hs)]
  apply lintegral_congr
  intro x
  exact Measure.map_apply (hf.comp measurable_prodMk_left) hs

section Gaussian

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

private noncomputable def fieldGaussian (m : X → ℝ) (S : Matrix X X ℝ) :
    Measure (X → ℝ) :=
  (multivariateGaussian 0 S).map (fun x => m + WithLp.ofLp x)

private instance (m : X → ℝ) (S : Matrix X X ℝ) :
    IsProbabilityMeasure (fieldGaussian m S) := by
  unfold fieldGaussian
  infer_instance

private noncomputable def fieldChar (t x : X → ℝ) : ℂ :=
  Complex.exp ((↑(t ⬝ᵥ x) : ℂ) * Complex.I)

omit [DecidableEq X] in
private theorem measurable_fieldChar (t : X → ℝ) : Measurable (fieldChar t) := by
  unfold fieldChar dotProduct
  fun_prop

omit [DecidableEq X] in
private theorem norm_fieldChar (t x : X → ℝ) : ‖fieldChar t x‖ = 1 := by
  simp [fieldChar, Complex.norm_exp]

omit [DecidableEq X] in
private theorem fieldChar_add (t x y : X → ℝ) :
    fieldChar t (x + y) = fieldChar t x * fieldChar t y := by
  rw [fieldChar, dotProduct_add, Complex.ofReal_add, add_mul, Complex.exp_add]
  rfl

omit [DecidableEq X] in
private theorem charFun_map_toLp (μ : Measure (X → ℝ)) (t : EuclideanSpace ℝ X) :
    charFun (μ.map (WithLp.toLp 2)) t = ∫ x, fieldChar (WithLp.ofLp t) x ∂μ := by
  rw [charFun, integral_map (WithLp.measurable_toLp _ _).aemeasurable (by fun_prop)]
  rfl

private theorem integral_fieldChar_gaussian (m t : X → ℝ) (S : Matrix X X ℝ)
    (hS : S.PosSemidef) :
    ∫ x, fieldChar t x ∂fieldGaussian m S =
      fieldChar t m * Complex.exp (-(↑(t ⬝ᵥ S *ᵥ t) : ℂ) / 2) := by
  rw [fieldGaussian, integral_map (by fun_prop) (measurable_fieldChar t).aestronglyMeasurable]
  simp_rw [fieldChar_add, integral_const_mul]
  congr 1
  have h := charFun_multivariateGaussian (μ := (0 : EuclideanSpace ℝ X)) hS (WithLp.toLp 2 t)
  change (∫ x, fieldChar (WithLp.ofLp (WithLp.toLp 2 t)) (WithLp.ofLp x) ∂_) = _
  have he (x : EuclideanSpace ℝ X) : fieldChar t (WithLp.ofLp x) =
      Complex.exp ((↑⟪x, WithLp.toLp 2 t⟫ : ℂ) * Complex.I) := by
    simp [fieldChar, PiLp.inner_apply, dotProduct, mul_comm]
  simp_rw [he]
  change charFun (multivariateGaussian 0 S) (WithLp.toLp 2 t) = _
  simpa only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, neg_div] using h

private theorem fieldGaussian_bind (m : X → ℝ) (S : Matrix X X ℝ)
    (T : Matrix Y X ℝ) (R : Matrix Y Y ℝ) (hS : S.PosSemidef) (hR : R.PosSemidef) :
    (fieldGaussian m S).bind (fun x => fieldGaussian (T *ᵥ x) R) =
      fieldGaussian (T *ᵥ m) (T * S * Tᵀ + R) := by
  let f (z : (X → ℝ) × EuclideanSpace ℝ Y) := T *ᵥ z.1 + WithLp.ofLp z.2
  have hf : Measurable f := by unfold f mulVec dotProduct; fun_prop
  rw [show (fun x => fieldGaussian (T *ᵥ x) R) =
    (fun x => (multivariateGaussian 0 R).map fun y => f (x, y)) from rfl,
    bind_map_prod _ _ f hf]
  have hSR : (T * S * Tᵀ + R).PosSemidef :=
    (by simpa only [conjTranspose_eq_transpose_of_trivial] using
      hS.mul_mul_conjTranspose_same T : (T * S * Tᵀ).PosSemidef).add hR
  apply MeasurableEquiv.map_measurableEquiv_injective (MeasurableEquiv.toLp 2 (Y → ℝ))
  apply Measure.ext_of_charFun
  funext t
  rw [MeasurableEquiv.coe_toLp, charFun_map_toLp, charFun_map_toLp,
    integral_map hf.aemeasurable (measurable_fieldChar _).aestronglyMeasurable]
  let v : Y → ℝ := WithLp.ofLp t
  have ht (x : X → ℝ) : fieldChar v (T *ᵥ x) = fieldChar (Tᵀ *ᵥ v) x := by
    rw [fieldChar, fieldChar, dotProduct_comm (Tᵀ *ᵥ v), dotProduct_transpose_mulVec]
  change (∫ z, fieldChar v (T *ᵥ z.1 + WithLp.ofLp z.2)
      ∂((fieldGaussian m S).prod (multivariateGaussian 0 R))) = _
  simp_rw [fieldChar_add, ht]
  have hleft : Integrable (fieldChar (Tᵀ *ᵥ v)) (fieldGaussian m S) :=
    Integrable.of_bound (measurable_fieldChar _).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x => (norm_fieldChar _ x).le)
  have hright : Integrable (fun y : EuclideanSpace ℝ Y => fieldChar v (WithLp.ofLp y))
      (multivariateGaussian 0 R) :=
    Integrable.of_bound ((measurable_fieldChar v).comp (WithLp.measurable_ofLp _ _)).aestronglyMeasurable
      1 (Filter.Eventually.of_forall fun y => (norm_fieldChar v (WithLp.ofLp y)).le)
  rw [integral_prod _ (hleft.mul_prod hright)]
  simp_rw [integral_const_mul, integral_mul_const]
  rw [integral_fieldChar_gaussian _ _ _ hS, integral_fieldChar_gaussian _ _ _ hSR, ← ht m]
  have hnoise : ∫ y, fieldChar v (WithLp.ofLp y) ∂multivariateGaussian 0 R =
      Complex.exp (-(↑(v ⬝ᵥ R *ᵥ v) : ℂ) / 2) := by
    have h := integral_fieldChar_gaussian (0 : Y → ℝ) v R hR
    rw [fieldGaussian, integral_map (by fun_prop) (measurable_fieldChar v).aestronglyMeasurable] at h
    simpa [fieldChar] using h
  have hquad : v ⬝ᵥ (T * S * Tᵀ) *ᵥ v = (Tᵀ *ᵥ v) ⬝ᵥ S *ᵥ (Tᵀ *ᵥ v) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec]
    simpa only [transpose_transpose, dotProduct_comm (S *ᵥ (Tᵀ *ᵥ v))] using
      (dotProduct_transpose_mulVec (A := Tᵀ) (x := v) (y := S *ᵥ (Tᵀ *ᵥ v)))
  change (fieldChar v (T *ᵥ m) * _) * _ = fieldChar v (T *ᵥ m) *
    Complex.exp (-(↑(v ⬝ᵥ (T * S * Tᵀ + R) *ᵥ v) : ℂ) / 2)
  rw [hnoise, mul_assoc, ← Complex.exp_add, add_mulVec, dotProduct_add, hquad,
    Complex.ofReal_add]
  congr 2
  ring

end Gaussian

private theorem noiseCov_posDef (C : ObservationChain) (e : ℕ) :
    (C.noiseCov e).PosDef := by
  cases e with
  | zero =>
    exact (referenceMatricesPosDef (C.side 0)).1.smul (by norm_num)
  | succ e => exact Matrix.PosDef.one

/-- Composition of the Gaussian observations, with nondegenerate noise after a step. -/
public theorem liftLaw : Phi44.LiftLaw.Stmt := by
  intro C e d
  induction d with
  | zero =>
    intro h
    refine ⟨0, Matrix.PosSemidef.zero, by omega, ?_⟩
    intro φ
    rw [ObservationChain.forwardLaw, ObservationChain.meanMap, one_mulVec]
    simp [multivariateGaussian, CFC.sqrt]
  | succ d ih =>
    intro h
    obtain ⟨S, hS, _, hLaw⟩ := ih (by omega)
    let T := C.stepMean (e + d) (by omega)
    let R := C.noiseCov (e + d)
    have hR : R.PosDef := noiseCov_posDef C _
    have hP : (T * S * Tᵀ).PosSemidef := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using hS.mul_mul_conjTranspose_same T
    have hPD := Matrix.PosDef.posSemidef_add hP hR
    refine ⟨T * S * Tᵀ + R, hPD.posSemidef, fun _ => hPD, ?_⟩
    intro φ
    rw [ObservationChain.forwardLaw, hLaw, ObservationChain.meanMap, ← mulVec_mulVec]
    exact fieldGaussian_bind _ S T R hS hR.posSemidef

section Backward

private theorem measurable_tilted_pair {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [SigmaFinite μ] (V : X × Y → ℝ) (hV : Measurable V) :
    Measurable (fun y => (μ.tilted fun x => V (x, y)).map fun x => (x, y)) := by
  let Z (y : Y) := ∫ x, Real.exp (V (x, y)) ∂μ
  have hZ : Measurable Z := hV.exp.stronglyMeasurable.integral_prod_left'.measurable
  let w (p : X × Y) := ENNReal.ofReal (Real.exp (V p) / Z p.2)
  have hw : Measurable w := (hV.exp.div (hZ.comp measurable_snd)).ennreal_ofReal
  rw [Measure.measurable_measure]
  intro s hs
  convert (hw.indicator hs).lintegral_prod_left' (μ := μ) using 1
  funext y
  rw [Measure.map_apply measurable_prodMk_right hs, Measure.tilted, withDensity_apply _
    (measurable_prodMk_right hs), ← lintegral_indicator (measurable_prodMk_right hs)]
  rfl

private theorem reverse_bind_real {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (ν : Measure Y) (K : Y → Measure X) (hP : ∀ y, IsProbabilityMeasure (K y))
    (hK : Measurable (fun y => (K y).map fun x => (x, y)))
    {s : Set (X × Y)} (hs : MeasurableSet s) :
    (ν.bind (fun y => (K y).map fun x => (x, y))).real s =
      ∫ y, ∫ x, s.indicator (1 : X × Y → ℝ) (x, y) ∂K y ∂ν := by
  have hm : Measurable (fun y => ((K y).map fun x => (x, y)) s) :=
    (Measure.measurable_coe hs).comp hK
  rw [measureReal_def, Measure.bind_apply hs hK.aemeasurable, ← integral_toReal hm.aemeasurable]
  · apply integral_congr_ae
    filter_upwards [] with y
    rw [← measureReal_def, ← integral_indicator_one hs]
    exact integral_map (φ := fun x : X => (x, y))
      measurable_prodMk_right.aemeasurable
      (measurable_const.indicator hs : Measurable (s.indicator (1 : X × Y → ℝ))).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun y => by
      have := hP y
      exact measure_lt_top _ _

private theorem tilted_add_constant {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (V : X → ℝ) (c : ℝ) :
    μ.tilted (fun x => V x + c) = μ.tilted V := by
  unfold Measure.tilted
  congr 1
  funext x
  simp_rw [Real.exp_add, integral_mul_const, mul_div_mul_right _ _ (Real.exp_pos c).ne']

private theorem first_joint (L : ℕ) [NeZero L] (mass g : ℝ) (hg : 0 < g)
    (hspin : ∀ y, HasGibbsDensity (spinPotential L mass g y)) :
    ((torusGibbs L mass g).prod (noiseLaw L)).map
        (fun p => (p.1, smoothing L *ᵥ p.1 + p.2)) =
      (gibbsLaw (firstEnergy L mass g)).bind
        (fun y => (spinConditionalLaw L mass g y).map fun x => (x, y)) := by
  let J := ((torusGibbs L mass g).prod (noiseLaw L)).map
    (fun p => (p.1, smoothing L *ᵥ p.1 + p.2))
  have hgibbs := (firstObservationPosterior L mass g hg).1
  have : IsProbabilityMeasure (torusGibbs L mass g) := isProbabilityMeasure_tilted hgibbs
  have : IsProbabilityMeasure (noiseLaw L) := by unfold noiseLaw; infer_instance
  have : IsProbabilityMeasure J := by unfold J; infer_instance
  obtain ⟨_, hmarg⟩ :=
    Entry.firstObservation_marginal firstObservationPosterior firstObservationPosteriorSite L mass g hg
  have hp (y : TorusField L) : firstPosterior L mass g y = spinConditionalLaw L mass g y := by
    unfold firstPosterior spinConditionalLaw gibbsLaw
    rw [show (fun x : TorusField L => ∑ i, (-32 * (x i - y i) ^ 2 -
        mass / 2 * x i ^ 2 - g / 4 * x i ^ 4)) =
        fun x => -spinPotential L mass g y x + ∑ i, -32 * y i ^ 2 from ?_,
      tilted_add_constant]
    funext x
    unfold spinPotential
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hk : Measurable (fun y => (spinConditionalLaw L mass g y).map fun x => (x, y)) :=
    measurable_tilted_pair volume (fun p => -spinPotential L mass g p.2 p.1)
      (by unfold spinPotential; fun_prop)
  have hP (y : TorusField L) : IsProbabilityMeasure (spinConditionalLaw L mass g y) :=
    (hspin y).isProbabilityMeasure
  rw [show gibbsLaw (firstEnergy L mass g) = firstObservationLaw L mass g from hmarg.symm]
  let ν := firstObservationLaw L mass g
  have : IsProbabilityMeasure ν := by unfold ν firstObservationLaw; infer_instance
  have : IsProbabilityMeasure (ν.bind (fun y => (spinConditionalLaw L mass g y).map
      fun x => (x, y))) :=
    isProbabilityMeasure_bind hk.aemeasurable (Filter.Eventually.of_forall fun y => by
      have := hP y
      infer_instance)
  change J = ν.bind _
  ext s hs
  apply ENNReal.toReal_eq_toReal_iff' (measure_ne_top J s) (measure_ne_top _ s) |>.mp
  change J.real s = (ν.bind (fun y => (spinConditionalLaw L mass g y).map fun x => (x, y))).real s
  rw [reverse_bind_real ν _ hP hk hs, ← integral_indicator_one hs]
  have hσ : Measurable (fun p : TorusField L × TorusField L =>
      (p.1, smoothing L *ᵥ p.1 + p.2)) := by unfold mulVec dotProduct; fun_prop
  have hF : Measurable (s.indicator (1 : TorusField L × TorusField L → ℝ)) :=
    measurable_const.indicator hs
  unfold J
  rw [integral_map hσ.aemeasurable hF.aestronglyMeasurable]
  simp_rw [← hp]
  exact (firstObservationPosterior L mass g hg).2.2 _ (measurable_const.indicator hs)
    ⟨1, fun p => by by_cases h : p ∈ s <;> simp [h]⟩

private theorem std_noise (Y : Type*) [Fintype Y] [DecidableEq Y] :
    (multivariateGaussian 0 (1 : Matrix Y Y ℝ)).map WithLp.ofLp = stdGaussianField Y := by
  rw [multivariateGaussian_zero_one, ← map_pi_eq_stdGaussian]
  exact MeasurableEquiv.map_symm_map (MeasurableEquiv.toLp 2 (Y → ℝ))

private theorem observation_joint (hBayes : ObservationPosterior.Stmt)
    {X Y : Type} [Fintype X] [Fintype Y]
    (H : (X → ℝ) → ℝ) (hH : Measurable H) (hD : HasGibbsDensity H)
    (T : Matrix Y X ℝ) :
    ((gibbsLaw H).prod (stdGaussianField Y)).map (fun p => (p.1, T *ᵥ p.1 + p.2)) =
      (gibbsLaw (fun y => -Real.log (∫ x, Real.exp
        (-H x - 1 / 2 * ∑ i, ((T *ᵥ x) i - y i) ^ 2)))).bind
        (fun y => (gibbsLaw fun x => H x + 1 / 2 * ∑ i, ((T *ᵥ x) i - y i) ^ 2).map
          fun x => (x, y)) := by
  classical
  let P := (gibbsLaw H).prod (stdGaussianField Y)
  let obs (p : (X → ℝ) × (Y → ℝ)) := T *ᵥ p.1 + p.2
  let V (p : (X → ℝ) × (Y → ℝ)) := H p.1 + 1 / 2 * ∑ i, ((T *ᵥ p.1) i - p.2 i) ^ 2
  let K (y : Y → ℝ) := gibbsLaw fun x => V (x, y)
  let J := P.map (fun p => (p.1, obs p))
  have : IsProbabilityMeasure (gibbsLaw H) := hD.isProbabilityMeasure
  have : IsProbabilityMeasure P := by unfold P; infer_instance
  have : IsProbabilityMeasure J := by unfold J; infer_instance
  have hobs : Measurable obs := by unfold obs mulVec dotProduct; fun_prop
  have hV : Measurable V := by unfold V mulVec dotProduct; fun_prop
  have hInd : IndepFun Prod.fst Prod.snd P := indepFun_prod measurable_id measurable_id
  have hfst : P.map Prod.fst = gibbsLaw H := measurePreserving_fst.map_eq
  have hsnd : P.map Prod.snd = stdGaussianField Y := measurePreserving_snd.map_eq
  obtain ⟨_, hK, _, hCE, hMarg⟩ :=
    hBayes X Y _ P H T Prod.fst Prod.snd hH measurable_fst measurable_snd hInd hfst hsnd
  change J = (gibbsLaw _).bind (fun y => (K y).map fun x => (x, y))
  rw [← hMarg]
  have hkm : Measurable (fun y => (K y).map fun x => (x, y)) :=
    measurable_tilted_pair volume (fun p => -V p) hV.neg
  have hp (y : Y → ℝ) : IsProbabilityMeasure (K y) := (hK y).isProbabilityMeasure
  have : IsProbabilityMeasure ((P.map obs).bind (fun y => (K y).map fun x => (x, y))) :=
    isProbabilityMeasure_bind hkm.aemeasurable (Filter.Eventually.of_forall fun y => by
      have := hp y
      infer_instance)
  apply Measure.ext_prod
  intro s t hs ht
  apply ENNReal.toReal_eq_toReal_iff' (measure_ne_top J _) (measure_ne_top _ _) |>.mp
  change J.real (s ×ˢ t) = ((P.map obs).bind (fun y => (K y).map fun x => (x, y))).real (s ×ˢ t)
  rw [reverse_bind_real _ K hp hkm (hs.prod ht), ← integral_indicator_one (hs.prod ht)]
  let F : (X → ℝ) → ℝ := s.indicator 1
  have hF : Measurable F := measurable_const.indicator hs
  have hInt : Integrable (fun p : (X → ℝ) × (Y → ℝ) => F p.1) P :=
    Integrable.of_bound (hF.comp measurable_fst).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun p => by by_cases h : p.1 ∈ s <;> simp [F, h])
  have hrect (x : X → ℝ) (y : Y → ℝ) : (s ×ˢ t).indicator (1 : (X → ℝ) × (Y → ℝ) → ℝ) (x, y) =
      if y ∈ t then F x else 0 := by
    by_cases h : y ∈ t <;> simp [F, Set.indicator, h]
  let a (y : Y → ℝ) := ∫ x, F x ∂K y
  have ha : Measurable a := by
    let Z (y : Y → ℝ) := ∫ x, Real.exp (-V (x, y))
    have hZ : Measurable Z := hV.neg.exp.stronglyMeasurable.integral_prod_left'.measurable
    have hw : Measurable (fun p => (Real.exp (-V p) / Z p.2) * F p.1) :=
      (hV.neg.exp.div (hZ.comp measurable_snd)).mul (hF.comp measurable_fst)
    have hae := (hw.stronglyMeasurable.integral_prod_left' (μ := volume)).measurable
    unfold a K gibbsLaw
    simp_rw [integral_tilted]
    exact hae
  have hl (y : Y → ℝ) : (∫ x, (s ×ˢ t).indicator (1 : (X → ℝ) × (Y → ℝ) → ℝ)
      (x, y) ∂K y) = t.indicator a y := by
    simp_rw [hrect]
    by_cases h : y ∈ t <;> simp [h, a]
  simp_rw [hl]
  have hJR : Measurable (fun p : (X → ℝ) × (Y → ℝ) => (p.1, obs p)) :=
    measurable_fst.prodMk hobs
  have htest : Measurable ((s ×ˢ t).indicator (1 : (X → ℝ) × (Y → ℝ) → ℝ)) :=
    measurable_const.indicator (hs.prod ht)
  unfold J
  rw [integral_map hJR.aemeasurable htest.aestronglyMeasurable,
    integral_map hobs.aemeasurable (ha.indicator ht).aestronglyMeasurable]
  have hpre : MeasurableSet (obs ⁻¹' t) := hobs ht
  have hpre' : MeasurableSet[MeasurableSpace.comap obs inferInstance] (obs ⁻¹' t) :=
    ⟨t, ht, rfl⟩
  have heq : P[fun p => F p.1 | MeasurableSpace.comap obs inferInstance] =ᵐ[P]
      fun p => a (obs p) := (hCE F hF hInt).2
  change (∫ p, (s ×ˢ t).indicator (1 : (X → ℝ) × (Y → ℝ) → ℝ) (p.1, obs p) ∂P) =
    ∫ p, t.indicator a (obs p) ∂P
  simp_rw [hrect, ← show ∀ p : (X → ℝ) × (Y → ℝ), (obs ⁻¹' t).indicator
    (fun p => F p.1) p = (if obs p ∈ t then F p.1 else 0) from fun _ => rfl,
    show ∀ p, t.indicator a (obs p) = (obs ⁻¹' t).indicator (a ∘ obs) p from fun _ => rfl]
  rw [integral_indicator hpre, integral_indicator hpre,
    ← setIntegral_condExp hobs.comap_le hInt hpre']
  exact setIntegral_congr_ae hpre (heq.mono fun _ h _ => h)

private theorem transportEnergy_eq_cast {n k : ℕ} (h : n = k) (H : TorusField n → ℝ) :
    transportEnergy h H = fun x => H (castField h.symm x) := by
  cases h
  rfl

private theorem measurable_transportEnergy {n k : ℕ} (h : n = k)
    (H : TorusField n → ℝ) (hH : Measurable H) :
    Measurable (transportEnergy h H) := by
  cases h
  have he : transportEnergy rfl H = H := by rfl
  rwa [he]

private theorem measurable_rgStep (b N : ℕ) [NeZero b] [NeZero N]
    (H : TorusField (b * N) → ℝ) (hH : Measurable H) :
    Measurable (rgStep b N H) := by
  have hm : Measurable (fun p : TorusField (b * N) × TorusField N =>
      Real.exp (-H p.1 - 1 / 2 * ∑ i, ((blockAvg b N *ᵥ p.1) i - p.2 i) ^ 2)) := by
    unfold mulVec dotProduct
    fun_prop
  exact hm.stronglyMeasurable.integral_prod_left'.measurable.log.neg

private theorem measurable_flowEnergy (b Q M : ℕ) [NeZero b] [NeZero Q] (mass g : ℝ)
    (j : ℕ) : Measurable (flowEnergy b Q M mass g j) := by
  induction j with
  | zero =>
    change Measurable (firstEnergy (levelSide Q b M 0) mass g)
    have hsite : Measurable (singleSitePotential mass g) := by
      have hm : Measurable (fun p : ℝ × ℝ =>
          Real.exp (-32 * (p.1 - p.2) ^ 2 - mass / 2 * p.1 ^ 2 - g / 4 * p.1 ^ 4)) := by
        fun_prop
      exact hm.stronglyMeasurable.integral_prod_left'.measurable.log.neg
    unfold firstEnergy dotProduct mulVec
    fun_prop
  | succ j ih =>
    by_cases h : j + 1 ≤ M
    · rw [flowEnergy_succ _ _ _ _ _ _ h, stepEnergy_eq _ _ _ _ _ _ h]
      exact measurable_rgStep _ _ _ (measurable_transportEnergy _ _ ih)
    · simpa only [flowEnergy, dite_eq_right h] using
        (measurable_const : Measurable (fun _ : TorusField (levelSide Q b M (j + 1)) => (0 : ℝ)))

private theorem forward_bind_joint {X Y E : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace E]
    (μ : Measure X) (ν : Measure E) [SFinite ν]
    (f : X × E → Y) (hf : Measurable f) :
    μ.bind (fun x => (ν.map fun z => f (x, z)).map fun y => (x, y)) =
      (μ.prod ν).map (fun p => (p.1, f p)) := by
  rw [← bind_map_prod μ ν _ (measurable_fst.prodMk hf)]
  congr 1
  funext x
  exact Measure.map_map measurable_prodMk_left (hf.comp measurable_prodMk_left)

private theorem level_joint (hBayes : ObservationPosterior.Stmt)
    (b N n : ℕ) [NeZero b] [NeZero N] [NeZero n] (hn : n = b * N)
    (H : TorusField n → ℝ) (hH : Measurable H) (hD : HasGibbsDensity H) :
    let T : Matrix (TorusSite N) (TorusSite n) ℝ :=
      Matrix.of fun y x => blockAvg b N y (castSite hn x)
    let W : TorusField (b * N) → ℝ := fun x => H (castField hn.symm x)
    (gibbsLaw H).bind (fun x => ((multivariateGaussian 0 (1 : Matrix (TorusSite N) (TorusSite N) ℝ)).map
      (fun z => T *ᵥ x + WithLp.ofLp z)).map fun y => (x, y)) =
      (gibbsLaw (rgStep b N W)).bind (fun y =>
        ((conditionalLaw b W y).map (castField hn.symm)).map fun x => (x, y)) := by
  subst n
  dsimp only [castSite, castField, eq_rec_constant, Matrix.of_apply]
  have hmap (x : TorusField (b * N)) :
      (multivariateGaussian 0 (1 : Matrix (TorusSite N) (TorusSite N) ℝ)).map
          (fun z => blockAvg b N *ᵥ x + WithLp.ofLp z) =
        (stdGaussianField (TorusSite N)).map (fun z => blockAvg b N *ᵥ x + z) := by
    rw [← std_noise]
    symm
    exact Measure.map_map (measurable_const.add measurable_id) (WithLp.measurable_ofLp _ _)
  change (gibbsLaw H).bind (fun x => ((multivariateGaussian 0 (1 : Matrix (TorusSite N) (TorusSite N) ℝ)).map
    (fun z => blockAvg b N *ᵥ x + WithLp.ofLp z)).map fun y => (x, y)) =
    (gibbsLaw (rgStep b N H)).bind (fun y => ((conditionalLaw b H y).map id).map fun x => (x, y))
  simp_rw [hmap, Measure.map_id]
  rw [forward_bind_joint _ _ (fun p => blockAvg b N *ᵥ p.1 + p.2)
    (by unfold mulVec dotProduct; fun_prop)]
  exact observation_joint hBayes H hH hD (blockAvg b N)

/-- The forward and backward kernels give the same one-step joint law. -/
public theorem chainConsistency_of (h1 : Phi44.FlowDomain.Stmt) (h2 : Phi44.ObservationPosterior.Stmt) :
    Phi44.ChainConsistency.Stmt := by
  intro b Q M _ _ mass g hg e he
  obtain ⟨_, hspin, hlev, _⟩ := h1 b Q M mass g hg
  cases e with
  | zero =>
    let L := levelSide Q b M 0
    change (torusGibbs L mass g).bind (fun x =>
        ((multivariateGaussian 0 ((64 : ℝ)⁻¹ • smoothing L)).map
          (fun z => smoothing L *ᵥ x + WithLp.ofLp z)).map (fun y => (x, y))) =
      (gibbsLaw (firstEnergy L mass g)).bind (fun y => (spinConditionalLaw L mass g y).map fun x => (x, y))
    have hmap (x : TorusField L) :
        (multivariateGaussian 0 ((64 : ℝ)⁻¹ • smoothing L)).map
          (fun z => smoothing L *ᵥ x + WithLp.ofLp z) =
        (noiseLaw L).map (fun z => smoothing L *ᵥ x + z) := by
      unfold noiseLaw
      symm
      exact Measure.map_map (measurable_const.add measurable_id) (WithLp.measurable_ofLp _ _)
    have : IsProbabilityMeasure (noiseLaw L) := by unfold noiseLaw; infer_instance
    simp_rw [hmap]
    rw [forward_bind_joint _ _ (fun p => smoothing L *ᵥ p.1 + p.2)
      (by unfold mulVec dotProduct; fun_prop)]
    exact first_joint L mass g hg hspin
  | succ j =>
    have htransport : stepEnergy b Q M mass g j =
        fun x => flowEnergy b Q M mass g j (castField (levelSide_succ Q b M j he).symm x) := by
      rw [stepEnergy_eq _ _ _ _ _ _ he, transportEnergy_eq_cast]
    have hu := level_joint h2 b (levelSide Q b M (j + 1)) (levelSide Q b M j)
      (levelSide_succ Q b M j he) (flowEnergy b Q M mass g j) (measurable_flowEnergy _ _ _ _ _ _)
      (hlev j (by omega))
    dsimp only at hu
    change _ = (gibbsLaw (flowEnergy b Q M mass g (j + 1))).bind _
    rw [flowEnergy_succ _ _ _ _ _ _ he, htransport]
    exact hu

end Backward

end Phi44.Proofs
