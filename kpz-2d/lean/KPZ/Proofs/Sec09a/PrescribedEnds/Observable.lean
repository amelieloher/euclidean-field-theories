module

public import KPZ.Statements.Sec08.Cuts
public import KPZ.Proofs.Sec09a.PrescribedEnds.Regional
import KPZ.Proofs.Foundations.JointLaws.Evaluation
import KPZ.Proofs.Foundations.Measurability.Weight
import KPZ.Proofs.Foundations.TwoEnded
import KPZ.Proofs.Sec08.Cuts.Bridge
import KPZ.Proofs.Foundations.NoiseLaws.NoiseLaw
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# Measurable observables of a spliced configuration

The two-ended height and the join error in the proof of Lemma 9.6 can be
evaluated from the noise configuration. This lets the redraw compare their
laws by applying the same measurable function to each configuration.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.PrescribedEnds

variable {l : ℝ≥0∞}

/-- Evaluation of every test via the same countable dense orthogonal system. -/
private noncomputable def coordNoise (l : ℝ≥0∞) :
    NoiseSpace l → (NoiseSpace l → ℝ) → ℝ :=
  Foundations.JointLaws.evalConfig (Classical.choose (Foundations.JointLaws.exists_noiseExpansion l))

/-- The configuration of a white noise. -/
@[expose] public def noiseConfig {Ω : Type*} (ξ : NoiseSpace l → Ω → ℝ) (ω : Ω) :
    NoiseSpace l → ℝ :=
  fun h => ξ h ω

/-- All noise coordinates are measurable. -/
public theorem measurable_config {Ω : Type*} [MeasurableSpace Ω] {ξ : NoiseSpace l → Ω → ℝ}
    (hξ : Measurable (Function.uncurry ξ)) : Measurable (noiseConfig ξ) :=
  Measurable.of_eval fun _ => hξ.of_uncurry_left

private theorem measurable_coordNoise (l : ℝ≥0∞) : Measurable (Function.uncurry (coordNoise l)) :=
  Foundations.JointLaws.measurable_evalConfig _

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ}

private theorem coordNoise_ae (hξ : IsWhiteNoise l ξ P) (h : NoiseSpace l) :
    (fun ω => coordNoise l h (noiseConfig ξ ω)) =ᵐ[P] ξ h := by
  obtain ⟨he, hspan⟩ := Classical.choose_spec (Foundations.JointLaws.exists_noiseExpansion l)
  exact Foundations.JointLaws.evalConfig_ae_eq hξ he hspan h

private theorem coordNoise_white (hξ : IsWhiteNoise l ξ P) :
    IsWhiteNoise l (fun h ω => coordNoise l h (noiseConfig ξ ω)) P where
  measurable_uncurry := (measurable_coordNoise l).comp
    (measurable_fst.prodMk ((measurable_config hξ.measurable_uncurry).comp measurable_snd))
  isGaussianProcess := hξ.isGaussianProcess.congr fun h => (coordNoise_ae hξ h).symm
  integral_eq_zero h := (integral_congr_ae (coordNoise_ae hξ h)).trans (hξ.integral_eq_zero h)
  integral_mul h k := (integral_congr_ae ((coordNoise_ae hξ h).mul
    (coordNoise_ae hξ k))).trans (hξ.integral_mul h k)

private theorem measurable_mass_field (η : Mollifier) {d v a b : ℝ}
    (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l) (hξ : Measurable (Function.uncurry ξ)) :
    Measurable fun p : (Plane × Plane) × Ω => twoEndedMass η d v ξ a b p.1.1 p.1.2 p.2 := by
  let J := Icc (a + 1) (b - 1) ∩ Icc a b
  have hw : Measurable (fun p : Path × Ω => weight η d v ξ J p.1 p.2) :=
    Foundations.Measurability.measurable_weight (ξ := ξ) η hd hv hl hξ
      (measurableSet_Icc.inter measurableSet_Icc) ((Metric.isBounded_Icc _ _).subset inter_subset_left)
  have he (p : (Plane × Plane) × Ω) :
      twoEndedMass η d v ξ a b p.1.1 p.1.2 p.2 =
        ∫⁻ X, ENNReal.ofReal (weight η d v ξ J X p.2) ∂bridge a b p.1.1 p.1.2 := by
    rw [twoEndedMass, mass, Kernel.const_apply, lintegral_dirac]
  simp only [he]
  exact Foundations.Measurability.measurable_lintegral_bridge a b <|
    ENNReal.measurable_ofReal.comp (hw.comp (measurable_snd.prodMk measurable_fst.snd))

/-- The logarithm of the mass, jointly measurable even on arbitrary configurations. -/
public noncomputable def coordinateHeight (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞)
    (a b : ℝ) (x y : Plane) (c : NoiseSpace l → ℝ) : ℝ :=
  Real.log (twoEndedMass η d v (coordNoise l) a b x y c).toReal

public theorem measurable_coordinateHeight (η : Mollifier) {d v a b : ℝ}
    (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l) :
    Measurable fun p : (Plane × Plane) × (NoiseSpace l → ℝ) =>
      coordinateHeight η d v l a b p.1.1 p.1.2 p.2 := by
  have h := measurable_mass_field (ξ := coordNoise l) (a := a) (b := b) η hd hv hl
    (measurable_coordNoise l)
  exact Real.measurable_log.comp (ENNReal.measurable_toReal.comp h)

private theorem coordMass_apply (η : Mollifier) (d v a b : ℝ) (x y : Plane) (ω : Ω) :
    twoEndedMass η d v (coordNoise l) a b x y (noiseConfig ξ ω) =
      twoEndedMass η d v (fun h w => coordNoise l h (noiseConfig ξ w)) a b x y ω := by
  simp only [twoEndedMass, mass, Kernel.const_apply, lintegral_dirac]
  rfl

/-- The coordinate height agrees simultaneously with all endpoints of the original field. -/
public theorem ae_coordinateHeight (η : Mollifier) {d v a b : ℝ} (hd : 0 < d)
    (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hab : a + 2 ≤ b) (hξ : IsWhiteNoise l ξ P) :
    ∀ᵐ ω ∂P, ∀ x y, coordinateHeight η d v l a b x y (noiseConfig ξ ω) =
      twoEndedHeight η d v ξ a b x y ω := by
  let ζ : NoiseSpace l → Ω → ℝ := fun h ω => coordNoise l h (noiseConfig ξ ω)
  have hζ : IsWhiteNoise l ζ P := coordNoise_white hξ
  have he := ae_height_eq_of_supported (η := η) hd hv hdl hab hζ hξ
    (subset_univ _) (fun f _ => coordNoise_ae hξ f)
  have hm := (Foundations.twoEndedConvex η d v l hd hv hdl Ω P ζ hζ a b hab).1
  filter_upwards [he, hm] with ω he hm x y
  rw [coordinateHeight, coordMass_apply, show _ = twoEndedMass η d v ζ a b x y ω from rfl,
    hm x y, ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_exp, he x y]

/-- Join error evaluated on the measurable coordinate heights. -/
@[expose] public noncomputable def coordinateJoinError (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞)
    {k : ℕ} (r : Fin (k + 2) → ℝ) (x y : Plane) (c : NoiseSpace l → ℝ) : ℝ :=
  coordinateHeight η d v l (r 0) (r (Fin.last (k + 1))) x y c -
    Real.log (∫⁻ z : Fin k → Plane, ENNReal.ofReal (bridgeCutDensity r x y z) *
      ∏ j : Fin (k + 1), ENNReal.ofReal (Real.exp (coordinateHeight η d v l
        (r j.castSucc) (r j.succ) (cutPositions x y z j.castSucc)
        (cutPositions x y z j.succ) c))).toReal

private theorem measurable_cutPiece (η : Mollifier) {d v : ℝ} (hd : 0 < d) (hv : 0 ≤ v)
    (hl : 0 < l) {k : ℕ} (r : Fin (k + 2) → ℝ) (x y : Plane) (j : Fin (k + 1)) :
    Measurable (fun p : (NoiseSpace l → ℝ) × (Fin k → Plane) =>
      ENNReal.ofReal (Real.exp (coordinateHeight η d v l (r j.castSucc) (r j.succ)
        (cutPositions x y p.2 j.castSucc) (cutPositions x y p.2 j.succ) p.1))) := by
  let C := NoiseSpace l → ℝ
  let f (p : C × (Fin k → Plane)) : (Plane × Plane) × C :=
    ((cutPositions x y p.2 j.castSucc, cutPositions x y p.2 j.succ), p.1)
  have hf : Measurable f :=
    ((((KPZ.CutsProof.measurable_cutPositions x y j.castSucc).comp measurable_snd).prodMk
      ((KPZ.CutsProof.measurable_cutPositions x y j.succ).comp measurable_snd)).prodMk
        measurable_fst)
  let H (p : (Plane × Plane) × C) := coordinateHeight η d v l (r j.castSucc) (r j.succ)
    p.1.1 p.1.2 p.2
  have hH : Measurable H := measurable_coordinateHeight η hd hv hl
  change Measurable (ENNReal.ofReal ∘ Real.exp ∘ H ∘ f)
  exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (hH.comp hf))

private theorem measurable_cutIntegrand (η : Mollifier) {d v : ℝ} (hd : 0 < d)
    (hv : 0 ≤ v) (hl : 0 < l) {k : ℕ} (r : Fin (k + 2) → ℝ) (x y : Plane) :
    Measurable (fun p : (NoiseSpace l → ℝ) × (Fin k → Plane) =>
      ENNReal.ofReal (bridgeCutDensity r x y p.2) *
        ∏ j : Fin (k + 1), ENNReal.ofReal (Real.exp (coordinateHeight η d v l
          (r j.castSucc) (r j.succ) (cutPositions x y p.2 j.castSucc)
          (cutPositions x y p.2 j.succ) p.1))) := by
  let C := NoiseSpace l → ℝ
  let f (p : C × (Fin k → Plane)) := ENNReal.ofReal (bridgeCutDensity r x y p.2)
  let g (j : Fin (k + 1)) (p : C × (Fin k → Plane)) :=
    ENNReal.ofReal (Real.exp (coordinateHeight η d v l (r j.castSucc) (r j.succ)
      (cutPositions x y p.2 j.castSucc) (cutPositions x y p.2 j.succ) p.1))
  have hf : Measurable f :=
    ENNReal.measurable_ofReal.comp ((CutsProof.measurable_bridgeCutDensity r x y).comp
      measurable_snd)
  have hg (j : Fin (k + 1)) : Measurable (g j) := measurable_cutPiece η hd hv hl r x y j
  change Measurable (fun p => f p * ∏ j, g j p)
  exact hf.mul (Finset.measurable_prod _ fun j _ => hg j)

public theorem measurable_coordinateJoinError (η : Mollifier) {d v : ℝ}
    (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l)
    {k : ℕ} (r : Fin (k + 2) → ℝ) (x y : Plane) :
    Measurable (coordinateJoinError η d v l r x y) := by
  let C := NoiseSpace l → ℝ
  let f (c : C) := coordinateHeight η d v l (r 0) (r (Fin.last (k + 1))) x y c
  have hf : Measurable f := by
    let H (p : (Plane × Plane) × C) := coordinateHeight η d v l (r 0)
      (r (Fin.last (k + 1))) p.1.1 p.1.2 p.2
    have hH : Measurable H := measurable_coordinateHeight η hd hv hl
    change Measurable (H ∘ fun (c : C) => ((x, y), c))
    exact hH.comp (measurable_const.prodMk measurable_id)
  have hm := measurable_cutIntegrand η hd hv hl r x y
  unfold coordinateJoinError
  exact hf.sub (Real.measurable_log.comp (ENNReal.measurable_toReal.comp hm.lintegral_prod_right'))

private theorem all_duration_ge_two {k : ℕ} (r : Fin (k + 2) → ℝ)
    (hr : ∀ j : Fin (k + 1), r j.castSucc + 2 ≤ r j.succ) :
    r 0 + 2 ≤ r (Fin.last (k + 1)) := by
  have hm : Monotone r := (Fin.strictMono_iff_lt_succ.mpr fun j => by linarith [hr j]).monotone
  exact (hr 0).trans (hm (Fin.le_last _))

/-- The error used by the join inequality and by the exponential tail is the same observable. -/
public theorem ae_coordinateJoinError (η : Mollifier) {d v : ℝ} (hd : 0 < d) (hv : 0 ≤ v)
    (hdl : ENNReal.ofReal d ≤ l) (hξ : IsWhiteNoise l ξ P) {k : ℕ}
    (r : Fin (k + 2) → ℝ) (hr : ∀ j : Fin (k + 1), r j.castSucc + 2 ≤ r j.succ)
    (x y : Plane) :
    ∀ᵐ ω ∂P, coordinateJoinError η d v l r x y (noiseConfig ξ ω) =
      twoEndedHeight η d v ξ (r 0) (r (Fin.last (k + 1))) x y ω -
        Real.log (cutMass η d v ξ r x y ω).toReal := by
  have hp : ∀ᵐ ω ∂P, ∀ (j : Fin (k + 1)) (u w : Plane),
      coordinateHeight η d v l (r j.castSucc) (r j.succ) u w (noiseConfig ξ ω) =
        twoEndedHeight η d v ξ (r j.castSucc) (r j.succ) u w ω :=
    ae_all_iff.2 fun j => ae_coordinateHeight η hd hv hdl (hr j) hξ
  filter_upwards [hp, ae_coordinateHeight η hd hv hdl (all_duration_ge_two r hr) hξ]
    with ω hω hfull
  simp only [coordinateJoinError, cutMass, hω, hfull]

end KPZ.PrescribedEnds
