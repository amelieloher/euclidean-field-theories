module

public import KPZ.Proofs.Foundations.Flow.Value.Substitution
import KPZ.Proofs.Foundations.Flow.Adapted.JointTime
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Measurable
import KPZ.Proofs.Sec09a.LocalTest.EndpointDensities
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Measurability of the two drift integrands

The substitution at a positive time holds almost surely in the noise.
Joint measurability lifts this to the product of time and noise measures.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.Foundations.Value

variable {n : ℕ} {l : ℝ≥0∞}
variable {η : Mollifier} {d v : ℝ} {Ω : Type} [MeasurableSpace Ω]
variable {P : Measure Ω} {ξ : NoiseSpace l → Ω → ℝ}

public theorem measurable_massPath {μ : Measure Path} [SFinite μ]
    (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l) (hξ : IsWhiteNoise l ξ P) :
    Measurable (fun p : ℝ × Ω => massAt η d v ξ p.1 μ p.2) := by
  let f (p : (ℝ × Ω) × Path) : (ℝ × Path) × Ω := ((p.1.1,p.2),p.1.2)
  have hf : Measurable f := (measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd
  have hw := measurable_weight_endTime (η := η) hd hv hl hξ.measurable_uncurry 0
  exact ((hw.comp hf).stronglyMeasurable.integral_prod_right' (ν := μ)).measurable

private theorem measurable_pathEval {A : Type*} [MeasurableSpace A] {t : A → ℝ}
    (ht : Measurable t) : Measurable (fun p : A × Path => p.2 (t p.1)) := by
  have hh : Measurable (fun p : Path × ℝ => p.1 p.2) := continuous_eval.measurable
  exact hh.comp (f := fun p : A × Path => (p.2, t p.1))
    (measurable_snd.prodMk (ht.comp measurable_fst))

private theorem measurable_weightFamily {A : Type*} [MeasurableSpace A] {t : A → ℝ} {o : A → Ω}
    (ht : Measurable t) (ho : Measurable o) (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l)
    (hξ : IsWhiteNoise l ξ P) :
    Measurable (fun p : A × Path => weight η d v ξ (Icc 0 (t p.1)) p.2 (o p.1)) := by
  let f (p : A × Path) : (ℝ × Path) × Ω := ((t p.1, p.2), o p.1)
  have hf : Measurable f := ((ht.comp measurable_fst).prodMk measurable_snd).prodMk
    (ho.comp measurable_fst)
  exact (measurable_weight_endTime (η := η) hd hv hl hξ.measurable_uncurry 0).comp (f := f) hf

public theorem measurable_pairPath (μ : Measure Path) [SFinite μ]
    (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l) (hξ : IsWhiteNoise l ξ P)
    (hw : Measurable (torusPotential η d v l)) :
    Measurable (fun p : ℝ × Ω => pairAt η d v ξ p.1 μ μ p.2) := by
  let A := ℝ × Ω
  let L : (A × Path) × Path → A × Path := Prod.fst
  let R (p : (A × Path) × Path) : A × Path := (p.1.1,p.2)
  let W (p : A × Path) := weight η d v ξ (Icc 0 p.1.1) p.2 p.1.2
  let e (p : A × Path) := p.2 p.1.1
  have hL : Measurable L := measurable_fst
  have hR : Measurable R := measurable_fst.fst.prodMk measurable_snd
  have hW : Measurable W :=
    measurable_weightFamily (t := Prod.fst) (o := Prod.snd) measurable_fst measurable_snd hd hv hl hξ
  have he : Measurable e := measurable_pathEval (t := Prod.fst) measurable_fst
  have hf : Measurable (fun p : (A × Path) × Path =>
      torusPotential η d v l (e (L p) - e (R p)) * (W (L p) * W (R p))) :=
    (hw.comp ((he.comp hL).sub (he.comp hR))).mul ((hW.comp hL).mul (hW.comp hR))
  exact ((hf.stronglyMeasurable.integral_prod_right' (ν := μ)).integral_prod_right'
    (ν := μ)).measurable

private theorem measurable_testPath {A : Type*} [MeasurableSpace A]
    (Λ : Measure (Fin n → Path)) [SFinite Λ] {t : A → ℝ} {o : A → Ω}
    (ht : Measurable t) (ho : Measurable o) (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l)
    (hξ : IsWhiteNoise l ξ P) {F : A → (Fin n → Path) → ℝ}
    (hF : Measurable (Function.uncurry F)) :
    Measurable (fun a => testAt η d v ξ (t a) Λ (F a) (o a)) := by
  have hW : Measurable (fun p : A × Path => weight η d v ξ (Icc 0 (t p.1)) p.2 (o p.1)) :=
    measurable_weightFamily ht ho hd hv hl hξ
  have hWt : Measurable (fun p : A × (Fin n → Path) => ∏ i,
      weight η d v ξ (Icc 0 (t p.1)) (p.2 i) (o p.1)) :=
    Finset.measurable_prod _ fun i _ =>
      hW.comp (f := fun p : A × (Fin n → Path) => (p.1,p.2 i))
        (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
  exact ((hF.mul hWt).stronglyMeasurable.integral_prod_right' (ν := Λ)).measurable

private theorem measurable_crossPath (Λ : Measure (Fin n → Path)) [SFinite Λ]
    (μ : Measure Path) [SFinite μ] (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l)
    (hξ : IsWhiteNoise l ξ P) (hw : Measurable (torusPotential η d v l))
    {F : ℝ → (Fin n → Path) → ℝ} (hF : Measurable (Function.uncurry F)) :
    Measurable (fun p : ℝ × Ω => crossAt η d v ξ p.1 Λ μ (F p.1) p.2) := by
  let A := (ℝ × Ω) × Path
  let t (a : A) := a.1.1
  let o (a : A) := a.1.2
  let e (p : A × (Fin n → Path)) := (evalPositions (t p.1) p.2, p.1.2 (t p.1))
  have he₁ : Measurable (fun p : A × (Fin n → Path) => evalPositions (t p.1) p.2) :=
    measurable_evalPositions_joint.comp (f := fun p : A × (Fin n → Path) => (t p.1,p.2))
      (measurable_fst.fst.fst.prodMk measurable_snd)
  have he₂ : Measurable (fun a : A => a.2 (t a)) :=
    measurable_pathEval (t := Prod.fst) measurable_fst
  have he : Measurable e := he₁.prodMk (he₂.comp measurable_fst)
  let f (a : A) (X : Fin n → Path) := externalPairs (torusPotential η d v l) (a.2 (t a))
    (evalPositions (t a) X) * F (t a) X
  have hf : Measurable (Function.uncurry f) :=
    ((measurable_externalPairs hw).comp he).mul (hF.comp
      (f := fun p : A × (Fin n → Path) => (t p.1,p.2))
      (measurable_fst.fst.fst.prodMk measurable_snd))
  have hW := measurable_weightFamily (η := η) (t := Prod.fst) (o := Prod.snd)
    measurable_fst measurable_snd hd hv hl hξ
  have h := measurable_testPath (η := η) Λ (t := t) (o := o) measurable_fst.fst measurable_fst.snd
    hd hv hl hξ hf
  exact ((h.mul hW).stronglyMeasurable.integral_prod_right' (ν := μ)).measurable

public theorem measurable_pathDrift (μ : Measure Path) [IsFiniteMeasure μ]
    (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l) (hξ : IsWhiteNoise l ξ P)
    (hw : Measurable (torusPotential η d v l)) {G : ℝ → ℝ} (hG : Measurable G) (θ : ℝ)
    {F B : ℝ → (Fin n → Path) → ℝ} (hF : Measurable (Function.uncurry F))
    (hB : Measurable (Function.uncurry B)) :
    Measurable (fun p : ℝ × Ω => pathDrift η d v ξ μ G θ (F p.1) (B p.1) p.1 p.2) := by
  let Λ := Measure.pi fun _ : Fin n => μ
  let Φ := normalizedTest n G
  let M (p : ℝ × Ω) : Fin 1 → ℝ := fun _ => massAt η d v ξ p.1 μ p.2
  have hM : Measurable M := Measurable.of_eval fun _ =>
    measurable_massPath (η := η) (μ := μ) hd hv hl hξ
  have hp := measurable_pairPath μ hd hv hl hξ hw
  have hΦ : Measurable Φ := by
    have hlog : Measurable (fun m : Fin 1 → ℝ => logMass m 0) :=
      Real.measurable_log.comp (measurable_pi_apply 0)
    exact (hG.comp hlog).mul ((hlog.const_mul (-(n : ℝ))).exp)
  have hD₁ := (measurable_fderiv_apply_const ℝ Φ (Pi.single 0 1)).comp hM
  have hD₂ : Measurable (fun p : ℝ × Ω => iteratedFDeriv ℝ 2 Φ (M p) ![Pi.single 0 1, Pi.single 0 1]) := by
    simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact (ContinuousLinearMap.measurable_apply (Pi.single 0 1)).comp
      ((measurable_fderiv_apply_const ℝ (fderiv ℝ Φ) (Pi.single 0 1)).comp hM)
  have hx := measurable_crossPath Λ μ hd hv hl hξ hw hF
  have htest (F' : ℝ → (Fin n → Path) → ℝ) (hF' : Measurable (Function.uncurry F')) :
      Measurable (fun p : ℝ × Ω => testAt η d v ξ p.1 Λ (F' p.1) p.2) :=
    measurable_testPath Λ (t := Prod.fst) (o := Prod.snd) measurable_fst measurable_snd hd hv hl hξ
      (F := fun p => F' p.1) (hF'.comp (measurable_fst.fst.prodMk measurable_snd))
  have hA := htest F hF
  have hS : Measurable (Function.uncurry (fun t => sourceInsertion η d v l (F t) (B t) t)) :=
    hB.neg.add (((measurable_internalPairs hw).comp measurable_evalPositions_joint).mul hF)
  exact ((((hΦ.comp hM).mul (htest _ hS)).add (hD₁.mul hx)).add
    (((hD₂.mul hp).div_const 2).mul hA)).sub
      (((hp.const_mul θ).div ((measurable_pi_apply 0).comp hM |>.pow_const (2 : ℕ))).mul
        ((hΦ.comp hM).mul hA))

private noncomputable def heatTilt {A : Type*} (s : A → ℝ) (H : A → Height) (x : Plane) (p : A × Plane) : ℝ≥0∞ :=
  ENNReal.ofReal (heatKernel (s p.1) (x - p.2) *
    Real.exp (H p.1 p.2 - smoothedHeight (s p.1) (H p.1) x))

private theorem measurable_heatTilt {A : Type*} [MeasurableSpace A] {s : A → ℝ} {H : A → Height}
    (hs : Measurable s) (hH : Measurable H) (x : Plane) : Measurable (heatTilt s H x) := by
  have he : Measurable (fun p : A × Plane => H p.1 p.2) :=
    continuous_eval.measurable.comp (f := fun p : A × Plane => (H p.1,p.2))
      ((hH.comp measurable_fst).prodMk measurable_snd)
  have hF : Measurable (fun a => smoothedHeight (s a) (H a) x) :=
    maximiserMeasurable.1.comp ((hs.prodMk hH).prodMk measurable_const)
  have hK : Measurable (fun p : A × Plane => heatKernel (s p.1) (x - p.2)) := by
    unfold heatKernel
    fun_prop
  exact (hK.mul ((he.sub (hF.comp measurable_fst)).exp)).ennreal_ofReal

public theorem measurable_maximiserIntegral {A : Type*} [MeasurableSpace A]
    {s : A → ℝ} {H : A → Height} (hs : Measurable s) (hH : Measurable H) (x : Plane)
    {f : A × (Fin n → Plane) → ℝ} (hf : Measurable f) :
    Measurable (fun a => ∫ X, f (a,X) ∂Measure.pi (fun _ : Fin n => maximiser (s a) (H a) x)) := by
  let D (p : A × (Fin n → Plane)) := ∏ i, heatTilt s H x (p.1,p.2 i)
  have hD : Measurable D := Finset.measurable_prod _ fun i _ =>
    (measurable_heatTilt hs hH x).comp (f := fun p : A × (Fin n → Plane) => (p.1,p.2 i))
      (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
  have hre (a : A) :
      ∫ X, f (a,X) ∂Measure.pi (fun _ : Fin n => maximiser (s a) (H a) x) =
        ∫ X, (D (a,X)).toReal * f (a,X) := by
    have hm : Measure.pi (fun _ : Fin n => maximiser (s a) (H a) x) =
        (volume : Measure (Fin n → Plane)).withDensity (fun X => D (a,X)) := by
      rw [volume_pi]
      exact LocalTest.pi_withDensity _ _ (fun _ =>
        (measurable_heatTilt hs hH x).comp measurable_prodMk_left)
    rw [hm, integral_withDensity_eq_integral_toReal_smul (f := fun X => D (a,X))
      (hD.comp measurable_prodMk_left)
      (ae_of_all _ fun _ => (ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top).lt_top)]
    rfl
  simp_rw [hre]
  exact ((hD.ennreal_toReal.mul hf).stronglyMeasurable.integral_prod_right'
    (ν := (volume : Measure (Fin n → Plane)))).measurable

private theorem measurable_maximiserConvolution {A : Type*} [MeasurableSpace A]
    {s : A → ℝ} {H : A → Height} (hs : Measurable s) (hH : Measurable H)
    {w : Plane → ℝ} (hw : Measurable w) (x : Plane) :
    Measurable (fun p : A × Plane => ∫ z, w (p.2 - z) ∂maximiser (s p.1) (H p.1) x) := by
  have hm := measurable_heatTilt hs hH x
  have hre (p : A × Plane) :
      ∫ z, w (p.2 - z) ∂maximiser (s p.1) (H p.1) x =
        ∫ z, (heatTilt s H x (p.1,z)).toReal * w (p.2 - z) := by
    change (∫ z, w (p.2 - z) ∂volume.withDensity (fun z => heatTilt s H x (p.1,z))) = _
    rw [integral_withDensity_eq_integral_toReal_smul (f := fun z => heatTilt s H x (p.1,z))
      (hm.comp measurable_prodMk_left) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    rfl
  simp_rw [hre]
  have h : Measurable (fun p : (A × Plane) × Plane =>
      (heatTilt s H x (p.1.1,p.2)).toReal * w (p.1.2 - p.2)) :=
    (hm.ennreal_toReal.comp (measurable_fst.fst.prodMk measurable_snd)).mul
      (hw.comp (measurable_fst.snd.sub measurable_snd))
  exact (h.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure Plane))).measurable

public theorem measurable_valueDriftIntegrand {A : Type*} [MeasurableSpace A]
    {s : A → ℝ} {H : A → Height} {Y : A → ℝ} {e : A → ℝ}
    (hs : Measurable s) (hH : Measurable H) (hY : Measurable Y) (he : Measurable e)
    (hE : ∀ a, e a = pairing η d v l (maximiser (s a) (H a) 0) (maximiser (s a) (H a) 0))
    (hw : Measurable (torusPotential η d v l)) {G : ℝ → ℝ}
    (hG : Measurable G) (θ : ℝ) {g b : A → (Fin n → Plane) → ℝ}
    (hg : Measurable (Function.uncurry g)) (hb : Measurable (Function.uncurry b)) :
    Measurable (fun p : A × (Fin n → Plane) =>
      valueDriftIntegrand η d v l (maximiser (s p.1) (H p.1) 0) G θ (Y p.1) (g p.1) (b p.1) p.2) := by
  have h₀ : Measurable (fun p : A × (Fin n → Plane) => G (Y p.1)) := hG.comp (hY.comp measurable_fst)
  have h₁ : Measurable (fun p : A × (Fin n → Plane) => deriv G (Y p.1)) :=
    (measurable_deriv G).comp (hY.comp measurable_fst)
  have h₂ : Measurable (fun p : A × (Fin n → Plane) => iteratedDeriv 2 G (Y p.1)) := by
    change Measurable (fun p : A × (Fin n → Plane) => iteratedDeriv (1 + 1) G (Y p.1))
    simp only [iteratedDeriv_succ]
    exact (measurable_deriv (deriv G)).comp (hY.comp measurable_fst)
  have hConv : Measurable (fun p : A × (Fin n → Plane) =>
      ∑ i, ∫ z, torusPotential η d v l (p.2 i - z) ∂maximiser (s p.1) (H p.1) 0) := by
    apply Finset.measurable_sum
    intro i _
    exact (measurable_maximiserConvolution hs hH hw 0).comp
      (f := fun p : A × (Fin n → Plane) => (p.1,p.2 i))
      (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
  have hV : Measurable (fun p : A × (Fin n → Plane) => internalPairs (torusPotential η d v l) p.2) :=
    (measurable_internalPairs hw).comp measurable_snd
  have he' : Measurable (fun p : A × (Fin n → Plane) => e p.1) := he.comp measurable_fst
  simp only [valueDriftIntegrand, ← hE]
  exact (((h₀.mul (hb.neg.add (hV.mul hg))).add
    (((h₁.sub (h₀.const_mul (n : ℝ))).mul hConv).mul hg)).add
    (((((h₂.sub (h₁.const_mul (2 * n + 1))).add (h₀.const_mul (n * (n + 1)))).div_const 2).mul
      he').mul hg)).sub (((he'.const_mul θ).mul h₀).mul hg)

end KPZ.Foundations.Value
