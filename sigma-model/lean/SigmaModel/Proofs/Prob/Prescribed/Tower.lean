module

public import SigmaModel.Proofs.Prob.Prescribed.Basic
public import SigmaModel.Proofs.Prob.Kernels.NormalizeKernel
public import SigmaModel.Proofs.Bg.Laws.Tower.Resampling

/-! Proof of ProbPrescribedTower, P2:L5778–5785 and L5933.
The product split realizes the finer prescription as Gibbs resampling. -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.Prescribed

variable {I : Type*} [Fintype I] [DecidableEq I] {X : I → Type*}
  [∀ i, MeasurableSpace (X i)]

private abbrev Inside (t : Finset I) (X : I → Type*) := ∀ i : {i // i ∈ t}, X i
private abbrev Outside (t : Finset I) (X : I → Type*) := ∀ i : {i // i ∉ t}, X i

private def split (t : Finset I) :
    Inside t X × Outside t X ≃ᵐ (∀ i, X i) :=
  (MeasurableEquiv.piEquivPiSubtypeProd X (· ∈ t)).symm

omit [Fintype I] in
private theorem patch_split {s t : Finset I} (hst : s ⊆ t) (x : ∀ i, X i)
    (a c : Inside t X) (b d : Outside t X) :
    probPatch t (probPatch s x (split t (a, b))) (split t (c, d)) =
      probPatch s x (split t (a, d)) := by
  funext i
  by_cases hs : i ∈ s
  · simp [probPatch, hs, hst hs]
  · by_cases ht : i ∈ t
    · simp [probPatch, hs, ht, split, MeasurableEquiv.piEquivPiSubtypeProd,
        Equiv.piEquivPiSubtypeProd]
    · simp [probPatch, hs, ht, split, MeasurableEquiv.piEquivPiSubtypeProd,
        Equiv.piEquivPiSubtypeProd]

variable (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]

private theorem split_measure (t : Finset I) :
    MeasurePreserving (split (X := X) t)
      ((Measure.pi fun i : {i // i ∈ t} => μ i).prod
        (Measure.pi fun i : {i // i ∉ t} => μ i)) (Measure.pi μ) := by
  have h := (measurePreserving_piEquivPiSubtypeProd μ (· ∈ t)).symm
    (MeasurableEquiv.piEquivPiSubtypeProd X (· ∈ t))
  have hi : Subtype.fintype (fun i => i ∈ t) = Finset.Subtype.fintype t :=
    Subsingleton.elim _ _
  rw [hi] at h
  exact h

private theorem lintegral_patch_split {s t : Finset I} (hst : s ⊆ t)
    (x : ∀ i, X i) (a : Inside t X) (b : Outside t X)
    {F : (∀ i, X i) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ z, F (probPatch t (probPatch s x (split t (a, b))) z) ∂Measure.pi μ) =
      ∫⁻ d, F (probPatch s x (split t (a, d))) ∂Measure.pi (fun i : {i // i ∉ t} => μ i) := by
  let G := fun z => F (probPatch t (probPatch s x (split t (a, b))) z)
  have hG : Measurable G := hF.comp (measurable_patch_right _ _)
  have he := split_measure μ t
  rw [← he.lintegral_comp hG]
  have hcomp : Measurable (fun p => G (split t p)) := hG.comp he.measurable
  rw [lintegral_prod _ hcomp.aemeasurable]
  simp only [G, patch_split hst, lintegral_const, measure_univ, mul_one]

private theorem fibre_update {s t : Finset I} (hst : s ⊆ t)
    (x : ∀ i, X i) (w : (∀ i, X i) → ℝ≥0∞) (hw : Measurable w)
    (a : Inside t X) (b : Outside t X) :
    probPrescribedLaw μ w t (probPatch s x (split t (a, b))) =
      (normalize ((Measure.pi fun i : {i // i ∉ t} => μ i).withDensity
        (fun d => w (probPatch s x (split t (a, d)))))).map
        (fun d => probPatch s x (split t (a, d))) := by
  let fill := fun d : Outside t X => probPatch s x (split t (a, d))
  have hfill : Measurable fill :=
    (measurable_patch_right s x).comp
      ((split t).measurable.comp (measurable_const.prodMk measurable_id))
  ext E hE
  let F := E.indicator (1 : (∀ i, X i) → ℝ≥0∞)
  have hF : Measurable F := measurable_const.indicator hE
  rw [← lintegral_indicator_one hE, ← lintegral_indicator_one hE]
  change (∫⁻ z, F z ∂probPrescribedLaw μ w t (probPatch s x (split t (a, b)))) =
    ∫⁻ z, F z ∂(normalize ((Measure.pi fun i : {i // i ∉ t} => μ i).withDensity
      (fun d => w (fill d)))).map fill
  rw [lintegral_law μ w hw t _ hF, lintegral_patch_split μ hst x a b hw,
    lintegral_patch_split μ hst x a b (F := fun z => w z * F z) (hw.mul hF),
    lintegral_map hF hfill, normalize, lintegral_smul_measure, smul_eq_mul,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_withDensity_eq_lintegral_mul _
      (f := fun d => w (fill d)) (g := fun d => F (fill d))
      (hw.comp hfill) (hF.comp hfill)]
  simp only [Pi.mul_apply, fill]

end SigmaModel.Prescribed

namespace SigmaModel

open Prescribed

theorem ProbPrescribedTower.proof : ProbPrescribedTower.Stmt := by
  classical
  intro I _ _ X _ μ _ w lo hi hlo hhi hw hb s t hst x U _ hU
  let A := Inside t X
  let B := Outside t X
  let P : Measure A := Measure.pi fun i => μ i
  let N : Measure B := Measure.pi fun i => μ i
  have : IsProbabilityMeasure P := by dsimp [P, A]; infer_instance
  have : IsProbabilityMeasure N := by dsimp [N, B]; infer_instance
  let e := split (X := X) t
  let fill : A × B → (∀ i, X i) := probPatch s x ∘ e
  have hfill : Measurable fill := (measurable_patch_right s x).comp e.measurable
  let f (p : A × B) := w (fill p)
  have hf : Measurable f := hw.comp hfill
  have hm (a : A) : (N.withDensity fun b => f (a, b)) Set.univ ≠ 0 ∧
      (N.withDensity fun b => f (a, b)) Set.univ ≠ ∞ :=
    withDensity_mass_regular N _ lo hi hlo hhi (fun b => hb (fill (a, b)))
  obtain ⟨K, hK, hKe⟩ := ProbNormalizeKernel.proof A B N
    (fun a b => f (a, b)) hf (fun a => (hm a).1) (fun a => (hm a).2)
  have hrow (a : A) (b : B) : U (fill (a, b)) =
      (K a).map (fun d => fill (a, d)) := by
    rw [hU, hKe]
    exact fibre_update μ hst x w hw a b
  have hres := Bg.LawTower.resample_density P N hf
    (g := fun _ => 1) measurable_const hfill K hKe U hrow
  dsimp only at hres
  simp only [one_mul] at hres
  have hlaw : normalize (((P.prod N).withDensity f).map fill) =
      probPrescribedLaw μ w s x := by
    have he : MeasurePreserving e (P.prod N) (Measure.pi μ) := split_measure μ t
    have hm := Bg.LawTower.map_withDensity_comp he (hw.comp (measurable_patch_right s x))
    rw [show f = (w ∘ probPatch s x) ∘ e from rfl,
      show fill = probPatch s x ∘ e from rfl,
      ← Measure.map_map (measurable_patch_right s x) e.measurable, hm,
      ← Bg.LawTower.normalize_map _ (measurable_patch_right s x)]
    simp only [probPrescribedLaw, Function.comp_def]
  rwa [hlaw] at hres

end SigmaModel
