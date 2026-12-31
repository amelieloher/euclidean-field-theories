module

public import SigmaModel.Statements.FormCalc.TwoLabels
public import SigmaModel.Statements.Screen.Inverse
public import SigmaModel.Proofs.Bg.Forms.Classes.FieldClass
public import SigmaModel.Proofs.Bg.Laws.Tower.Fubini
public import SigmaModel.Proofs.Bg.Laws.Tower.Tower
import Mathlib.Tactic.Positivity

/-!
# Pairings under conditional resampling
The conditional inner products at L5924–L5933 for `ScreenSeparatedDual.Stmt`.
-/

public section

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace SigmaModel.ScreenSeparatedDual

open Bg FormCalc

noncomputable section

variable {n t w d : ℕ}

private theorem continuous_arr_of_components {S : Type*} [TopologicalSpace S]
    {ι : Type} [Fintype ι] {W : S → Idx ι n d → ℂ}
    (hW : ∀ I, Continuous fun q => W q I) : Continuous fun q => arr (W q) := by
  apply (PiLp.continuous_toLp 2 _).comp
  exact continuous_pi fun I => continuous_const.mul (hW I)

theorem boxClass {β : ℝ} (Q : Finset (Site t w)) (η : Config (Site t w) n)
    (V : Config (Site t w) n → Idx (Site t w) n d → ℂ)
    (hV : ∀ I, Continuous fun q => V q I)
    (hf : ∀ q, arr (boxArr Q V η q) ∈ fibre ℂ q d) :
    IsClass (boxCls β Q V η) (boxArr Q V η) := by
  have hc : Continuous fun q => arr (boxArr Q V η q) :=
    continuous_arr_of_components fun I => (hV _).comp (continuous_glue Q η)
  exact (FieldClass.proof ℂ Q n d (condLaw β Q η)).1 _ (hc.memLp_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)) (Filter.Eventually.of_forall hf)

private theorem restrict_fibre {X Y : Finset (Site t w)} (hYX : Y ⊆ X)
    (q : Config X n) (W : Idx X n d → ℂ) (hW : arr W ∈ fibre ℂ q d) :
    arr (fun I : Idx Y n d => W fun k => (⟨(I k).1, hYX (I k).1.property⟩, (I k).2)) ∈
      fibre ℂ (fun y : Y => q ⟨y, hYX y.property⟩) d := by
  classical
  let e (y : Y × Fin n) : X × Fin n := (⟨y.1, hYX y.1.property⟩, y.2)
  change arr (fun I : Idx Y n d => W (e ∘ I)) ∈ _
  obtain ⟨ha, ht⟩ := hW
  constructor
  · intro I k l hkl
    exact ha (e ∘ I) k l hkl
  · intro I k y
    have h := ht (e ∘ I) k ⟨y, hYX y.property⟩
    rw [← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    have he : e ∘ Function.update I k (y, i) = Function.update (e ∘ I) k (e (y, i)) := by
      funext l
      by_cases hl : l = k <;> simp [hl, Function.comp_def]
    simp only [arr, WithLp.ofLp_toLp, he, e]

private def embedLabels {A B : Finset (Site t w)} (hAB : A ⊆ B)
    (I : Idx A n d) : Idx B n d :=
  fun k => (⟨(I k).1, hAB (I k).1.property⟩, (I k).2)

private def fullLabels (A : Finset (Site t w)) (I : Idx A n d) : Idx (Site t w) n d :=
  fun k => ((I k).1, (I k).2)

private theorem embedLabels_injective {A B : Finset (Site t w)} (hAB : A ⊆ B) :
    Function.Injective (embedLabels (n := n) (d := d) hAB) := by
  intro I J h
  funext k
  have hk := congrFun h k
  exact Prod.ext (Subtype.ext (congrArg (fun u : B × Fin n => u.1.val) hk))
    (congrArg (Prod.snd : B × Fin n → Fin n) hk)

private theorem sum_supported {A B : Finset (Site t w)} (hAB : A ⊆ B)
    {E : Type*} [AddCommMonoid E] (f : Idx B n d → E)
    (hf : ∀ I, (∃ k, (I k).1.val ∉ A) → f I = 0) :
    ∑ I, f I = ∑ J, f (embedLabels hAB J) := by
  classical
  let e : Idx A n d ↪ Idx B n d := ⟨embedLabels hAB, embedLabels_injective hAB⟩
  change ∑ I, f I = ∑ J, f (e J)
  rw [← Finset.sum_map Finset.univ e f]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro I _ hI
  apply hf
  by_contra! hh
  exact hI (Finset.mem_map.mpr ⟨fun k => (⟨(I k).1, hh k⟩, (I k).2),
    Finset.mem_univ _, rfl⟩)

private theorem restrict_glue {A B : Finset (Site t w)} (hAB : A ⊆ B)
    (q : Config B n) (η : Config (Site t w) n) (x : A) :
    A.restrict (glue B q η) x = q ⟨x, hAB x.property⟩ :=
  glue_of_mem q η (hAB x.property)

private def localTest {X Y : Finset (Site t w)} (hYX : Y ⊆ X)
    (W : Config X n → Idx X n d → ℂ) (q : Config (Site t w) n)
    (I : Idx (Site t w) n d) : ℂ := by
  classical
  exact if h : ∀ k, (I k).1 ∈ Y then W (X.restrict q)
    (fun k => (⟨(I k).1, hYX (h k)⟩, (I k).2)) else 0

/-- Use a measurable representative of the cutoff form with its prescribed support. -/
private theorem represent_cutoff {β : ℝ} {X Y : Finset (Site t w)} (hYX : Y ⊆ X)
    (η : Config (Site t w) n) (χ : (Fin d → Site t w) → ℝ)
    (hχ : ∀ l, (∃ k, l k ∉ Y) → χ l = 0)
    (P Z : FormSp ℂ (condLaw β X η) d)
    (hZ : IsLabelMul (fun l => χ (Subtype.val ∘ l)) P Z) :
    ∃ U : Config (Site t w) n → Idx (Site t w) n d → ℂ, Measurable U ∧
      (∀ q I, (∃ k, (I k).1 ∉ Y) → U q I = 0) ∧
      MemLp (fun q => arr (boxArr X U η q)) 2 (condLaw β X η) ∧
      IsClass Z (boxArr X U η) ∧
      ∀ η' q, arr (boxArr Y U η' q) ∈ fibre ℂ q d := by
  classical
  obtain ⟨W, hW, hWf, hWc⟩ := (FieldClass.proof ℂ X n d (condLaw β X η)).2.2 Z
  let U := localTest hYX W
  have hU : IsClass Z (boxArr X U η) := by
    filter_upwards [hWc, hZ] with q hq hz
    apply PiLp.ext
    intro I
    by_cases hi : ∀ k, (I k).1.val ∈ Y
    · have he : boxArr X U η q I = W q I := by
        have hq' : X.restrict (glue X q η) = q := funext (restrict_glue (fun _ h => h) q η)
        simp only [boxArr, U, localTest, dite_eq_left hi, hq']
      change Z.val q I = _
      rw [show Z.val q = arr (W q) from hq]
      simp only [arr, WithLp.ofLp_toLp, he]
    · have hn : ∃ k, (I k).1.val ∉ Y := by simpa only [not_forall] using hi
      have he : boxArr X U η q I = 0 := dite_eq_right hi
      change Z.val q I = _
      rw [hz I, hχ (Subtype.val ∘ labels I) hn]
      simp [arr, he]
  refine ⟨U, ?_, ?_, (memLp_congr_ae hU).mp (Lp.memLp Z.val), hU, ?_⟩
  · refine Measurable.of_eval fun I => ?_
    by_cases h : ∀ k, (I k).1 ∈ Y
    · have hX : Continuous (X.restrict : Config (Site t w) n → Config X n) :=
        continuous_pi fun x => continuous_apply x.val
      simp only [U, localTest, dite_eq_left h]
      exact ((measurable_pi_apply _).comp hW).comp hX.measurable
    · simp [U, localTest, h]
  · rintro q I ⟨k, hk⟩
    exact dite_eq_right (fun h => hk (h k))
  · intro η' q
    have he : boxArr Y U η' q =
        fun I => W (X.restrict (glue Y q η')) (embedLabels hYX I) := by
      funext I
      have hi : ∀ k, (I k).1.val ∈ Y := fun k => (I k).1.property
      simp only [boxArr, U, localTest, dite_eq_left hi]
      rfl
    rw [he]
    have hq : (fun y : Y => X.restrict (glue Y q η') ⟨y, hYX y.property⟩) = q :=
      funext fun y => glue_of_mem q η' y.property
    have hf := restrict_fibre hYX (X.restrict (glue Y q η')) _ (hWf _)
    rwa [hq] at hf

private def fieldArray (A : Finset (Site t w))
    (U : Config (Site t w) n → Idx (Site t w) n d → ℂ) (q : Config (Site t w) n) :
    Arr ℂ A n d := arr fun I => U q (fullLabels A I)

private theorem measurable_fieldArray (A : Finset (Site t w))
    {U : Config (Site t w) n → Idx (Site t w) n d → ℂ} (hU : Measurable U) :
    Measurable (fieldArray A U) :=
  (PiLp.continuous_toLp 2 _).measurable.comp
    (Measurable.of_eval fun I => measurable_const.mul
      ((measurable_pi_apply (fullLabels A I)).comp hU))

private theorem fieldArray_sq_le {X Y : Finset (Site t w)} (hYX : Y ⊆ X)
    (U : Config (Site t w) n → Idx (Site t w) n d → ℂ) (q : Config (Site t w) n) :
    ‖fieldArray Y U q‖ ^ 2 ≤ ‖fieldArray X U q‖ ^ 2 := by
  classical
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  let e : Idx Y n d ↪ Idx X n d := ⟨embedLabels hYX, embedLabels_injective hYX⟩
  change (∑ J : Idx Y n d, ‖fieldArray X U q (e J)‖ ^ 2) ≤ _
  rw [← Finset.sum_map Finset.univ e (fun I => ‖fieldArray X U q I‖ ^ 2)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)

private def fieldPair (A : Finset (Site t w))
    (V U : Config (Site t w) n → Idx (Site t w) n d → ℂ) (q : Config (Site t w) n) : ℂ :=
  ∑ I : Idx A n d, starRingEnd ℂ (V q (fullLabels A I)) * U q (fullLabels A I)

private theorem fieldPair_restrict {X Y : Finset (Site t w)} (hYX : Y ⊆ X)
    (V U : Config (Site t w) n → Idx (Site t w) n d → ℂ)
    (hsupp : ∀ q I, (∃ k, (I k).1 ∉ Y) → U q I = 0) :
    fieldPair X V U = fieldPair Y V U := by
  funext q
  exact sum_supported hYX _ (fun I h => by
    change _ * U q (fullLabels X I) = 0
    rw [hsupp _ _ h, mul_zero])

private theorem integrable_update {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] {β : ℝ}
    {X : Finset (Site t w)} {η : Config (Site t w) n} {f : Config (Site t w) n → E}
    (hf : Measurable f) [SecondCountableTopology E]
    (hi : Integrable (fun q => f (glue X q η)) (condLaw β X η)) :
    Integrable f (condUpdate β X η) :=
  (integrable_map_measure hf.aestronglyMeasurable
    (continuous_glue X η).measurable.aemeasurable).2 hi

private theorem memLp_restrict_ae {β : ℝ} (hn : 0 < n) {X Y : Finset (Site t w)} (hYX : Y ⊆ X)
    (η : Config (Site t w) n) (U : Config (Site t w) n → Idx (Site t w) n d → ℂ)
    (hU : Measurable U) (hm : MemLp (fun q => arr (boxArr X U η q)) 2 (condLaw β X η)) :
    ∀ᵐ ξ ∂condUpdate β X η, MemLp (fun q => arr (boxArr Y U ξ q)) 2 (condLaw β Y ξ) := by
  let ν := condUpdate β X η
  have : IsProbabilityMeasure (condLaw β X η) := isProbabilityMeasure_condLaw hn β X η
  have : IsProbabilityMeasure ν := by
    change IsProbabilityMeasure ((condLaw β X η).map (fun q => glue X q η))
    infer_instance
  have hsqX : Integrable (fun s => ‖fieldArray X U s‖ ^ 2) ν :=
    integrable_update ((measurable_fieldArray X hU).norm.pow_const 2)
      ((memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm)
  have hsqY : Integrable (fun s => ‖fieldArray Y U s‖ ^ 2) ν := by
    refine hsqX.mono' ((measurable_fieldArray Y hU).norm.pow_const 2).aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun q => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact fieldArray_sq_le hYX U q
  have hcond := CondLawFubini.proof n t w hn β ν Y (CondTower.proof n t w hn β Y X hYX η).1
    ℝ _ hsqY
  filter_upwards [hcond.1] with ξ hξ
  apply (memLp_two_iff_integrable_sq_norm ?_).2 hξ
  exact ((measurable_fieldArray Y hU).comp
    (continuous_glue Y ξ).measurable).aestronglyMeasurable

/-- The pairing on a box is the average of the pairings on the support of a localized test. -/
private theorem pair_restrict {β : ℝ} (hn : 0 < n) {X Y : Finset (Site t w)} (hYX : Y ⊆ X)
    (η : Config (Site t w) n) (V U : Config (Site t w) n → Idx (Site t w) n d → ℂ)
    (hV : Measurable V) (hU : Measurable U)
    (hsupp : ∀ q I, (∃ k, (I k).1 ∉ Y) → U q I = 0)
    (hVX : IsClass (boxCls β X V η) (boxArr X V η))
    (hVY : ∀ ξ, IsClass (boxCls β Y V ξ) (boxArr Y V ξ))
    (hUY : ∀ ξ q, arr (boxArr Y U ξ q) ∈ fibre ℂ q d)
    (hUX : IsClass (boxCls β X U η) (boxArr X U η))
    (hm : MemLp (fun q => arr (boxArr X U η q)) 2 (condLaw β X η)) :
    let f := fun q => ⟪boxCls β Y V (glue X q η), boxCls β Y U (glue X q η)⟫_ℂ
    Integrable f (condLaw β X η) ∧
      ⟪boxCls β X V η, boxCls β X U η⟫_ℂ = ∫ q, f q ∂condLaw β X η := by
  dsimp only
  let ν := condUpdate β X η
  have : IsProbabilityMeasure (condLaw β X η) := isProbabilityMeasure_condLaw hn β X η
  have : IsProbabilityMeasure ν := by
    change IsProbabilityMeasure ((condLaw β X η).map (fun q => glue X q η))
    infer_instance
  let c : ℂ := ((d.factorial : ℝ)⁻¹ : ℝ)
  let g (ξ : Config (Site t w) n) := ⟪boxCls β Y V ξ, boxCls β Y U ξ⟫_ℂ
  have hpair := (FieldClass.proof ℂ X n d (condLaw β X η)).2.1 _ _ _ _ hVX hUX
  change Integrable (fun q => fieldPair X V U (glue X q η)) (condLaw β X η) ∧
    _ = c * ∫ q, fieldPair X V U (glue X q η) ∂condLaw β X η at hpair
  rw [fieldPair_restrict hYX V U hsupp] at hpair
  have hfm : Measurable (fieldPair Y V U) := by
    refine Finset.measurable_sum _ fun I _ => ?_
    exact (Complex.continuous_conj.measurable.comp ((measurable_pi_apply _).comp hV)).mul
      ((measurable_pi_apply _).comp hU)
  have hf := integrable_update hfm hpair.1
  have hFub := CondLawFubini.proof n t w hn β ν Y (CondTower.proof n t w hn β Y X hYX η).1
    ℂ _ hf
  have hgp : g =ᵐ[ν] fun ξ => c * ∫ q, fieldPair Y V U (glue Y q ξ) ∂condLaw β Y ξ := by
    filter_upwards [memLp_restrict_ae hn hYX η U hU hm] with ξ hξ
    have hUc : IsClass (boxCls β Y U ξ) (boxArr Y U ξ) :=
      (FieldClass.proof ℂ Y n d (condLaw β Y ξ)).1 _ hξ (Filter.Eventually.of_forall (hUY ξ))
    exact ((FieldClass.proof ℂ Y n d (condLaw β Y ξ)).2.1 _ _ _ _ (hVY ξ) hUc).2
  have hg : Integrable g ν := (hFub.2.1.const_mul c).congr hgp.symm
  have hglue : AEMeasurable (fun q => glue X q η) (condLaw β X η) :=
    (continuous_glue X η).measurable.aemeasurable
  refine ⟨(integrable_map_measure hg.aestronglyMeasurable hglue).mp hg, ?_⟩
  change _ = ∫ q, g (glue X q η) ∂condLaw β X η
  rw [← integral_map hglue hg.aestronglyMeasurable]
  change _ = ∫ ξ, g ξ ∂ν
  rw [integral_congr_ae hgp, integral_const_mul, hFub.2.2]
  change _ = c * ∫ q, fieldPair Y V U q ∂((condLaw β X η).map (fun q => glue X q η))
  rw [integral_map hglue hfm.aestronglyMeasurable]
  exact hpair.2

private theorem sqrt_memLp {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {a : Ω → ℝ}
    (ha : Integrable a ν) (ha₀ : ∀ x, 0 ≤ a x) : MemLp (fun x => √(a x)) 2 ν := by
  have hm :=
    (Real.continuous_sqrt.measurable.comp_aemeasurable ha.aemeasurable).aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq (f := fun x => √(a x)) hm).2
  convert ha using 1
  ext x
  exact Real.sq_sqrt (ha₀ x)

private theorem average_dual {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {a : Ω → ℝ} {e : Ω → ℝ≥0∞} {f : Ω → ℂ} {B : ℝ}
    (ha : Integrable a ν) (ha₀ : ∀ x, 0 ≤ a x) (he : AEMeasurable e ν) (hf : Integrable f ν)
    (hB : 0 ≤ B) (heB : ∫⁻ x, e x ∂ν ≤ ENNReal.ofReal B)
    (hpoint : ∀ᵐ x ∂ν, e x ≠ ⊤ →
      ENNReal.ofReal (‖f x‖ ^ 2) ≤ ENNReal.ofReal (a x) * e x) :
    ‖∫ x, f x ∂ν‖ ≤ √(∫ x, a x ∂ν) * √B := by
  have hfin : ∫⁻ x, e x ∂ν ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top heB
  have htr := integrable_toReal_of_lintegral_ne_top he hfin
  have hlt : ∀ᵐ x ∂ν, e x < ∞ := ae_lt_top' he hfin
  have hpt : ∀ᵐ x ∂ν, ‖f x‖ ≤ √(a x) * √((e x).toReal) := by
    filter_upwards [hpoint, hlt] with x hx hxe
    rw [← Real.sqrt_mul (ha₀ x)]
    apply Real.le_sqrt_of_sq_le
    have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hxe.ne) (hx hxe.ne)
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _),
      ENNReal.toReal_ofReal (ha₀ x)] using hh
  have hma := sqrt_memLp ha ha₀
  have hme := sqrt_memLp htr (fun _ => ENNReal.toReal_nonneg)
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall fun _ => Real.sqrt_nonneg _)
    (Filter.Eventually.of_forall fun _ => Real.sqrt_nonneg _)
    (by simpa using hma) (by simpa using hme)
  have hrpow (x : ℝ) : x ^ (2 : ℝ) = x ^ (2 : ℕ) := Real.rpow_natCast x 2
  simp_rw [hrpow, Real.sq_sqrt (ha₀ _), Real.sq_sqrt ENNReal.toReal_nonneg,
    ← Real.sqrt_eq_rpow] at hcs
  calc
    ‖∫ x, f x ∂ν‖ ≤ ∫ x, ‖f x‖ ∂ν := norm_integral_le_integral_norm _
    _ ≤ ∫ x, √(a x) * √((e x).toReal) ∂ν := integral_mono_ae hf.norm (hma.integrable_mul hme) hpt
    _ ≤ √(∫ x, a x ∂ν) * √(∫ x, (e x).toReal ∂ν) := hcs
    _ ≤ √(∫ x, a x ∂ν) * √B := by
      gcongr
      rw [integral_toReal he hlt, ← ENNReal.toReal_ofReal hB]
      exact ENNReal.toReal_mono ENNReal.ofReal_ne_top heB

/-- A cutoff test pairs with a source at the inverse norm on its restricted region. -/
theorem conditional_pair_le (hrest : HodgeRestrict.Stmt) (hdual : HodgeNormDual.Stmt)
    (hinv : ScreenInverseMeasurable.Stmt) {p : ℕ} (hn : 2 ≤ n) {β h : ℝ}
    (hβ : 0 < β) (hh : 0 < h) {X Y : Finset (Site t w)} (hYX : Y ⊆ X)
    (η : Config (Site t w) n) (χ : (Fin (p + 1) → Site t w) → ℝ)
    (hχ : ∀ l, (∃ k, l k ∉ Y) → χ l = 0)
    (V : Config (Site t w) n → Idx (Site t w) n (p + 1) → ℂ)
    (hV : ∀ I, Continuous fun q => V q I)
    (hVf : ∀ Z ξ q, arr (boxArr Z V ξ q) ∈ fibre ℂ q (p + 1))
    (P : FormSp ℂ (condLaw β X η) (p + 1))
    (Z : WithLp 2 (FormSp ℂ (condLaw β X η) (p + 1) × PairSp ℂ (condLaw β X η) p))
    (hZ : Z ∈ hodgeGraph ℂ (condLaw β X η) (fun _ => h / √β) p)
    (hZmul : IsLabelMul (fun l => χ (Subtype.val ∘ l)) P Z.fst) :
    ‖⟪boxCls β X V η, Z.fst⟫_ℂ‖ ≤
      √(∫ q, screenBoxInverse β h Y V (glue X q η) ∂condLaw β X η) * ‖Z‖ := by
  obtain ⟨U, hU, hUs, hUm, hUc, hUf⟩ := represent_cutoff hYX η χ hχ P Z.fst hZmul
  have hXU := (FieldClass.proof ℂ X n (p + 1) (condLaw β X η)).1 _ hUm
    (by filter_upwards [hUc, Z.fst.property] with q he hq using he ▸ hq)
  have hZeq : boxCls β X U η = Z.fst := Subtype.ext (Lp.ext (hXU.trans hUc.symm))
  have hVm : Measurable V := Measurable.of_eval fun I => (hV I).measurable
  have hpair := pair_restrict (by omega) hYX η V U hVm hU hUs
    (boxClass X η V hV (hVf X η)) (fun ξ => boxClass Y ξ V hV (hVf Y ξ)) hUf hXU hUm
  rw [← hZeq, hpair.2]
  let s : Site t w → ℝ := fun _ => h / √β
  have hs : ∀ x, s x ≠ 0 := fun _ => by dsimp [s]; positivity
  have he := hrest ℂ n p t w hn β Y X hYX η s hs U hU hUs hUm hXU
  let a (q : Config X n) := screenBoxInverse β h Y V (glue X q η)
  obtain ⟨ha, ⟨C, hC⟩, -⟩ := hinv n t w p hn β h hβ hh Y V hV
  have ha₀ (q : Config X n) : 0 ≤ a q := sq_nonneg _
  have hai : Integrable a (condLaw β X η) :=
    Integrable.of_bound (ha.comp (continuous_glue X η).measurable).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun q => by
        change ‖a q‖ ≤ C
        rw [Real.norm_of_nonneg (ha₀ q)]
        exact hC _)
  rw [← Real.sqrt_sq (norm_nonneg Z)]
  refine average_dual hai ha₀ he.1 hpair.1 (sq_nonneg _) ?_ ?_
  · refine he.2.trans ?_
    rw [hZeq]
    exact iInf_le_of_le Z (iInf_le_of_le hZ (iInf_le _ rfl))
  · exact Filter.Eventually.of_forall fun q =>
      (hdual ℂ Y n p (condLaw β Y (glue X q η)) (fun _ => h / √β)
        (boxCls β Y V (glue X q η))).1 _

/-- A real label multiplier equal to one on the source can be put on its test. -/
theorem pairing_cutoff_eq {β : ℝ} (X : Finset (Site t w)) (η : Config (Site t w) n)
    (V : Config (Site t w) n → Idx (Site t w) n d → ℂ)
    (hV : IsClass (boxCls β X V η) (boxArr X V η))
    (χ : (Fin d → Site t w) → ℝ) (hχ : ∀ q I, V q I ≠ 0 → χ (labels I) = 1)
    (P Z : FormSp ℂ (condLaw β X η) d)
    (hZ : IsLabelMul (fun l => χ (Subtype.val ∘ l)) P Z) :
    ⟪boxCls β X V η, P⟫_ℂ = ⟪boxCls β X V η, Z⟫_ℂ := by
  change ⟪(boxCls β X V η).val, P.val⟫_ℂ = ⟪(boxCls β X V η).val, Z.val⟫_ℂ
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hV, hZ] with q hq hz
  change (boxCls β X V η).val q = _ at hq
  rw [hq, PiLp.inner_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [RCLike.inner_apply, RCLike.inner_apply, hz I]
  by_cases h : V (glue X q η) (fullLabels X I) = 0
  · have he : boxArr X V η q I = 0 := h
    simp [arr, he]
  · have he : χ (Subtype.val ∘ labels I) = 1 := hχ _ _ h
    simp [he]

/-- Pairing a finite sum of continuous sources is the sum of their pairings. -/
theorem pairing_sum {F : Type} [Fintype F] {β : ℝ}
    (X : Finset (Site t w)) (η : Config (Site t w) n)
    (V : F → Config (Site t w) n → Idx (Site t w) n d → ℂ)
    (hc : ∀ i, IsClass (boxCls β X (V i) η) (boxArr X (V i) η))
    (hs : IsClass (boxCls β X (fun q I => ∑ i, V i q I) η)
      (boxArr X (fun q I => ∑ i, V i q I) η))
    (P : FormSp ℂ (condLaw β X η) d) :
    ⟪boxCls β X (fun q I => ∑ i, V i q I) η, P⟫_ℂ = ∑ i, ⟪boxCls β X (V i) η, P⟫_ℂ := by
  classical
  let fg := FieldClass.proof ℂ X n d (condLaw β X η)
  obtain ⟨W, -, -, hW⟩ := fg.2.2 P
  let f (i : F) (q : Config X n) := ∑ I : Idx X n d,
    (starRingEnd ℂ) (boxArr X (V i) η q I) * W q I
  have hi := fun i => fg.2.1 _ _ _ _ (hc i) hW
  rw [(fg.2.1 _ _ _ _ hs hW).2]
  simp_rw [(hi _).2]
  rw [← Finset.mul_sum]
  congr 1
  rw [← integral_finsetSum (f := f) Finset.univ (fun i _ => (hi i).1)]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun q => ?_
  simp only [boxArr, map_sum, Finset.sum_mul, f]
  exact Finset.sum_comm

end

end SigmaModel.ScreenSeparatedDual


