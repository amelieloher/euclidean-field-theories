module

public import YMFlow.M1.Proofs.Mean.Zero
import YMFlow.Lib.Misc.Misc01
import YMFlow.Lib.Misc.Misc08
import YMFlow.Lib.Misc.Misc13
import YMFlow.Lib.Resolvent.Resolvent05
import YMFlow.Lib.Resolvent.Resolvent06
import YMFlow.Lib.Resolvent.Resolvent09

/-!
# Mean: the penalised energy of a cube and the product over the cubes

`F₀ = S_{Y₀} + P 1_{𝒢₀ᶜ}`. Then `∫ e^{-F₀} ≤ 𝒵₀ + e^{A - P}` where `|S_{Y₀}| ≤ A`, and
`∫ exp(-Σ_k F₀(U^{Θ_k})) = (∫ e^{-F₀})^{|𝒴|}`, because `F₀(U^{Θ_k})` depends on the links internal to the cube `k` only, the cubes
are disjoint, and `U ↦ U^{Θ_k}` preserves the Haar measure.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace YMFlow.M1.Mean

open YMFlow

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-- `F₀ = S_{Y₀} + P 1_{𝒢₀ᶜ}`. -/
def F0 (F : Flow K) (m : ℕ) (hm : F.Def m) (R : ℕ) (P : ℝ) (V : Field (Torus (F.side m)) (SU N)) : ℝ :=
  F.SY0 m hm R V + (F.G0 m hm R)ᶜ.indicator (fun _ => P) V

theorem mem_G0_restrict (F : Flow K) (m : ℕ) (hm : F.Def m) (R : ℕ) (V : Field (Torus (F.side m)) (SU N)) :
    restrictY0 R V ∈ F.G0 m hm R ↔ V ∈ F.G0 m hm R := by
  unfold Flow.G0
  simp only [Set.mem_setOf_eq]
  refine forall_congr' fun p => forall_congr' fun hp => ?_
  rw [Lib.Misc.hol_congr (U := restrictY0 R V) (V := V) _ (fun l => Lib.Resolvent.restrictY0_of V (hp l))]

theorem F0_restrict (F : Flow K) (m : ℕ) (hm : F.Def m) (R : ℕ) (P : ℝ)
    (V : Field (Torus (F.side m)) (SU N)) : F0 F m hm R P (restrictY0 R V) = F0 F m hm R P V := by
  unfold F0 Flow.SY0
  rw [Lib.Resolvent.restrictY0_idem]
  have := mem_G0_restrict F m hm R V
  by_cases h : V ∈ F.G0 m hm R
  · simp [Set.indicator_of_notMem, h, this.2 h]
  · have h' : restrictY0 R V ∉ F.G0 m hm R := fun h2 => h (this.1 h2)
    simp [Set.indicator_of_mem, h, h']

theorem measurable_F0 {F : Flow K} {m : ℕ} {hm : F.Def m} (hS : Continuous (F.S m hm)) (R : ℕ) (P : ℝ) :
    Measurable (F0 F m hm R P) := by
  unfold F0
  exact (Lib.Misc.continuous_SY0 hS R).measurable.add
    (measurable_const.indicator (Lib.Misc.isClosed_G0 F m hm R).measurableSet.compl)

theorem F0_le {F : Flow K} {m : ℕ} {hm : F.Def m} {R : ℕ} {P A : ℝ} (hP : 0 ≤ P)
    (hSY : ∀ V, |F.SY0 m hm R V| ≤ A) (V : Field (Torus (F.side m)) (SU N)) :
    -A ≤ F0 F m hm R P V ∧ F0 F m hm R P V ≤ A + P := by
  unfold F0
  have h1 := abs_le.1 (hSY V)
  by_cases h : V ∈ (F.G0 m hm R)ᶜ
  · simp only [Set.indicator_of_mem h]; constructor <;> linarith
  · simp only [Set.indicator_of_notMem h]; constructor <;> linarith

theorem integral_exp_F0_le {F : Flow K} {m : ℕ} {hm : F.Def m} (hS : Continuous (F.S m hm)) {R : ℕ}
    {P A : ℝ} (hP : 0 ≤ P) (hSY : ∀ V, |F.SY0 m hm R V| ≤ A) :
    ∫ V, Real.exp (-F0 F m hm R P V) ∂haarField (F.side m) ≤ F.Z0 m hm R + Real.exp (A - P) := by
  classical
  haveI := isProbabilityMeasure_haarField N (F.side m)
  have hG := (Lib.Misc.isClosed_G0 F m hm R).measurableSet
  have hcont : Measurable fun V => Real.exp (-F0 F m hm R P V) :=
    Real.measurable_exp.comp (measurable_F0 hS R P).neg
  have hint : Integrable (fun V => Real.exp (-F0 F m hm R P V)) (haarField (N := N) (F.side m)) := by
    refine Integrable.of_bound hcont.aestronglyMeasurable (Real.exp A) (Filter.Eventually.of_forall fun V => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.2 (by linarith [(F0_le hP hSY V).1])
  rw [← integral_add_compl hG hint]
  have h1 : ∫ V in F.G0 m hm R, Real.exp (-F0 F m hm R P V) ∂haarField (F.side m) = F.Z0 m hm R := by
    unfold Flow.Z0
    refine setIntegral_congr_fun hG fun V hV => ?_
    simp [F0, Set.indicator_of_notMem (show V ∉ (F.G0 m hm R)ᶜ from fun h => h hV)]
  have h2 : ∫ V in (F.G0 m hm R)ᶜ, Real.exp (-F0 F m hm R P V) ∂haarField (F.side m) ≤ Real.exp (A - P) := by
    have := setIntegral_mono_on (μ := haarField (N := N) (F.side m)) (s := (F.G0 m hm R)ᶜ)
      (f := fun V => Real.exp (-F0 F m hm R P V)) (g := fun _ => Real.exp (A - P))
      hint.integrableOn (integrableOn_const (measure_ne_top _ _)) hG.compl
      (fun V hV => by
        refine Real.exp_le_exp.2 ?_
        have := (abs_le.1 (hSY V)).1
        simp only [F0, Set.indicator_of_mem hV]
        linarith)
    refine this.trans ?_
    rw [setIntegral_const]
    simp only [Measure.real, smul_eq_mul]
    have : (haarField (N := N) (F.side m) (F.G0 m hm R)ᶜ).toReal ≤ 1 :=
      ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
    nlinarith [Real.exp_pos (A - P)]
  linarith

theorem integral_prod_F0 {F : Flow K} {m : ℕ} {hm : F.Def m} (hS : Continuous (F.S m hm))
    (hinvH : (haarSU N).map (·⁻¹) = haarSU N) {R : ℕ} (hR : 0 < R) (P : ℝ) :
    ∫ U, Real.exp (-∑ k : CubeIdx ((F.side m : ℕ+) : ℕ) R, F0 F m hm R P ((cubeSym R k).pull U))
        ∂haarField (F.side m) =
      (∫ V, Real.exp (-F0 F m hm R P V) ∂haarField (F.side m)) ^
        Fintype.card (CubeIdx ((F.side m : ℕ+) : ℕ) R) := by
  classical
  haveI := isProbabilityMeasure_haarField N (F.side m)
  set g : Field (Torus (F.side m)) (SU N) → ℝ≥0∞ := fun V => ENNReal.ofReal (Real.exp (-F0 F m hm R P V))
    with hg
  have hgm : Measurable g :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_F0 hS R P).neg)
  set T : CubeIdx ((F.side m : ℕ+) : ℕ) R → Set (Link (Torus (F.side m))) :=
    fun k => {e | InternalK R k e} with hT
  set f : CubeIdx ((F.side m : ℕ+) : ℕ) R → Field (Torus (F.side m)) (SU N) → ℝ≥0∞ :=
    fun k U => g ((cubeSym R k).pull (Lib.Resolvent.restrictK R k U)) with hf
  have hfk : ∀ k U, f k U = g ((cubeSym R k).pull U) := fun k U => by
    simp only [hf, hg]
    rw [← Lib.Resolvent.restrictY0_pull hR k U, F0_restrict]
  have hTd : ∀ a b, a ≠ b → Disjoint (T a) (T b) := by
    intro a b hab
    rw [Set.disjoint_left]
    intro l h1 h2
    exact hab (Lib.Misc.cube_unique h1.1 h2.1)
  have hfm : ∀ a, Measurable[Lib.Misc.sigLinks (T a)] (f a) := by
    intro a
    have h1 := Lib.Misc.measurable_restrictSet (N := N) (T a)
    have h2 := hgm.comp (Lib.Misc.measurable_pull (cubeSym R a))
    have e1 : f a = (fun V => g ((cubeSym R a).pull V)) ∘
        (fun U : Field (Torus (F.side m)) (SU N) => fun e => if e ∈ T a then U e else 1) := by
      funext U
      simp only [hf, Function.comp, hT, Set.mem_setOf_eq]
      rfl
    rw [e1]
    exact h2.comp h1
  have key := Lib.Misc.lintegral_prod_blocks T hTd f hfm
  have hik : ∀ k, ∫⁻ U, f k U ∂haarField (F.side m) = ∫⁻ V, g V ∂haarField (F.side m) := fun k => by
    simp only [hfk]
    exact Lib.Resolvent.lintegral_pull hinvH (Lib.Resolvent.cubeSym_perm R k) hgm
  simp only [hik, Finset.prod_const, Finset.card_univ] at key
  have hlhs : ∀ U, ∏ k, f k U = ENNReal.ofReal
      (Real.exp (-∑ k : CubeIdx ((F.side m : ℕ+) : ℕ) R, F0 F m hm R P ((cubeSym R k).pull U))) := by
    intro U
    simp only [hfk, hg]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun k _ => (Real.exp_pos _).le), ← Real.exp_sum]
    simp [Finset.sum_neg_distrib]
  simp only [hlhs] at key
  have hbound : ∃ B, ∀ V, |F0 F m hm R P V| ≤ B := by
    obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn
      ((Lib.Misc.continuous_SY0 hS R).continuousOn (s := Set.univ))
    refine ⟨B + |P|, fun V => ?_⟩
    have := hB V trivial
    unfold F0
    calc |F.SY0 m hm R V + (F.G0 m hm R)ᶜ.indicator (fun _ => P) V|
        ≤ |F.SY0 m hm R V| + |(F.G0 m hm R)ᶜ.indicator (fun _ => P) V| := abs_add_le _ _
      _ ≤ B + |P| := by
        refine add_le_add (by simpa using this) ?_
        by_cases h : V ∈ (F.G0 m hm R)ᶜ
        · simp [Set.indicator_of_mem h]
        · simp [Set.indicator_of_notMem h]
  obtain ⟨B, hB⟩ := hbound
  have hint1 : Integrable (fun V => Real.exp (-F0 F m hm R P V)) (haarField (N := N) (F.side m)) := by
    refine Integrable.of_bound (Real.measurable_exp.comp (measurable_F0 hS R P).neg).aestronglyMeasurable
      (Real.exp B) (Filter.Eventually.of_forall fun V => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.2 (by linarith [(abs_le.1 (hB V)).1])
  have hint2 : Integrable (fun U : Field (Torus (F.side m)) (SU N) =>
      Real.exp (-∑ k : CubeIdx ((F.side m : ℕ+) : ℕ) R, F0 F m hm R P ((cubeSym R k).pull U)))
      (haarField (N := N) (F.side m)) := by
    have hm2 : Measurable fun U : Field (Torus (F.side m)) (SU N) =>
        Real.exp (-∑ k : CubeIdx ((F.side m : ℕ+) : ℕ) R, F0 F m hm R P ((cubeSym R k).pull U)) :=
      Real.measurable_exp.comp (Finset.measurable_sum _ fun k _ =>
        (measurable_F0 hS R P).comp (Lib.Misc.measurable_pull _)).neg
    refine Integrable.of_bound hm2.aestronglyMeasurable
      (Real.exp (Fintype.card (CubeIdx ((F.side m : ℕ+) : ℕ) R) * B))
      (Filter.Eventually.of_forall fun U => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.2 ?_
    have : ∑ k : CubeIdx ((F.side m : ℕ+) : ℕ) R, F0 F m hm R P ((cubeSym R k).pull U) ≥
        -(Fintype.card (CubeIdx ((F.side m : ℕ+) : ℕ) R) * B) := by
      have h := Finset.sum_le_sum (s := Finset.univ) (f := fun _ : CubeIdx ((F.side m : ℕ+) : ℕ) R => -B)
        (g := fun k => F0 F m hm R P ((cubeSym R k).pull U)) fun k _ => (abs_le.1 (hB _)).1
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
      linarith
    linarith
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)
      hint2.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)
      hint1.aestronglyMeasurable, key, ENNReal.toReal_pow]

end YMFlow.M1.Mean
