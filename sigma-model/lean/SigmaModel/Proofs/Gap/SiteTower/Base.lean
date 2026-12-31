module

public import SigmaModel.Statements.Gap.Trials
public import SigmaModel.Proofs.Gap.Annulus.Vertex
public import SigmaModel.Proofs.Gap.SiteTower.General
public import SigmaModel.Proofs.Prob.Variance.Density
public import SigmaModel.Proofs.Prob.Variance.Residual
public import Mathlib.Probability.ProductMeasure

/-!
# GapBaseVariance, P2:L6143–6149

The prescribed law on a free set `A` is the image of a law on the coordinates in `A` whose
density against the product base lies between two constants with ratio `exp (2 C |A|)`. The
variance bound under a bounded density then gives the estimate.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel

open Gap

namespace GapBaseVariance

open GapSiteTower

variable {X : Type*} [MeasurableSpace X] {v : VertexLaw X}

/-- The array with the values `a` on `A` and the values of `q` elsewhere. -/
private def embed (A : v.Sites) (q : v.Array) (a : A → X) : v.Array :=
  fun x => if h : x ∈ A then a ⟨x, h⟩ else q x

private theorem measurable_embed (A : v.Sites) (q : v.Array) : Measurable (embed A q) := by
  refine measurable_pi_iff.mpr fun x => ?_
  by_cases h : x ∈ A
  · simpa only [embed, dite_eq_left h] using
      measurable_pi_apply (X := fun _ : A => X) (⟨x, h⟩ : A)
  · simpa only [embed, dite_eq_right h] using
      (measurable_const (a := q x) : Measurable fun _ : A → X => q x)

private theorem probPatch_eq_embed (A : v.Sites) (q y : v.Array) :
    probPatch (Finset.univ \ A) q y = embed A q (A.restrict y) := by
  funext x
  by_cases h : x ∈ A <;> simp [probPatch, embed, h]

/-- The off-site information at `z` in the image is contained in that in the coordinates. -/
private theorem comap_embed_offSite_le (A : v.Sites) (q : v.Array) (i : A) :
    (probOffSite (fun _ : Site v.w v.w => X) i.1).comap (embed A q) ≤
      probOffSite (fun _ : A => X) i := by
  let φ : ({k : A // k ≠ i} → X) → ({j : Site v.w v.w // j ≠ i.1} → X) := fun b j =>
    if h : j.1 ∈ A then b ⟨⟨j.1, h⟩, fun e => j.2 (congrArg Subtype.val e)⟩ else q j.1
  have hφ : Measurable φ := by
    refine measurable_pi_iff.mpr fun j => ?_
    by_cases h : j.1 ∈ A
    · simpa only [φ, dite_eq_left h] using
        measurable_pi_apply (X := fun _ : {k : A // k ≠ i} => X)
          ⟨⟨j.1, h⟩, fun e => j.2 (congrArg Subtype.val e)⟩
    · simpa only [φ, dite_eq_right h] using
        (measurable_const (a := q j.1) : Measurable fun _ : {k : A // k ≠ i} → X => q j.1)
  have he : (fun x : v.Array => fun j : {j : Site v.w v.w // j ≠ i.1} => x j) ∘ embed A q =
      φ ∘ fun a : A → X => fun k : {k : A // k ≠ i} => a k := by
    funext a j
    rfl
  rw [probOffSite, probOffSite, MeasurableSpace.comap_comp, he, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono hφ.comap_le

/-- The prescribed law on `A` is the image of a law with a bounded density on `A`. -/
private theorem exists_density {C : ℝ}
    (h : ∀ q x u, |v.energy (Function.update q x u) - v.energy q| ≤ C)
    (A : v.Sites) (q : v.Array) :
    ∃ (ν : Measure (A → X)) (p : (A → X) → ℝ≥0∞) (a b : ℝ),
      IsProbabilityMeasure ν ∧ ν.map (embed A q) = v.given (Finset.univ \ A) q ∧
      0 < a ∧ a ≤ b ∧ b / a = Real.exp (2 * C * A.card) ∧ Measurable p ∧
      ν = (Measure.pi fun _ : A => v.base).withDensity p ∧
      ∀ y, ENNReal.ofReal a ≤ p y ∧ p y ≤ ENNReal.ofReal b := by
  set π : Measure (A → X) := Measure.pi fun _ => v.base
  set g : (A → X) → ℝ≥0∞ := v.weight ∘ embed A q
  have hg : Measurable g := (GapAnnulus.measurable_weight v).comp (measurable_embed A q)
  have : Nonempty X := nonempty_of_isProbabilityMeasure v.base
  obtain ⟨y₀⟩ : Nonempty (A → X) := inferInstance
  set H : ℝ := v.energy (embed A q y₀)
  set n : ℝ := C * A.card
  set lo : ℝ := Real.exp (-H - n)
  set hi : ℝ := Real.exp (-H + n)
  have hbound (y : A → X) : ENNReal.ofReal lo ≤ g y ∧ g y ≤ ENNReal.ofReal hi := by
    have he : probPatch A (embed A q y) (embed A q y₀) = embed A q y := by
      funext x
      by_cases hx : x ∈ A <;> simp [probPatch, embed, hx]
    have h1 := energy_sub_probPatch_le h A (embed A q y) (embed A q y₀)
    rw [he, abs_le] at h1
    constructor <;> refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_) <;>
      linarith [h1.1, h1.2]
  set Z : ℝ≥0∞ := ∫⁻ y, g y ∂π with hZdef
  have hZlo : ENNReal.ofReal lo ≤ Z := by
    have := lintegral_mono (μ := π) fun y => (hbound y).1
    simpa using this
  have hZhi : Z ≤ ENNReal.ofReal hi := by
    have := lintegral_mono (μ := π) fun y => (hbound y).2
    simpa using this
  have hZ0 : Z ≠ 0 := (lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (Real.exp_pos _)) hZlo).ne'
  have hZt : Z ≠ ⊤ := (lt_of_le_of_lt hZhi ENNReal.ofReal_lt_top).ne
  have hz : 0 < Z.toReal := ENNReal.toReal_pos hZ0 hZt
  have hν : normalize (π.withDensity g) = π.withDensity (Z⁻¹ • g) := by
    rw [normalize, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      withDensity_smul _ hg]
  have hmass : (π.withDensity g) Set.univ = Z := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  refine ⟨normalize (π.withDensity g), Z⁻¹ • g, lo / Z.toReal, hi / Z.toReal,
    isProbabilityMeasure_normalize (hmass ▸ hZ0) (hmass ▸ hZt), ?_,
    div_pos (Real.exp_pos _) hz, ?_, ?_, hg.const_smul _, hν, fun y => ?_⟩
  · have hmap : (Measure.pi fun _ : Site v.w v.w => v.base).map A.restrict = π := by
      rw [← Measure.infinitePi_eq_pi, Measure.infinitePi_map_restrict]
    have hr : Measurable (A.restrict : v.Array → A → X) := Finset.measurable_restrict A
    have hp : probPatch (Finset.univ \ A) q = embed A q ∘ A.restrict :=
      funext (probPatch_eq_embed A q)
    have hw : (fun y => v.weight (probPatch (Finset.univ \ A) q y)) = g ∘ A.restrict :=
      funext fun y => congrArg v.weight (probPatch_eq_embed A q y)
    rw [VertexLaw.given, probPrescribedLaw, hw, hp,
      ← Measure.map_map (measurable_embed A q) hr, map_normalize_withDensity_comp _ hr hg, hmap]
  · refine div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_) hz.le
    have h1 := hbound y₀
    have h2 := (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).mp (h1.1.trans h1.2)
    exact (Real.exp_le_exp.mp h2)
  · rw [div_div_div_cancel_right₀ hz.ne', ← Real.exp_sub]
    congr 1
    simp only [n]
    ring
  · have he : (Z⁻¹ • g) y = g y / Z := by
      rw [Pi.smul_apply, smul_eq_mul, mul_comm, div_eq_mul_inv]
    rw [he, ENNReal.ofReal_div_of_pos hz, ENNReal.ofReal_div_of_pos hz,
      ENNReal.ofReal_toReal hZt]
    exact ⟨ENNReal.div_le_div_right (hbound y).1 _, ENNReal.div_le_div_right (hbound y).2 _⟩

end GapBaseVariance

open GapBaseVariance GapSiteTower in
theorem GapBaseVariance.proof : GapBaseVariance.Stmt := by
  intro X _ _ v C c _ _ hinc A q f hf
  obtain ⟨ν, p, a, b, hνp, hmap, ha, hab, hba, hp, hν, hbound⟩ := exists_density hinc.1 A q
  have hb : GapAnnulus.Bounded v := ⟨C, hinc.1⟩
  have : IsProbabilityMeasure (v.given (Finset.univ \ A) q) := hb.isProbability_given _ _
  set μ := v.given (Finset.univ \ A) q
  have he : MeasurePreserving (embed A q) ν μ := ⟨measurable_embed A q, hmap⟩
  have hfe : MemLp (f ∘ embed A q) 2 ν := hf.comp_measurePreserving he
  have hvar : variance f μ = variance (f ∘ embed A q) ν := by
    rw [← hmap]
    exact variance_map (hmap.symm ▸ hf.aestronglyMeasurable.aemeasurable)
      (measurable_embed A q).aemeasurable
  have hsite (i : A) :
      (∫ y, condVar (probOffSite (fun _ : A => X) i) (f ∘ embed A q) ν y ∂ν) ≤
        v.siteVariance μ f i.1 := by
    have hm := ProbVariance.offSite_le (fun _ : Site v.w v.w => X) i.1
    set g := condExp (probOffSite (fun _ : Site v.w v.w => X) i.1) μ f
    have hg : MemLp g 2 μ := hf.condExp one_le_two
    have hgm : StronglyMeasurable[probOffSite (fun _ : A => X) i] (g ∘ embed A q) := by
      have h1 : Measurable[(probOffSite (fun _ : Site v.w v.w => X) i.1).comap (embed A q),
          probOffSite (fun _ : Site v.w v.w => X) i.1] (embed A q) :=
        measurable_iff_comap_le.mpr le_rfl
      exact (stronglyMeasurable_condExp.comp_measurable h1).mono (comap_embed_offSite_le A q i)
    refine (ProbVariance.integral_condVar_le_sq_error _ (ProbVariance.offSite_le _ i) ν hfe
      (hg.comp_measurePreserving he) hgm).trans (le_of_eq ?_)
    have hsq : AEStronglyMeasurable (fun x => (f x - g x) ^ 2) (ν.map (embed A q)) := by
      rw [hmap]
      exact (hf.sub hg).integrable_sq.aestronglyMeasurable
    have h2 := integral_map (measurable_embed A q).aemeasurable hsq
    rw [hmap] at h2
    rw [VertexLaw.siteVariance, ProbVariance.integral_condVar_eq_residual _ hm μ f]
    exact h2.symm
  have hmain := ProbDensityVariance.proof A (fun _ => X) (fun _ => v.base) ν p a b ha hab hp hν
    hbound (f ∘ embed A q) hfe
  rw [hvar, ← hba, ← Finset.sum_coe_sort A]
  exact hmain.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hsite i)
    (div_nonneg (ha.le.trans hab) ha.le))

end SigmaModel
