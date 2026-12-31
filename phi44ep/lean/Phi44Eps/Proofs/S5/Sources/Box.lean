module

public import Phi44Eps.Defs.S5.Volume
public import Mathlib.MeasureTheory.Measure.Tilted
import Phi44Eps.Proofs.Foundations.FerroLaw.Probability
import Phi44Eps.Proofs.Foundations.Convergence.Uniqueness
import Phi44Eps.Proofs.S5.Field.Monotone
import Phi44Eps.Proofs.S5.FreeState.Bounds
import Phi44Eps.Proofs.S5.FreeState.Main
import Phi44Eps.Proofs.S5.FreeState.Volume
import Phi44Eps.Proofs.S5.Sources.Finite
import Phi44Eps.Proofs.S5.Sources.Local

/-!
# A finite change of the source of a free state

Paper `paper/phi44eps.tex`, line 1058. If a box contains the support of `q`, then the free law in the box with the source `h + q` is the one with the source `h` and the weight
`e^{⟨q,φ⟩}`. The weight is a function of finitely many spins of exponential growth, so this passes to the limit.

* `freeState_eq_of_isFreeState`: a local limit of the box laws is `freeState`.
* `freeState_add_source`: if the free state with the source `h` exists, so does the one with the source `h + q`, and it is the weighted law.
-/

public section

open Finset MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.Sources

theorem hasExpMoments_boxLaw {g : ℝ≥0∞} (hg : 0 < g) (b : ℝ) (J : Site → ℝ) (Λ : Finset Site) (h : Field) : HasExpMoments (boxLaw g b J Λ h) := by
  have hF := hasExpMoments_ferroLaw hg b (kernelMatrix J Λ) fun x => h x
  have hP := hF.1
  refine ⟨(Measure.isProbabilityMeasure_map_iff (μ := finiteLaw g b J Λ h) (measurable_extendZero Λ).aemeasurable).2 hF.1, fun s C => ?_⟩
  have hm : Measurable fun φ : Field => Real.exp (C * ∑ x ∈ s, |φ x|) := by fun_prop
  rw [boxLaw, integrable_map_measure hm.aestronglyMeasurable (measurable_extendZero Λ).aemeasurable]
  refine (hF.2 univ |C|).mono' (hm.comp (measurable_extendZero Λ)).aestronglyMeasurable (ae_of_all _ fun φ => ?_)
  rw [Function.comp_apply, Real.norm_eq_abs, Real.abs_exp]
  have h1 : ∑ x ∈ s, |extendZero Λ φ x| ≤ ∑ x, |φ x| := by
    classical
    calc ∑ x ∈ s, |extendZero Λ φ x| ≤ ∑ x ∈ s ∪ Λ, |extendZero Λ φ x| :=
          sum_le_sum_of_subset_of_nonneg subset_union_left fun _ _ _ => abs_nonneg _
      _ = ∑ x ∈ Λ, |extendZero Λ φ x| :=
          (sum_subset subset_union_right fun x _ hx => by simp [extendZero, hx]).symm
      _ = ∑ x, |φ x| := by
          rw [← sum_coe_sort]
          exact sum_congr rfl fun x _ => by simp [extendZero]
  exact Real.exp_le_exp.2 (mul_le_mul (le_abs_self C) h1 (sum_nonneg fun _ _ => abs_nonneg _) (abs_nonneg C))

/-- A local limit of the box laws is the free state. -/
theorem freeState_eq_of_isFreeState {g : ℝ≥0∞} (hg : 0 < g) {b : ℝ} {J : Site → ℝ} {h : Field} {ν : Measure Field} (H : IsFreeState g b J h ν) :
    freeState g b J h = ν := by
  have hP := H.1
  exact freeState_eq_of_tendsto (ν := ⟨ν, inferInstance⟩) (FiniteMeasure.tendsto_iff_forall_integral_tendsto.2
    (tendsto_of_convergesLocally (fun n => hasExpMoments_boxLaw hg b J (box n) h) H.1 H.2))

theorem freeStateExists_of_isFreeState {g : ℝ≥0∞} (hg : 0 < g) {b : ℝ} {J : Site → ℝ} {h : Field} {ν : Measure Field} (H : IsFreeState g b J h ν) :
    FreeStateExists g b J h := by
  rw [FreeStateExists, freeState_eq_of_isFreeState hg H]
  exact H

theorem hasExpMoments_freeState {g : ℝ≥0∞} {b : ℝ} {J : Site → ℝ} {h : Field} (H : FreeStateExists g b J h) : HasExpMoments (freeState g b J h) :=
  hasExpMoments_of_convergesLocally H.1 H.2

/-! ### The weight of a finite source -/

private theorem fieldPairing_eq_linearSum {q : Field} {S : Finset Site} (hS : ∀ x ∉ S, q x = 0) (φ : Field) : fieldPairing q φ = linearSum S q φ :=
  tsum_eq_sum fun x hx => by rw [hS x hx, zero_mul]

private theorem tilted_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α) {T : α → β} (hT : Measurable T) {f : β → ℝ}
    (hf : Measurable f) : (μ.tilted fun a => f (T a)).map T = (μ.map T).tilted f := by
  have he : ∫ x, Real.exp (f x) ∂μ.map T = ∫ a, Real.exp (f (T a)) ∂μ := integral_map hT.aemeasurable (by fun_prop : Measurable fun x => Real.exp (f x)).aestronglyMeasurable
  ext A hA
  rw [Measure.map_apply hT hA, tilted_apply' _ _ (hT hA), tilted_apply' _ _ hA, he, Measure.restrict_map hT hA, lintegral_map (by fun_prop) hT]

/-- A change of the source of a free law is a weight. -/
theorem boxLaw_add_source {g : ℝ≥0∞} (hg : 0 < g) (b : ℝ) (J : Site → ℝ) (Λ : Finset Site) (h q : Field) :
    boxLaw g b J Λ (h + q) = (boxLaw g b J Λ h).tilted (linearSum Λ q) := by
  have h1 : (fun φ : Λ → ℝ => linearSum Λ q (extendZero Λ φ)) = linearSum univ fun x : Λ => q x := by
    funext φ
    rw [linearSum, linearSum, ← sum_coe_sort]
    exact sum_congr rfl fun x _ => by simp [extendZero]
  have h2 : finiteLaw g b J Λ (h + q) = (finiteLaw g b J Λ h).tilted fun φ => linearSum Λ q (extendZero Λ φ) := by
    rw [h1]
    exact ferroLaw_add_source hg b (kernelMatrix J Λ) (fun x => h x) fun x => q x
  rw [boxLaw, h2, tilted_map _ (measurable_extendZero Λ) (by unfold linearSum; fun_prop)]
  rfl

theorem expBounded_exp_linear {ι : Type*} [Fintype ι] (t : ι → ℝ) : ExpBounded fun z : ι → ℝ => Real.exp (∑ i, t i * z i) := by
  have hT : 0 ≤ ∑ i, |t i| := sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨1 + ∑ i, |t i|, fun z => ?_⟩
  have h1 : ∑ i, t i * z i ≤ (1 + ∑ i, |t i|) * ∑ i, |z i| := by
    rw [mul_sum]
    refine sum_le_sum fun i _ => (le_abs_self _).trans ?_
    rw [abs_mul]
    have := single_le_sum (f := fun i => |t i|) (fun _ _ => abs_nonneg _) (mem_univ i)
    exact mul_le_mul_of_nonneg_right (this.trans (by linarith)) (abs_nonneg _)
  rw [Real.abs_exp]
  exact (Real.exp_le_exp.2 h1).trans (le_mul_of_one_le_left (Real.exp_pos _).le (by linarith))

private theorem expBounded_comp_subset {s t : Finset Site} (hst : s ⊆ t) {F : (s → ℝ) → ℝ} (hb : ExpBounded F) :
    ExpBounded fun z : t → ℝ => F fun x => z ⟨x, hst x.2⟩ := by
  obtain ⟨C, hC⟩ := hb
  have hC0 : 0 ≤ C := by simpa using (abs_nonneg _).trans (hC 0)
  refine ⟨C, fun z => (hC _).trans ?_⟩
  have h1 : ∑ x : s, |z ⟨x, hst x.2⟩| ≤ ∑ y, |z y| := by
    have hinj : Function.Injective fun x : s => (⟨x, hst x.2⟩ : t) := fun x y hxy => Subtype.ext (congrArg (fun a : t => (a : Site)) hxy)
    calc ∑ x : s, |z ⟨x, hst x.2⟩| = ∑ y ∈ univ.map ⟨_, hinj⟩, |z y| := by rw [sum_map]; rfl
      _ ≤ ∑ y, |z y| := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => abs_nonneg _
  gcongr

/-- Means under a weighted law. -/
private theorem integral_tilted_eq (μ : Measure Field) (f F : Field → ℝ) :
    ∫ φ, F φ ∂μ.tilted f = (∫ φ, F φ * Real.exp (f φ) ∂μ) / ∫ φ, Real.exp (f φ) ∂μ := by
  rw [integral_tilted, ← integral_div]
  refine integral_congr_ae (ae_of_all _ fun φ => ?_)
  change Real.exp (f φ) / _ * F φ = _
  ring

/-- **A finite change of the source is a weight**: if the free state with the source `h` exists, so does the one with the source `h + q`, for every `q` of finite support. -/
theorem freeState_add_source {g : ℝ≥0∞} (hg : 0 < g) {b : ℝ} {J : Site → ℝ} {h q : Field} (H : FreeStateExists g b J h)
    (hq : (Function.support q).Finite) :
    FreeStateExists g b J (h + q) ∧ freeState g b J (h + q) = (freeState g b J h).tilted (fieldPairing q) := by
  classical
  set S := hq.toFinset
  have hS : ∀ x ∉ S, q x = 0 := fun x hx => by simpa [S] using hx
  set ν := freeState g b J h
  have hν := hasExpMoments_freeState H
  have hP := hν.1
  have hpair : fieldPairing q = linearSum S q := funext (fieldPairing_eq_linearSum hS)
  -- the weight as a function of the spins in a larger set
  let W (s : Finset Site) (z : (s ∪ S : Finset Site) → ℝ) : ℝ := Real.exp (∑ x : (s ∪ S : Finset Site), q x * z x)
  have hW (s : Finset Site) (φ : Field) : W s (restrictTo (s ∪ S) φ) = Real.exp (linearSum S q φ) := by
    change Real.exp (∑ x : (s ∪ S : Finset Site), q x * φ x) = _
    rw [sum_coe_sort (s ∪ S) fun x => q x * φ x, linearSum]
    exact congrArg Real.exp (sum_subset subset_union_right fun x _ hx => by rw [hS x hx, zero_mul]).symm
  have hWc (s : Finset Site) : Continuous (W s) := by fun_prop
  have hWb (s : Finset Site) : ExpBounded (W s) := expBounded_exp_linear _
  have hZ := H.2 (∅ ∪ S) (W ∅) (hWc _) (hWb _)
  simp only [hW] at hZ
  have hZpos : 0 < ∫ φ, Real.exp (linearSum S q φ) ∂ν := integral_exp_pos hZ.1
  have hbox : ∀ᶠ n in atTop, ∀ F : Field → ℝ, ∫ φ, F φ ∂boxLaw g b J (box n) (h + q) =
      (∫ φ, F φ * Real.exp (linearSum S q φ) ∂boxLaw g b J (box n) h) / ∫ φ, Real.exp (linearSum S q φ) ∂boxLaw g b J (box n) h := by
    filter_upwards [FreeState.tendsto_box.eventually_ge_atTop S] with n hn F
    have hn' : ∀ x ∉ box n, q x = 0 := fun x hx => hS x fun h' => hx (hn h')
    have h1 : linearSum (box n) q = linearSum S q := funext fun φ => (fieldPairing_eq_linearSum hn' φ).symm.trans (fieldPairing_eq_linearSum hS φ)
    rw [boxLaw_add_source hg b J (box n) h q, h1, integral_tilted_eq]
  have key : IsFreeState g b J (h + q) (ν.tilted (fieldPairing q)) := by
    rw [hpair]
    refine ⟨isProbabilityMeasure_tilted hZ.1, fun s F hF hb => ?_⟩
    have hG := H.2 (s ∪ S) (fun z => (F fun x => z ⟨x, subset_union_left x.2⟩) * W s z) ((hF.comp (by fun_prop)).mul (hWc s))
      (expBounded_mul (expBounded_comp_subset subset_union_left hb) (hWb s))
    simp only [hW] at hG
    refine ⟨?_, Eventually.of_forall fun n => ?_, ?_⟩
    · rw [integrable_tilted_iff hZ.1]
      exact hG.1.congr (ae_of_all _ fun φ => mul_comm _ _)
    · obtain ⟨C, hC⟩ := hb
      refine Convergence.integrable_of_expBound ((hasExpMoments_boxLaw hg b J (box n) (h + q)).2 s C)
        (hF.comp (continuous_restrictTo s)).measurable.aestronglyMeasurable fun φ => ?_
      rw [← sum_coe_sort s fun x => |φ x|]
      exact hC _
    · rw [integral_tilted_eq]
      exact (hG.2.2.div hZ.2.2 hZpos.ne').congr' (hbox.mono fun n hn => (hn _).symm)
  exact ⟨freeStateExists_of_isFreeState hg key, freeState_eq_of_isFreeState hg key⟩

end Phi44Eps.Proofs.Sources
