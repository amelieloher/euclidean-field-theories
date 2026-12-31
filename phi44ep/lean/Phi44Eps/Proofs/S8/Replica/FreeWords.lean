module

public import Phi44Eps.Defs.S5.Volume
public import Phi44Eps.Proofs.S8.Replica.FiniteParts
import Phi44Eps.Proofs.S5.FreeInequalities.Inequalities
import Phi44Eps.Proofs.S5.FreeInequalities.Invariant
import Phi44Eps.Proofs.S5.FreeInequalities.Passage
import Phi44Eps.Proofs.S5.FreeState.Main
import Phi44Eps.Proofs.S5.FreeState.Bounds
import Phi44Eps.Proofs.S5.FreeState.Volume
import Phi44Eps.Proofs.S5.Griffiths.Moments
import Phi44Eps.Proofs.S5.Sources.Finite
import Phi44Eps.Proofs.S8.Replica.Bounds
import Phi44Eps.Proofs.S8.Replica.Positivity
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Words for two copies of the free state

Paper `paper/phi44eps.tex`, lines 2397–2423. "Both formulas hold in finite volume", and they pass to `ℤ³`: the mean of a word converges, because it is a polynomial in the moments, and the sums over the neighbours are dominated, because
the moments of the free laws are at most those of the free state.

* `mean_free_nonneg`, `mean_free_quadratic_nonneg`: the means of a word, and of a word times `(φ₊(o)² - t)²`, are nonnegative.
* `mean_free_translate`, `mean_free_flip`: invariance under translations and under the exchange of `φ₊` and `φ₋`.
* `mean_free_byParts`: integration by parts in `φ₊(j)` or `φ₋(j)`.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.ReplicaWords

/-- Move the sites of a word. -/
@[expose] def moveWord {X Y : Type*} (f : X → Y) (w : List (Bool × X)) : List (Bool × Y) := w.map fun u => (u.1, f u.2)

theorem moveWord_cons {X Y : Type*} (f : X → Y) (u : Bool × X) (w : List (Bool × X)) : moveWord f (u :: w) = (u.1, f u.2) :: moveWord f w := rfl

private theorem dropLetter_moveWord {X Y : Type*} [DecidableEq X] [DecidableEq Y] {f : X → Y} (hf : Function.Injective f) (τ : Bool) (j : X) (w : List (Bool × X)) :
    dropLetter τ (f j) (moveWord f w) = (dropLetter τ j w).map (moveWord f) := by
  induction w with
  | nil => rfl
  | cons u w ih =>
    have h : ((u.1, f u.2) = (τ, f j)) ↔ u = (τ, j) := by
      rcases u with ⟨σ, x⟩
      simp [hf.eq_iff]
    simp only [moveWord_cons, dropLetter, ih, h, List.map_append, List.map_map]
    congr 1
    split_ifs <;> rfl

section Box

variable {g : ℝ≥0∞} {b : ℝ} {J : Site → ℝ}

private theorem hasExpMoments_boxLaw (hgb : IsFerroParam g b) (hJ : IsInteractionKernel J) (Λ : Finset Site) : HasExpMoments (boxLaw g b J Λ 0) :=
  ⟨FreeState.isProbabilityMeasure_boxLaw hgb J Λ 0, fun s C => by
    obtain ⟨K, h⟩ := FreeState.exists_expBound_boxLaw hgb hJ (h := 0) (H := 0) (by simp) s C
    exact (h Λ).1⟩

private theorem hasExpMoments_finite (hgb : IsFerroParam g b) (hJ : IsInteractionKernel J) (Λ : Finset Site) : HasExpMoments (ferroLaw g b (kernelMatrix J Λ) 0) :=
  (correlationInequalitiesGriffiths Λ g).1 b _ hgb (isFerromagnetic_kernelMatrix hJ Λ) |>.1

private theorem measurable_listProd {X : Type*} (A : List X) : Measurable fun φ : X → ℝ => (A.map φ).prod := by
  simp only [← Fin.prod_univ_fun_getElem]
  fun_prop

private theorem moment_boxLaw (g : ℝ≥0∞) (b : ℝ) (J : Site → ℝ) (Λ : Finset Site) (A : List Λ) :
    moment (boxLaw g b J Λ 0) (A.map (Subtype.val : Λ → Site)) = moment (ferroLaw g b (kernelMatrix J Λ) 0) A := by
  rw [moment, FreeState.integral_boxLaw _ _ _ _ _ (measurable_listProd _)]
  have h (φ : Λ → ℝ) (x : Λ) : extendZero Λ φ x = φ x := by simp [extendZero]
  simp only [List.map_map, Function.comp_def, h]
  rfl

private theorem mean_boxLaw (hgb : IsFerroParam g b) (hJ : IsInteractionKernel J) (Λ : Finset Site) (w : List (Bool × Λ)) :
    mean (boxLaw g b J Λ 0) (moveWord (Subtype.val : Λ → Site) w) = mean (ferroLaw g b (kernelMatrix J Λ) 0) w := by
  rw [mean_eq (hasExpMoments_boxLaw hgb hJ Λ), mean_eq (hasExpMoments_finite hgb hJ Λ)]
  exact twoCopy_map (Subtype.val : Λ → Site) (moment_boxLaw g b J Λ) w [] []

/-- A word with a site outside `Λ` vanishes. -/
private theorem mean_boxLaw_of_notMem (g : ℝ≥0∞) (b : ℝ) (J : Site → ℝ) {Λ : Finset Site} {m : Site} (hm : m ∉ Λ) (τ : Bool) (w : List (Bool × Site)) :
    mean (boxLaw g b J Λ 0) ((τ, m) :: w) = 0 := by
  have h : ∀ᵐ φ ∂boxLaw g b J Λ 0, φ m = 0 := by
    rw [boxLaw, ae_map_iff (measurable_extendZero Λ).aemeasurable (measurableSet_eq_fun (measurable_pi_apply m) measurable_const)]
    exact .of_forall fun φ => by simp [extendZero, hm]
  have h1 : ∀ᵐ ψ ∂(boxLaw g b J Λ 0).prod (boxLaw g b J Λ 0), ψ.1 m = 0 := Measure.quasiMeasurePreserving_fst.ae h
  have h2 : ∀ᵐ ψ ∂(boxLaw g b J Λ 0).prod (boxLaw g b J Λ 0), ψ.2 m = 0 := Measure.quasiMeasurePreserving_snd.ae h
  refine integral_eq_zero_of_ae ?_
  filter_upwards [h1, h2] with ψ h3 h4
  simp [word_cons, letter, h3, h4]

private theorem exists_lift {Λ : Finset Site} (w : List (Bool × Site)) (hw : ∀ u ∈ w, u.2 ∈ Λ) : ∃ w' : List (Bool × Λ), moveWord (Subtype.val : Λ → Site) w' = w := by
  induction w with
  | nil => exact ⟨[], rfl⟩
  | cons u w ih =>
    obtain ⟨w', h⟩ := ih fun v hv => hw v (List.mem_cons_of_mem _ hv)
    exact ⟨(u.1, ⟨u.2, hw u List.mem_cons_self⟩) :: w', by rw [moveWord_cons, h]⟩

private theorem eventually_sites (w : List (Bool × Site)) : ∀ᶠ Λ : Finset Site in atTop, ∀ u ∈ w, u.2 ∈ Λ := by
  classical
  filter_upwards [eventually_ge_atTop (w.map Prod.snd).toFinset] with Λ hΛ u hu
  exact hΛ (List.mem_toFinset.2 (List.mem_map_of_mem hu))

/-! ### Limits -/

private theorem tendsto_moment (hgb : IsFerroParam g b) (hJ : IsInteractionKernel J) (A : List Site) :
    Tendsto (fun Λ : Finset Site => moment (boxLaw g b J Λ 0) A) atTop (𝓝 (moment (freeState g b J 0) A)) := by
  simp only [moment_eq_spinMoment]
  exact FreeInequalities.tendsto_spinMoment hgb hJ _ _

theorem hasExpMoments_free (hgb : IsFerroParam g b) (hJ : IsInteractionKernel J) : HasExpMoments (freeState g b J 0) := (freeStateLimit g b J hgb hJ).2.1

private theorem tendsto_mean (hgb : IsFerroParam g b) (hJ : IsInteractionKernel J) (w : List (Bool × Site)) :
    Tendsto (fun Λ : Finset Site => mean (boxLaw g b J Λ 0) w) atTop (𝓝 (mean (freeState g b J 0) w)) := by
  simp only [mean_eq (hasExpMoments_boxLaw hgb hJ _), mean_eq (hasExpMoments_free hgb hJ)]
  exact tendsto_twoCopy (tendsto_moment hgb hJ) w [] []

/-- "For every function `f ≥ 0` of the absolute values" (line 2397), for words. -/
theorem mean_free_nonneg (hgb : IsFerroParam g b) (hJ : IsInteractionKernel J) (w : List (Bool × Site)) : 0 ≤ mean (freeState g b J 0) w := by
  refine ge_of_tendsto (tendsto_mean hgb hJ w) ?_
  filter_upwards [eventually_sites w] with Λ hΛ
  obtain ⟨w', rfl⟩ := exists_lift w hΛ
  rw [mean_boxLaw hgb hJ]
  exact mean_ferroLaw_nonneg hgb.1 b (isFerromagnetic_kernelMatrix hJ Λ) (hasExpMoments_finite hgb hJ Λ) w'

/-- The mean of a word times `(φ₊(o)² - t)²` is nonnegative. -/
theorem mean_free_quadratic_nonneg (hgb : IsFerroParam g b) (hJ : IsInteractionKernel J) (w : List (Bool × Site)) (o : Site) (t : ℝ) :
    0 ≤ mean (freeState g b J 0) ((true, o) :: (true, o) :: (true, o) :: (true, o) :: w) - 2 * t * mean (freeState g b J 0) ((true, o) :: (true, o) :: w) +
      t ^ 2 * mean (freeState g b J 0) w := by
  refine ge_of_tendsto (((tendsto_mean hgb hJ _).sub ((tendsto_mean hgb hJ _).const_mul _)).add ((tendsto_mean hgb hJ _).const_mul _)) ?_
  filter_upwards [eventually_sites ((true, o) :: w)] with Λ hΛ
  have ho : o ∈ Λ := hΛ _ List.mem_cons_self
  obtain ⟨w', rfl⟩ := exists_lift w fun u hu => hΛ u (List.mem_cons_of_mem _ hu)
  have e4 := mean_boxLaw hgb hJ Λ ((true, ⟨o, ho⟩) :: (true, ⟨o, ho⟩) :: (true, ⟨o, ho⟩) :: (true, ⟨o, ho⟩) :: w')
  have e2 := mean_boxLaw hgb hJ Λ ((true, ⟨o, ho⟩) :: (true, ⟨o, ho⟩) :: w')
  have e0 := mean_boxLaw hgb hJ Λ w'
  simp only [moveWord_cons] at e4 e2
  rw [e4, e2, e0]
  have hμ := hasExpMoments_finite hgb hJ Λ
  set u : Bool × Λ := (true, ⟨o, ho⟩)
  have i4 := integrable_word hμ (u :: u :: u :: u :: w')
  have i2 := (integrable_word hμ (u :: u :: w')).const_mul (2 * t)
  have i0 := (integrable_word hμ w').const_mul (t ^ 2)
  have h (ψ : (Λ → ℝ) × (Λ → ℝ)) : word w' ψ * (letter u ψ ^ 2 - t) ^ 2 = word (u :: u :: u :: u :: w') ψ - 2 * t * word (u :: u :: w') ψ + t ^ 2 * word w' ψ := by
    simp only [word_cons]
    ring
  have h1 := integral_word_mul_nonneg hgb.1 b (isFerromagnetic_kernelMatrix hJ Λ) w' ⟨o, ho⟩ (f := fun s => (s - t) ^ 2) (fun s => sq_nonneg _)
    (((i4.sub i2).add i0).congr (.of_forall fun ψ => (h ψ).symm))
  have h2 := integral_add (i4.sub i2) i0
  have h3 := integral_sub i4 i2
  simp only [Pi.sub_apply] at h2 h3
  refine (h1.trans_eq (integral_congr_ae (.of_forall h))).trans_eq ?_
  rw [h2, h3, integral_const_mul, integral_const_mul]
  rfl

/-! ### Symmetries -/

theorem mean_free_translate (hgb : IsFerroParam g b) (hJ : IsInteractionKernel J) (a : Site) (w : List (Bool × Site)) :
    mean (freeState g b J 0) (moveWord (· + a) w) = mean (freeState g b J 0) w := by
  have h : (freeState g b J 0).map (fun φ x => φ (x + a)) = freeState g b J 0 :=
    (freeStateInvariant.1 g b J 0 hgb hJ le_rfl (freeStateLimit g b J hgb hJ).1).1 a
  have hA (A : List Site) : moment (freeState g b J 0) (A.map (· + a)) = moment (freeState g b J 0) A := by
    conv_rhs => rw [← h]
    rw [moment, moment, integral_map (Measurable.of_eval fun x => measurable_pi_apply (x + a)).aemeasurable (measurable_listProd A).aestronglyMeasurable]
    simp only [List.map_map, Function.comp_def]
  rw [mean_eq (hasExpMoments_free hgb hJ), mean_eq (hasExpMoments_free hgb hJ)]
  exact twoCopy_map (· + a) hA w [] []

/-- The moments of odd order vanish. -/
private theorem moment_free_odd (hgb : IsFerroParam g b) (hJ : IsInteractionKernel J) (A : List Site) (hA : Odd A.length) : moment (freeState g b J 0) A = 0 := by
  refine tendsto_nhds_unique (tendsto_moment hgb hJ A) (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_sites (A.map fun x => (true, x))] with Λ hΛ
  have h0 : ∃ A' : List Λ, A'.map (Subtype.val : Λ → Site) = A := by
    refine ⟨A.attachWith (· ∈ Λ) fun x hx => hΛ (true, x) (List.mem_map_of_mem hx), ?_⟩
    simp
  obtain ⟨A', rfl⟩ := h0
  rw [moment_boxLaw]
  have h1 := Sources.ferroLaw_map_neg hgb.1 b (kernelMatrix J Λ) (0 : Λ → ℝ)
  rw [neg_zero] at h1
  have h2 : moment (ferroLaw g b (kernelMatrix J Λ) 0) A' = -moment (ferroLaw g b (kernelMatrix J Λ) 0) A' := by
    conv_lhs => rw [moment, ← h1]
    rw [integral_map measurable_neg.aemeasurable (measurable_listProd A').aestronglyMeasurable, moment, ← integral_neg]
    refine integral_congr_ae (.of_forall fun φ => ?_)
    have h3 (B : List Λ) : (B.map (-φ)).prod = (-1) ^ B.length * (B.map φ).prod := by
      induction B with
      | nil => simp
      | cons x B ih =>
        simp only [List.map_cons, List.prod_cons, List.length_cons, ih, Pi.neg_apply, pow_succ]
        ring
    rw [List.length_map] at hA
    simp only [h3, hA.neg_one_pow, neg_one_mul]
  linarith

theorem mean_free_flip (hgb : IsFerroParam g b) (hJ : IsInteractionKernel J) (w : List (Bool × Site)) :
    mean (freeState g b J 0) (w.map fun u => (!u.1, u.2)) = mean (freeState g b J 0) w := by
  rw [mean_eq (hasExpMoments_free hgb hJ), mean_eq (hasExpMoments_free hgb hJ), twoCopy_flip (moment_free_odd hgb hJ)]
  simp

/-- The spins are centred. -/
theorem integral_free_spin (hgb : IsFerroParam g b) (hJ : IsInteractionKernel J) (x : Site) : ∫ φ, φ x ∂freeState g b J 0 = 0 := by
  simpa [moment] using moment_free_odd hgb hJ [x] (by simp)

/-! ### Integration by parts -/

private theorem moment_box_bound (hgb : IsFerroParam g b) (hJ : IsInteractionKernel J) (Λ : Finset Site) (A : List Site) :
    |moment (boxLaw g b J Λ 0) A| ≤ moment (freeState g b J 0) A := by
  have h (Λ' : Finset Site) := ((freeStateLimit g b J hgb hJ).2.2.2.1 A.length fun i => A[i.1])
  have h0 : 0 ≤ moment (boxLaw g b J Λ 0) A := by
    by_cases hA : ∀ x ∈ A, x ∈ Λ
    · have h1 : ∃ A' : List Λ, A'.map (Subtype.val : Λ → Site) = A := ⟨A.attachWith (· ∈ Λ) hA, by simp⟩
      obtain ⟨A', rfl⟩ := h1
      rw [moment_boxLaw]
      exact moment_nonneg ((correlationInequalitiesGriffiths Λ g).1 b _ hgb (isFerromagnetic_kernelMatrix hJ Λ)).2 A'
    · push Not at hA
      obtain ⟨x, hx, hxΛ⟩ := hA
      rw [moment, FreeState.integral_boxLaw _ _ _ _ _ (measurable_listProd _)]
      refine integral_nonneg fun φ => (List.prod_eq_zero (List.mem_map.2 ⟨x, hx, ?_⟩)).ge
      simp [extendZero, hxΛ]
  rw [abs_of_nonneg h0, moment_eq_spinMoment, moment_eq_spinMoment]
  exact (h Λ).2 Λ

/-- **Integration by parts in `φ_τ(j)`** for two copies of the free state (lines 2407–2414). The sum over the neighbours converges absolutely. -/
theorem mean_free_byParts (hgb : IsFerroParam g b) (ht : g < ⊤) (hJ : IsInteractionKernel J) {B : ℝ} (hB : ∀ x y, pairMoment (freeState g b J 0) x y ≤ B) (τ : Bool)
    (j : Site) (w : List (Bool × Site)) :
    Summable (fun m => J (j - m) * mean (freeState g b J 0) ((τ, m) :: w)) ∧
    g.toReal / 2 * (mean (freeState g b J 0) ((τ, j) :: (τ, j) :: (τ, j) :: w) + 3 * mean (freeState g b J 0) ((τ, j) :: (!τ, j) :: (!τ, j) :: w)) =
      ((dropLetter τ j w).map (mean (freeState g b J 0))).sum + ∑' m, J (j - m) * mean (freeState g b J 0) ((τ, m) :: w) := by
  obtain ⟨D, hD1, hD⟩ := exists_moment_le (freeStateInequalities g b J hgb hJ).2 hB (w.length + 1)
  have hD0 : 0 ≤ D := zero_le_one.trans hD1
  have hbound (Λ : Finset Site) (m : Site) : |mean (boxLaw g b J Λ 0) ((τ, m) :: w)| ≤ 2 ^ (w.length + 1) * (D * D) := by
    rw [mean_eq (hasExpMoments_boxLaw hgb hJ Λ)]
    exact abs_twoCopy_le hD0 (fun A hA => (moment_box_bound hgb hJ Λ A).trans (hD A hA)) ((τ, m) :: w) [] [] (by simp) (by simp)
  have hJs : Summable fun m => |J (j - m)| := ((Equiv.subLeft j).summable_iff (f := fun z => |J z|)).2 hJ.2.2.abs
  have hsum := hJs.mul_right (2 ^ (w.length + 1) * (D * D))
  have hle (Λ : Finset Site) (m : Site) : ‖J (j - m) * mean (boxLaw g b J Λ 0) ((τ, m) :: w)‖ ≤ |J (j - m)| * (2 ^ (w.length + 1) * (D * D)) := by
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hbound Λ m) (abs_nonneg _)
  have hterm (m : Site) := (tendsto_mean hgb hJ ((τ, m) :: w)).const_mul (J (j - m))
  refine ⟨Summable.of_norm_bounded hsum fun m => le_of_tendsto' (hterm m).norm fun Λ => hle Λ m, ?_⟩
  have hlist (L : List (List (Bool × Site))) : Tendsto (fun Λ : Finset Site => (L.map (mean (boxLaw g b J Λ 0))).sum) atTop (𝓝 (L.map (mean (freeState g b J 0))).sum) := by
    induction L with
    | nil => simp
    | cons v L ih => simpa only [List.map_cons, List.sum_cons] using (tendsto_mean hgb hJ v).add ih
  refine tendsto_nhds_unique (((tendsto_mean hgb hJ _).add ((tendsto_mean hgb hJ _).const_mul 3)).const_mul (g.toReal / 2)) (Tendsto.congr' ?_
    ((hlist (dropLetter τ j w)).add (tendsto_tsum_of_dominated_convergence hsum hterm (.of_forall fun Λ => hle Λ))))
  filter_upwards [eventually_sites ((τ, j) :: w)] with Λ hΛ
  have hj : j ∈ Λ := hΛ _ List.mem_cons_self
  obtain ⟨w', rfl⟩ := exists_lift w fun u hu => hΛ u (List.mem_cons_of_mem _ hu)
  have h := mean_ferroLaw_byParts hgb.1 ht b (isFerromagnetic_kernelMatrix hJ Λ).1 (hasExpMoments_finite hgb hJ Λ) τ ⟨j, hj⟩ w'
  simp only [← mean_boxLaw hgb hJ Λ, moveWord_cons] at h
  rw [h]
  congr 1
  · have e : dropLetter τ j (moveWord (Subtype.val : Λ → Site) w') = (dropLetter τ ⟨j, hj⟩ w').map (moveWord Subtype.val) :=
      dropLetter_moveWord Subtype.val_injective τ ⟨j, hj⟩ w'
    rw [e, List.map_map]
    exact congrArg List.sum (List.map_congr_left fun v _ => mean_boxLaw hgb hJ Λ v)
  · rw [tsum_eq_sum (s := Λ) fun m hm => by rw [mean_boxLaw_of_notMem g b J hm, mul_zero], ← Finset.sum_coe_sort]
    rfl

end Box

end Phi44Eps.Proofs.ReplicaWords
