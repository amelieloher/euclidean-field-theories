module
public import YMFlow.M2.Statements.Contraction
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import YMFlow.M2.Proofs.Smoothing.Law
public import YMFlow.Lib.Haar.Haar02
import YMFlow.Lib.Misc.Misc05
import YMFlow.Lib.SUChart.SUChart04
import YMFlow.Lib.Series.Series02
import YMFlow.Lib.Taylor.Taylor04
import YMFlow.Lib.Taylor.Taylor16

/-!
# l.smoothing: the near and the far parts of `D³𝓡_m` (10:116)

`D³𝓡(B) = near(B) + far(B)`, the sums over the terms whose support lies in `Y_m(e)` and over the others.
The near part is a function of the field on `Y_m(e)`; its expectation over the realization of `Z_m` is
an integral over the Gaussian vector of the coordinates on the free links of `Y_m(e)`, since `Z_m`
vanishes on the tree. The weighted row sums of the near part are bounded by the row norm and the
termwise row sum of the far terms.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace YMFlow.M2.Proofs.Smoothing

open YMFlow YMFlow.M2

variable {N : ℕ}

/-- A bounded measurable function is integrable for a finite measure. -/
theorem integrable_of_enorm_le {α : Type} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → ℝ} (hf : Measurable f) {K : ℝ≥0∞} (hK : K ≠ ∞) (h : ∀ x, ‖f x‖ₑ ≤ K) :
    Integrable f μ := by
  refine Integrable.of_bound hf.aestronglyMeasurable K.toReal (Filter.Eventually.of_forall fun x => ?_)
  rw [← toReal_enorm]
  exact ENNReal.toReal_mono hK (h x)

/-! ## The parts -/

section Parts

variable {β : ℝ} (R : WeaklyLocal N β) (e : Link ℤ)

/-- The sum over the terms whose support lies in `Y_m(e)`. -/
@[expose] def nearD (B : Field ℤ (Lie N)) {l : ℕ} (es : Fin l → Link ℤ) (Xs : Fin l → Lie N) : ℝ :=
  ∑' t : ((farTerms β e)ᶜ : Set (Pt ℤ × Finset (Link ℤ))), dirDeriv (R.term t) B es Xs

/-- The sum over the other terms. -/
@[expose] def farD (B : Field ℤ (Lie N)) {l : ℕ} (es : Fin l → Link ℤ) (Xs : Fin l → Lie N) : ℝ :=
  ∑' t : farTerms β e, dirDeriv (R.term t) B es Xs

/-- The basis directions `t_{a_1}, t_{a_2}, t_{a_3}`. -/
@[expose] def basisXs (as : Fin 3 → LieIdx N) : Fin 3 → Lie N := fun i => lieBasis N (as i)

theorem norm_basisXs_le (as : Fin 3 → LieIdx N) (i : Fin 3) : ‖basisXs as i‖ ≤ 1 :=
  (Lib.SUChart.norm_lieBasis _).le

theorem prod_enorm_basisXs (as : Fin 3 → LieIdx N) : ∏ i, ‖basisXs as i‖ₑ = 1 := by
  simp [basisXs, ← ofReal_norm]

/-- The weight `(1 + diam{e, e₂, e₃})^D` of (e.rownorm). -/
@[expose] def wt (D : ℝ) (es' : Fin 2 → Link ℤ) : ℝ≥0∞ :=
  ENNReal.ofReal ((1 + (tupleDiam (Fin.cons e es' : Fin 3 → Link ℤ) : ℝ)) ^ D)

/-- The weighted row sum of the near part, summed over the basis directions. -/
@[expose] def nearRow (D : ℝ) (B : Field ℤ (Lie N)) : ℝ≥0∞ :=
  ∑' es' : Fin 2 → Link ℤ, wt e D es' *
    ∑ as : Fin 3 → LieIdx N, ‖nearD R e B (Fin.cons e es' : Fin 3 → Link ℤ) (basisXs as)‖ₑ

theorem measurable_nearD (es : Fin 3 → Link ℤ) (Xs : Fin 3 → Lie N) :
    Measurable fun B => nearD R e B es Xs :=
  Measurable.tsum fun t => Lib.Taylor.measurable_dirDeriv_term R le_rfl t.1 es Xs

theorem measurable_farD (es : Fin 3 → Link ℤ) (Xs : Fin 3 → Lie N) :
    Measurable fun B => farD R e B es Xs :=
  Measurable.tsum fun t => Lib.Taylor.measurable_dirDeriv_term R le_rfl t.1 es Xs

theorem measurable_nearRow (D : ℝ) : Measurable (nearRow R e D) :=
  Measurable.tsum fun _ => measurable_const.mul
    (Finset.measurable_fun_sum _ fun _ _ => (measurable_nearD R e _ _).enorm)

theorem enorm_farD_le_sup (B : Field ℤ (Lie N)) (es : Fin 3 → Link ℤ) (as : Fin 3 → LieIdx N) :
    ‖farD R e B es (basisXs as)‖ₑ ≤ ∑' t : farTerms β e, dirDerivSup (R.term t) B es :=
  enorm_tsum_le_tsum_enorm.trans
    (ENNReal.tsum_le_tsum fun _ => Lib.Taylor.enorm_dirDeriv_le _ _ _ _ (norm_basisXs_le as))

/-- The weighted row sum of the far part, summed over the basis directions. -/
@[expose] def farRow (D : ℝ) (B : Field ℤ (Lie N)) : ℝ≥0∞ :=
  ∑' es' : Fin 2 → Link ℤ, wt e D es' *
    ∑ as : Fin 3 → LieIdx N, ‖farD R e B (Fin.cons e es' : Fin 3 → Link ℤ) (basisXs as)‖ₑ

theorem measurable_farRow (D : ℝ) : Measurable (farRow R e D) :=
  Measurable.tsum fun _ => measurable_const.mul
    (Finset.measurable_fun_sum _ fun _ _ => (measurable_farD R e _ _).enorm)

theorem farRow_le (D : ℝ) (B : Field ℤ (Lie N)) :
    farRow R e D B ≤ (Fintype.card (Fin 3 → LieIdx N) : ℝ≥0∞) * termRowSum R (farTerms β e) 2 B e D := by
  unfold farRow termRowSum
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun es' => ?_
  calc wt e D es' * ∑ as : Fin 3 → LieIdx N, ‖farD R e B (Fin.cons e es' : Fin 3 → Link ℤ) (basisXs as)‖ₑ
      ≤ wt e D es' * ∑ _as : Fin 3 → LieIdx N,
          ∑' t : farTerms β e, dirDerivSup (R.term t) B (Fin.cons e es' : Fin 3 → Link ℤ) := by
        gcongr with as
        exact enorm_farD_le_sup R e B _ as
    _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
        unfold wt
        ring

variable {c C : ℝ} (hdec : HasDecayOf R.a β c C)

include hdec in
theorem deriv_eq_near_add_far (B : Field ℤ (Lie N)) (es : Fin 3 → Link ℤ) (as : Fin 3 → LieIdx N) :
    R.deriv B es (basisXs as) = nearD R e B es (basisXs as) + farD R e B es (basisXs as) := by
  have hs : Summable fun t => dirDeriv (R.term t) B es (basisXs as) :=
    Lib.Taylor.summable_dirDeriv R B es _ (norm_basisXs_le as)
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (Lib.Taylor.tsum_dirDerivSup_le R hdec (j' := 2) (by norm_num) B es))
  unfold WeaklyLocal.deriv nearD farD
  rw [add_comm]
  exact (hs.tsum_subtype_add_tsum_subtype_compl (farTerms β e)).symm

theorem nearD_congr {X X' : Field ℤ (Lie N)} (h : ∀ f ∈ nearLinks β e, X f = X' f) {l : ℕ}
    (es : Fin l → Link ℤ) (Xs : Fin l → Lie N) : nearD R e X es Xs = nearD R e X' es Xs := by
  unfold nearD
  refine tsum_congr fun t => ?_
  have hs : (Lib.Misc.supp t.1 : Set (Link ℤ)) ⊆ nearLinks β e := by
    have h2 := t.2
    simp only [Set.mem_compl_iff, farTerms, Set.mem_setOf_eq, not_not] at h2
    exact h2
  exact Lib.Taylor.dirDeriv_term_congr R t.1 (fun f hf => h f (hs hf)) es Xs

include hdec in
theorem enorm_nearD_le (B : Field ℤ (Lie N)) (es : Fin 3 → Link ℤ) (as : Fin 3 → LieIdx N) :
    ‖nearD R e B es (basisXs as)‖ₑ ≤ ENNReal.ofReal (C * β ^ C) := by
  refine enorm_tsum_le_tsum_enorm.trans ((Lib.Series.tsum_subtype_le' _
    (fun t => ‖dirDeriv (R.term t) B es (basisXs as)‖ₑ)).trans ?_)
  have := Lib.Taylor.tsum_enorm_dirDeriv_le R hdec (j' := 2) (by norm_num) B es (basisXs as)
  rwa [prod_enorm_basisXs, one_mul] at this

include hdec in
theorem enorm_farD_le (B : Field ℤ (Lie N)) (es : Fin 3 → Link ℤ) (as : Fin 3 → LieIdx N) :
    ‖farD R e B es (basisXs as)‖ₑ ≤ ENNReal.ofReal (C * β ^ C) := by
  refine enorm_tsum_le_tsum_enorm.trans ((Lib.Series.tsum_subtype_le' _
    (fun t => ‖dirDeriv (R.term t) B es (basisXs as)‖ₑ)).trans ?_)
  have := Lib.Taylor.tsum_enorm_dirDeriv_le R hdec (j' := 2) (by norm_num) B es (basisXs as)
  rwa [prod_enorm_basisXs, one_mul] at this

include hdec in
theorem enorm_nearD_le_row (B : Field ℤ (Lie N)) (es : Fin 3 → Link ℤ) (as : Fin 3 → LieIdx N) :
    ‖nearD R e B es (basisXs as)‖ₑ ≤
      coordDerivMax (fun Xs => R.deriv B es Xs) + ∑' t : farTerms β e, dirDerivSup (R.term t) B es := by
  have h := deriv_eq_near_add_far R e hdec B es as
  rw [show nearD R e B es (basisXs as) = R.deriv B es (basisXs as) - farD R e B es (basisXs as) by
    linarith]
  refine enorm_sub_le.trans (add_le_add ?_ (enorm_farD_le_sup R e B es as))
  exact le_iSup (fun as' : Fin 3 → LieIdx N =>
    (‖R.deriv B es (fun i => lieBasis N (as' i))‖₊ : ℝ≥0∞)) as

include hdec in
/-- The row sum of the near part is bounded by the row norm and the far termwise row sum. -/
theorem nearRow_le (D : ℝ) (B : Field ℤ (Lie N)) :
    nearRow R e D B ≤ (Fintype.card (Fin 3 → LieIdx N) : ℝ≥0∞) *
      (wlRowNorm R 2 B e D + termRowSum R (farTerms β e) 2 B e D) := by
  unfold nearRow wlRowNorm coefRowNorm termRowSum
  rw [← ENNReal.tsum_add, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun es' => ?_
  calc wt e D es' * ∑ as : Fin 3 → LieIdx N, ‖nearD R e B (Fin.cons e es' : Fin 3 → Link ℤ) (basisXs as)‖ₑ
      ≤ wt e D es' * ∑ _as : Fin 3 → LieIdx N,
          (coordDerivMax (fun Xs => R.deriv B (Fin.cons e es' : Fin 3 → Link ℤ) Xs) +
            ∑' t : farTerms β e, dirDerivSup (R.term t) B (Fin.cons e es' : Fin 3 → Link ℤ)) := by
        gcongr with as
        exact enorm_nearD_le_row R e hdec B _ as
    _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
        unfold wt
        ring

end Parts

/-! ## Expectations of functions of the field on `Y_m(e)` -/

section Realization

variable {Ω₀ : Type} [MeasurableSpace Ω₀] {P : Measure Ω₀} {Z : Ω₀ → Field ℤ (Lie N)} {Γ : Kern}
  {b : ℕ} {Y : Set (Link ℤ)} {Yf : Finset (Link ℤ)}

theorem coord_congr_ae (hT : ∀ᵐ ω ∂P, ∀ f, inTree b f → Z ω f = 0)
    (hYf : ∀ f, f ∈ Yf ↔ f ∈ Y ∧ ¬ inTree b f) (B : Field ℤ (Lie N)) :
    ∀ᵐ ω ∂P, ∀ f ∈ Y, (B + Z ω) f = (B + fieldOnCoord Yf (Lib.Haar.coordOn Yf (Z ω))) f := by
  filter_upwards [hT] with ω hω f hf
  by_cases ht : inTree b f
  · have hfn : f ∉ Yf := fun h => ((hYf f).1 h).2 ht
    simp [Lib.Haar.fieldOnCoord_of_notMem _ _ hfn, hω f ht]
  · have hmem : f ∈ Yf := (hYf f).2 ⟨hf, ht⟩
    simp [Lib.Haar.fieldOnCoord_coordOn _ _ hmem]

theorem integral_Y_eq (hZ : IsCentredGaussianField P Z (scalarCov Γ))
    (hT : ∀ᵐ ω ∂P, ∀ f, inTree b f → Z ω f = 0) (hYf : ∀ f, f ∈ Yf ↔ f ∈ Y ∧ ¬ inTree b f)
    {g : Field ℤ (Lie N) → ℝ} (hgm : Measurable g)
    (hg : ∀ X X' : Field ℤ (Lie N), (∀ f ∈ Y, X f = X' f) → g X = g X') (B : Field ℤ (Lie N)) :
    ∫ ω, g (B + Z ω) ∂P =
      ∫ x, g (B + fieldOnCoord Yf x) ∂(multivariateGaussian 0 (covMatOn (N := N) Γ Yf)) := by
  rw [← (Lib.Haar.map_coordOn hZ Yf).2, integral_map (φ := fun ω => Lib.Haar.coordOn Yf (Z ω))
    (f := fun x => g (B + fieldOnCoord Yf x)) ((Lib.Haar.measurable_coordOn Yf).comp hZ.1).aemeasurable
    (hgm.comp ((Lib.Haar.measurable_add_field B).comp (Lib.Haar.continuous_fieldOnCoord Yf).measurable)).aestronglyMeasurable]
  refine integral_congr_ae ?_
  filter_upwards [coord_congr_ae hT hYf B] with ω hω
  exact hg _ _ hω

theorem lintegral_Y_eq (hZ : IsCentredGaussianField P Z (scalarCov Γ))
    (hT : ∀ᵐ ω ∂P, ∀ f, inTree b f → Z ω f = 0) (hYf : ∀ f, f ∈ Yf ↔ f ∈ Y ∧ ¬ inTree b f)
    {g : Field ℤ (Lie N) → ℝ≥0∞} (hgm : Measurable g)
    (hg : ∀ X X' : Field ℤ (Lie N), (∀ f ∈ Y, X f = X' f) → g X = g X') (B : Field ℤ (Lie N)) :
    ∫⁻ ω, g (B + Z ω) ∂P =
      ∫⁻ x, g (B + fieldOnCoord Yf x) ∂(multivariateGaussian 0 (covMatOn (N := N) Γ Yf)) := by
  rw [← (Lib.Haar.map_coordOn hZ Yf).2, lintegral_map (f := fun x => g (B + fieldOnCoord Yf x))
    (g := fun ω => Lib.Haar.coordOn Yf (Z ω))
    (hgm.comp ((Lib.Haar.measurable_add_field B).comp (Lib.Haar.continuous_fieldOnCoord Yf).measurable))
    ((Lib.Haar.measurable_coordOn Yf).comp hZ.1)]
  refine lintegral_congr_ae ?_
  filter_upwards [coord_congr_ae hT hYf B] with ω hω
  exact hg _ _ hω

/-- `A' + x = A + (x + v)` on `Y`, `v` the coordinates of `A' - A` on the free links of `Y`. -/
theorem shift_congr (hYf : ∀ f, f ∈ Yf ↔ f ∈ Y ∧ ¬ inTree b f) {A A' : Field ℤ (Lie N)}
    (hAA : ∀ f, inTree b f → A f = A' f) (x : EuclideanSpace ℝ (Yf × LieIdx N)) :
    ∀ f ∈ Y, (A' + fieldOnCoord Yf x) f = (A + fieldOnCoord Yf (x + Lib.Haar.coordOn Yf (A' - A))) f := by
  intro f hf
  rw [Lib.Haar.fieldOnCoord_add]
  by_cases ht : inTree b f
  · have hfn : f ∉ Yf := fun h => ((hYf f).1 h).2 ht
    simp [Lib.Haar.fieldOnCoord_of_notMem _ _ hfn, hAA f ht]
  · have hmem : f ∈ Yf := (hYf f).2 ⟨hf, ht⟩
    simp only [Pi.add_apply, Lib.Haar.fieldOnCoord_coordOn _ _ hmem, Pi.sub_apply]
    abel

end Realization

end YMFlow.M2.Proofs.Smoothing
