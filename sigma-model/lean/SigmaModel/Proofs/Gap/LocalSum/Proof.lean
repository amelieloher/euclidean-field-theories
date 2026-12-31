module

public import SigmaModel.Statements.Gap.Trials
public import SigmaModel.Proofs.Gap.Annulus.Vertex
import SigmaModel.Proofs.Cal.ReverseMGF.Variation
import SigmaModel.Proofs.Gap.LocalSum.Squares
import SigmaModel.Proofs.Gap.LocalSum.Variation

/-!
# `GapLocalSum`: local errors in the free set (u.gap, P2:L5879–5884)

The statement is `SigmaModel.GapLocalSum.Stmt`. The paper tiles the region by squares. Here all
squares of side `h` which lie in the free set `Z` are used instead: their number is at most `|Z|`,
each site `x` of `Z` with its ball of radius `h` in `Z` sits deeply in `(h - 2u)²` of them, and
`Family.selected` bounds the sum over the deep sites of one square by a small multiple of `h²`.

In one square the sites outside are not prescribed by the law at hand. Its prescribed law is a
mixture of the laws with all sites off the square prescribed. One test event is chosen for each
site before mixing, so no measurability of a total variation is used.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel

namespace GapLocalSum

open Gap

variable {X : Type*} [MeasurableSpace X] {v : VertexLaw X}

private theorem measurable_restriction (N : v.Sites) :
    Measurable (fun (q : v.Array) (x : N) => q x) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

private theorem isProbability_marginal (μ : Measure v.Array) [IsProbabilityMeasure μ]
    (N : v.Sites) : IsProbabilityMeasure (marginal μ N) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_restriction N).aemeasurable).mpr ‹_›

/-- The prescribed law of an event is the mean of its law with more sites prescribed. -/
private theorem real_given (hv : GapAnnulus.Bounded v) {P T : v.Sites} (hPT : P ⊆ T)
    (q : v.Array) {E : Set v.Array} (hE : MeasurableSet E) :
    Integrable (fun z => (v.given T z).real E) (v.given P q) ∧
      ∫ z, (v.given T z).real E ∂v.given P q = (v.given P q).real E := by
  have hm : Measurable fun z => v.given T z E :=
    (Measure.measurable_coe hE).comp (hv.measurable_given T)
  have hlt : ∀ z : v.Array, v.given T z E < ∞ := fun z => by
    have := hv.isProbability_given T z
    exact measure_lt_top _ _
  have := hv.isProbability_given P q
  have h1 := hv.lintegral_given hPT q hE
  refine ⟨integrable_toReal_of_lintegral_ne_top hm.aemeasurable ?_, ?_⟩
  · rw [h1]
    exact measure_ne_top _ _
  · unfold Measure.real
    rw [integral_toReal hm.aemeasurable (ae_of_all _ hlt), h1]

/-- A bound for the sum of the variations of the laws with `T` prescribed passes to every law
which prescribes fewer sites. -/
private theorem sum_tv_le_of_prescribed (hv : GapAnnulus.Bounded v) {P T : v.Sites}
    (hPT : P ⊆ T) (q : v.Array) {ι : Type*} (s : Finset ι) (N : ι → v.Sites) {B : ℝ}
    (hB : ∀ z : v.Array,
      ∑ i ∈ s, (Bg.tv (marginal (v.given T z) (N i)) (marginal v.law (N i))).toReal ≤ B) :
    ∑ i ∈ s, (Bg.tv (marginal (v.given P q) (N i)) (marginal v.law (N i))).toReal ≤ B := by
  have := hv.isProbability_law
  have := hv.isProbability_given P q
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set δ : ℝ := ε / (s.card + 1) with hδ
  have hδ0 : 0 < δ := by positivity
  have hsδ : s.card * δ ≤ ε := by
    rw [hδ, mul_div_assoc', div_le_iff₀ (by positivity)]
    linarith
  have hA : ∀ i, ∃ A : Set (N i → X), MeasurableSet A ∧
      (Bg.tv (marginal (v.given P q) (N i)) (marginal v.law (N i))).toReal ≤
        |(marginal (v.given P q) (N i)).real A - (marginal v.law (N i)).real A| + δ := by
    intro i
    have := isProbability_marginal (v.given P q) (N i)
    have := isProbability_marginal v.law (N i)
    exact exists_event_near_tv _ _ hδ0
  choose A hAm hA using hA
  set E : ι → Set v.Array := fun i => (fun (q : v.Array) (x : N i) => q x) ⁻¹' A i with hE
  have hEm : ∀ i, MeasurableSet (E i) := fun i => measurable_restriction (N i) (hAm i)
  have hmarg : ∀ (μ : Measure v.Array) i, (marginal μ (N i)).real (A i) = μ.real (E i) :=
    fun μ i => map_measureReal_apply (measurable_restriction (N i)) (hAm i)
  set f : ι → v.Array → ℝ := fun i z => (v.given T z).real (E i) - v.law.real (E i)
  have hf : ∀ i, Integrable (f i) (v.given P q) := fun i =>
    (real_given hv hPT q (hEm i)).1.sub (integrable_const _)
  have hmean : ∀ i, ∫ z, f i z ∂v.given P q =
      (v.given P q).real (E i) - v.law.real (E i) := by
    intro i
    rw [integral_sub (real_given hv hPT q (hEm i)).1 (integrable_const _),
      (real_given hv hPT q (hEm i)).2, integral_const, probReal_univ, one_smul]
  have hpoint : ∀ z, ∑ i ∈ s, |f i z| ≤ B := by
    intro z
    refine le_trans (Finset.sum_le_sum fun i _ => ?_) (hB z)
    have := hv.isProbability_given T z
    have := isProbability_marginal (v.given T z) (N i)
    have := isProbability_marginal v.law (N i)
    have h := CalReverseMGF.abs_real_sub_le_tv (marginal (v.given T z) (N i))
      (marginal v.law (N i)) (hAm i)
    rwa [hmarg, hmarg] at h
  have hsum : ∑ i ∈ s, |(v.given P q).real (E i) - v.law.real (E i)| ≤ B := by
    calc ∑ i ∈ s, |(v.given P q).real (E i) - v.law.real (E i)|
        ≤ ∑ i ∈ s, ∫ z, |f i z| ∂v.given P q := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [← hmean i]
          exact abs_integral_le_integral_abs
      _ = ∫ z, ∑ i ∈ s, |f i z| ∂v.given P q :=
          (integral_finsetSum s fun i _ => (hf i).abs).symm
      _ ≤ ∫ _, B ∂v.given P q :=
          integral_mono (integrable_finsetSum s fun i _ => (hf i).abs) (integrable_const _)
            hpoint
      _ = B := by rw [integral_const, probReal_univ, one_smul]
  calc ∑ i ∈ s, (Bg.tv (marginal (v.given P q) (N i)) (marginal v.law (N i))).toReal
      ≤ ∑ i ∈ s, (|(v.given P q).real (E i) - v.law.real (E i)| + δ) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have h := hA i
        rwa [hmarg, hmarg] at h
    _ = (∑ i ∈ s, |(v.given P q).real (E i) - v.law.real (E i)|) + s.card * δ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    _ ≤ B + ε := add_le_add hsum hsδ

end GapLocalSum

open Gap GapLocalSum in
/-- Local errors in the free set `Z`, from the selected squares inside `Z`. P2:L5879–5884. -/
theorem GapLocalSum.proof : GapLocalSum.Stmt := by
  intro X _ _ F hreg hsel u ε hε
  obtain ⟨C, c, _, _, hF⟩ := hreg
  obtain ⟨h₀, hh₀⟩ := hsel u (ε / 4) (by positivity)
  set h := max h₀ (4 * u + 1) with hh
  have hhu : 4 * u + 1 ≤ h := le_max_right _ _
  refine ⟨h, by omega, ?_⟩
  intro j
  dsimp only
  intro hw Z P hZP q
  have hv : GapAnnulus.Bounded (F j) := ⟨C, (hF j).2.1.1⟩
  set t : Site (F j).w (F j).w → ℝ := fun x =>
    (Bg.tv (marginal ((F j).given P q) (Compact.neighbourhood {x} u))
      (marginal (F j).law (Compact.neighbourhood {x} u))).toReal with ht
  have ht0 : ∀ x, 0 ≤ t x := fun x => ENNReal.toReal_nonneg
  set deep : Site (F j).w (F j).w → (F j).Sites := fun o =>
    (square o h).filter fun x => Compact.neighbourhood {x} u ⊆ square o h with hdeep
  set O : (F j).Sites := Finset.univ.filter fun o => square o h ⊆ Z with hO
  set Z' : (F j).Sites := Z.filter fun x => Compact.ball x h ⊆ Z with hZ'
  change ∑ x ∈ Z', t x ≤ ε * Z.card
  -- one square inside `Z`
  have hsquare : ∀ o ∈ O, ∑ x ∈ deep o, t x ≤ ε / 4 * (h : ℝ) ^ 2 := by
    intro o ho
    rw [hO, Finset.mem_filter] at ho
    have hP : P ⊆ Finset.univ \ square o h := fun y hy =>
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
        fun hys => Finset.disjoint_left.mp hZP (ho.2 hys) hy⟩
    refine sum_tv_le_of_prescribed hv hP q (deep o) _ fun z => ?_
    have hl := hh₀ j h (le_max_left _ _) (by omega) hw o z
    rw [VertexLaw.localError, one_div, inv_mul_le_iff₀ (by
      have : (0 : ℝ) < h := by exact_mod_cast (show 0 < h by omega)
      positivity)] at hl
    rw [mul_comm]
    exact hl
  -- each site of `Z'` lies deeply in many of these squares
  have hsite : ∀ x ∈ Z', ((h - 2 * u : ℕ) : ℝ) ^ 2 * t x ≤
      ∑ o ∈ O, if x ∈ deep o then t x else 0 := by
    intro x hx
    rw [hZ', Finset.mem_filter] at hx
    obtain ⟨G, hG, hGx⟩ := exists_deep_corners x (u := u) (h := h) (by omega) (by omega)
    have hGO : G ⊆ O := fun o ho => by
      rw [hO, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, (square_subset_ball (hGx o ho).1).trans hx.2⟩
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum_of_subset_of_nonneg hGO
      fun o _ _ => by split_ifs <;> simp [ht0])
    rw [Finset.sum_congr rfl fun o ho => ite_eq_left (show x ∈ deep o from by
      rw [hdeep, Finset.mem_filter]
      exact hGx o ho), Finset.sum_const, nsmul_eq_mul, hG, Nat.cast_pow]
  have hOZ : O.card ≤ Z.card := by
    refine Finset.card_le_card fun o ho => ?_
    rw [hO, Finset.mem_filter] at ho
    exact ho.2 (corner_mem_square o (by omega))
  -- double counting
  have hcount : ((h - 2 * u : ℕ) : ℝ) ^ 2 * ∑ x ∈ Z', t x ≤
      Z.card * (ε / 4 * (h : ℝ) ^ 2) := by
    calc ((h - 2 * u : ℕ) : ℝ) ^ 2 * ∑ x ∈ Z', t x
        ≤ ∑ x ∈ Z', ∑ o ∈ O, if x ∈ deep o then t x else 0 := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum hsite
      _ = ∑ o ∈ O, ∑ x ∈ Z', if x ∈ deep o then t x else 0 := Finset.sum_comm
      _ ≤ ∑ o ∈ O, ∑ x ∈ deep o, t x := by
          refine Finset.sum_le_sum fun o _ => ?_
          rw [Finset.sum_ite_mem]
          exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
            fun x _ _ => ht0 x
      _ ≤ O.card * (ε / 4 * (h : ℝ) ^ 2) := by
          rw [← nsmul_eq_mul]
          exact Finset.sum_le_card_nsmul _ _ _ hsquare
      _ ≤ Z.card * (ε / 4 * (h : ℝ) ^ 2) := by
          gcongr
  have hside : (h : ℝ) ≤ 2 * ((h - 2 * u : ℕ) : ℝ) := by
    exact_mod_cast (show h ≤ 2 * (h - 2 * u) by omega)
  have hpos : (0 : ℝ) < ((h - 2 * u : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < h - 2 * u by omega)
  have hsq : (h : ℝ) ^ 2 ≤ 4 * ((h - 2 * u : ℕ) : ℝ) ^ 2 := by
    nlinarith [hside, (Nat.cast_nonneg h : (0 : ℝ) ≤ h)]
  refine le_of_mul_le_mul_left (hcount.trans ?_) (pow_pos hpos 2)
  have := mul_le_mul_of_nonneg_left hsq (show (0 : ℝ) ≤ Z.card * (ε / 4) by positivity)
  linarith

end SigmaModel
