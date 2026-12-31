module

public import SigmaModel.Proofs.Mob.RadialReduction.ProductDivergence
public import SigmaModel.Proofs.Mob.RadialReduction.Average

/-!
# Averaged products of separated predictions
L5222–L5236. The weak product identity and the site budgets are used on the
actual joint law, before averaging translates and contracting tensor indices.
-/

public section

namespace SigmaModel.MobRadialReduction

open MeasureTheory Bg
open scoped ENNReal NNReal

/-- The scalar coordinate of a product of separated predictions, averaged over translates. -/
theorem averaged_product_defect (p : ℝ≥0) (hp : 2 ≤ p) :
    ∃ C : ℝ, 0 < C ∧
      open Classical in
      ∀ {V G I J : Type} [TopologicalSpace V] [MeasurableSpace V]
        [OpensMeasurableSpace V] [Fintype G] {n : ℕ},
      ∀ (μ : Measure (Config G n × V)) [IsProbabilityMeasure μ]
        (π : V → Measure (Config G n)),
      (∀ h : Config G n × V → ℝ, Integrable h μ →
        (∫ q, h q ∂μ) = ∫ v, (∫ q, h (q,v) ∂π v) ∂μ.map Prod.snd) →
      ∀ (s : Finset I), 0 < s.card →
      ∀ (S : I → Finset G) (J₀ : I → Finset J)
        (F : I → J → (G → Amb n) → ℝ) (Q : I → J → V → ℝ)
        (U : I → J → Config G n × V → G → Amb n)
        (err : I → J → Config G n × V → ℝ)
        (a : I → J → G → ℝ) (e : I → J → ℝ) (A B E M : ℝ),
      0 ≤ A → 0 ≤ B → 0 ≤ E → 0 ≤ M →
      (∀ x ∈ s, ∀ j ∈ J₀ x, SpinCOne (F x j)) →
      (∀ x ∈ s, ∀ j ∈ J₀ x, StronglyMeasurable (Q x j)) →
      (∀ x ∈ s, ∀ j ∈ J₀ x, StronglyMeasurable (U x j)) →
      (∀ x ∈ s, ∀ j ∈ J₀ x, ∀ q : Config G n, |F x j (ambientConfig q)| ≤ 1) →
      (∀ x ∈ s, ∀ j ∈ J₀ x, ∀ v, |Q x j v| ≤ 1) →
      (∀ x ∈ s, ∀ j ∈ J₀ x, ∀ v, SpinWeakDivergence (π v) (fun q => U x j (q,v))
        (fun q => F x j (ambientConfig q)-Q x j v-err x j (q,v))) →
      (∀ x ∈ s, ∀ j ∈ J₀ x, ∀ q y, ‖U x j q y‖ ≤ a x j y) →
      (∀ x ∈ s, ∀ j ∈ J₀ x, 0 ≤ e x j ∧ SpinLpLe μ p (err x j) (e x j)) →
      (∀ x ∈ s, ∀ i ∈ J₀ x, ∀ j ∈ J₀ x, i ≠ j → ∀ q : Config G n, ∀ v,
        fderiv ℝ (F x j) (ambientConfig q) (U x i (q,v)) = 0) →
      (∀ x ∈ s, ∑ j ∈ J₀ x, e x j ≤ E) →
      (∀ x ∈ s, ∀ y, ∑ j ∈ J₀ x, a x j y ≤ if y ∈ S x then A else 0) →
      (∀ x ∈ s, ∀ (q : Config G n) y,
        ∑ j ∈ J₀ x, (spinSiteDeriv (F x j) q y).toReal ≤ if y ∈ S x then B else 0) →
      (∑ y : G, ((s.filter fun x => y ∈ S x).card : ℝ)^2 ≤ (s.card : ℝ)*M^2) →
      eLpNorm (fun q : Config G n × V => (s.card : ℝ)⁻¹ *
        ∑ x ∈ s, ((∏ j ∈ J₀ x, F x j (ambientConfig q.1)) - ∏ j ∈ J₀ x, Q x j q.2))
        (p : ℝ≥0∞) μ ≤ ENNReal.ofReal (C*(Real.sqrt (A*B)*M/Real.sqrt s.card + E)) := by
  classical
  obtain ⟨C,hC,havg⟩ := averaged_defect p hp
  refine ⟨C,hC,?_⟩
  intro V G I J _ _ _ _ n μ _ π hFub s hs S J₀ F Q U err a e A B E M hA hB hE hM
    hc hQ hU hf hq hw ha he hzero heSum haSum hderSum hcount
  have hp' : 1 ≤ p := (by norm_num : (1:ℝ≥0) ≤ 2).trans hp
  let D := fun x (q : G → Amb n) (v : V) =>
    (∏ j ∈ J₀ x, F x j q) - ∏ j ∈ J₀ x, Q x j v
  have hProd x (hx : x ∈ s) := product_weak_defect hp' (J₀ x) (F x) (Q x) (U x)
    (err x) (a x) (e x) (hc x hx) (hQ x hx) (hU x hx) (hf x hx) (hq x hx)
    (hw x hx) (ha x hx) (he x hx) (hzero x hx)
  choose U' err' hU' herr' hweak' hfield' using hProd
  let U₁ := fun x => if hx : x ∈ s then U' x hx else 0
  let er := fun x => if hx : x ∈ s then err' x hx else 0
  have hFc x (hx : x ∈ s) := SpinCOne.prod (J₀ x) (F x) (hc x hx)
  have hDiff x (hx : x ∈ s) v : SpinCOne (fun q => D x q v) := by
    obtain ⟨W,hW,hsmooth,hmem⟩ := hFc x hx
    exact ⟨W,hW,hsmooth.sub contDiff_const.contDiffOn,hmem⟩
  have hdeq x (hx : x ∈ s) (q : Config G n) v :
      fderiv ℝ (fun q => D x q v) (ambientConfig q) =
        fderiv ℝ (fun q => ∏ j ∈ J₀ x, F x j q) (ambientConfig q) := by
    exact ((SpinGrouped.cOne_diff (hFc x hx) q).hasFDerivAt.sub_const _).fderiv
  have hcont x (hx : x ∈ s) :
      Continuous (fun q : Config G n × V => fderiv ℝ (fun v => D x v q.2)
        (ambientConfig q.1)) := by
    simp_rw [hdeq x hx]
    exact (SpinGrouped.cOne_fderiv_continuous (hFc x hx)).comp continuous_fst
  have hmem x (hx : x ∈ s) :
      MemLp (fun q : Config G n × V => D x (ambientConfig q.1) q.2)
        (p : ℝ≥0∞) μ := by
    have hm : StronglyMeasurable (fun q : Config G n × V => D x (ambientConfig q.1) q.2) := by
      apply StronglyMeasurable.sub
      · exact (SpinPredictionBounds.continuous_config (hFc x hx)).stronglyMeasurable
          |>.comp_measurable measurable_fst
      · have hq' (j : J) (hj : j ∈ J₀ x) :
            StronglyMeasurable (fun q : Config G n × V => Q x j q.2) :=
          (hQ x hx j hj).comp_measurable measurable_snd
        convert Finset.stronglyMeasurable_prod (J₀ x) hq' using 1
        ext q
        simp
    refine MemLp.of_bound hm.aestronglyMeasurable 2 (ae_of_all _ fun q => ?_)
    have h₁ : |∏ j ∈ J₀ x, F x j (ambientConfig q.1)| ≤ 1 := by
      rw [Finset.abs_prod]
      exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun j hj => hf x hx j hj q.1)
    have h₂ : |∏ j ∈ J₀ x, Q x j q.2| ≤ 1 := by
      rw [Finset.abs_prod]
      exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun j hj => hq x hx j hj q.2)
    exact (norm_sub_le _ _).trans (by
      simpa only [Real.norm_eq_abs, show (1:ℝ)+1=2 by norm_num] using add_le_add h₁ h₂)
  apply havg μ π hFub s hs S D U₁ er A B E M hA hB hE hM hDiff hcont hmem
  · intro x hx
    simpa [U₁,hx] using hU' x hx
  · intro x hx v
    simpa [U₁,er,hx,D] using hweak' x hx v
  · intro x hx
    exact ⟨by simpa [er,hx] using (herr' x hx).1,
      by simpa [er,hx] using (herr' x hx).2.trans (ENNReal.ofReal_le_ofReal (heSum x hx))⟩
  · intro x hx y
    have hA' : 0 ≤ if y ∈ S x then A else 0 := by split <;> positivity
    have hB' : 0 ≤ if y ∈ S x then B else 0 := by split <;> positivity
    constructor
    · have hEq : U₁ x = U' x hx := dite_eq_left hx
      have hm : StronglyMeasurable (U₁ x) := by rw [hEq]; exact hU' x hx
      apply SpinGrouped.lp_bound ((continuous_apply y).stronglyMeasurable.comp_measurable
        hm.measurable) hA' hp'
      intro q
      exact (by simpa [U₁,hx] using hfield' x hx q y :
        ‖U₁ x q y‖ ≤ ∑ j ∈ J₀ x, a x j y).trans (haSum x hx y)
    · apply SpinGrouped.lp_bound
        ((SpinGrouped.siteDeriv_measurable (D x) (hcont x hx) y).stronglyMeasurable)
        hB' hp'
      intro q
      rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
      have heq : spinSiteDeriv (fun z => D x z q.2) q.1 y =
          spinSiteDeriv (fun z => ∏ j ∈ J₀ x, F x j z) q.1 y := by
        unfold spinSiteDeriv
        simp only [hdeq x hx]
      rw [heq]
      exact (product_siteDeriv_le (J₀ x) (F x) (hc x hx) (hf x hx) q.1 y).trans
        (hderSum x hx q.1 y)
  · exact hcount

end SigmaModel.MobRadialReduction
