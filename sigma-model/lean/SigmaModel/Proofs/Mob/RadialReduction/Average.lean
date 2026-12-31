module

public import SigmaModel.Proofs.Spin.Grouped.EnergySum

/-!
# Averaged product defects
L5222–L5236. The scalar weak-divergence estimate on the joint law,
with the support multiplicities of the translates retained explicitly.
-/

public section

namespace SigmaModel.MobRadialReduction

open MeasureTheory Bg
open scoped ENNReal NNReal

/-- L5229–L5235 with separate field and derivative budgets, before inserting
the geometric estimates for the number of occurrences of each site. -/
theorem averaged_defect (p : ℝ≥0) (hp : 2 ≤ p) :
    ∃ C : ℝ, 0 < C ∧
      open Classical in
      ∀ {V G I : Type} [TopologicalSpace V] [MeasurableSpace V]
        [OpensMeasurableSpace V] [Fintype G] {n : ℕ},
      ∀ (μ : Measure (Config G n × V)) [IsProbabilityMeasure μ]
        (π : V → Measure (Config G n)),
      (∀ h : Config G n × V → ℝ, Integrable h μ →
        (∫ q, h q ∂μ) = ∫ v, (∫ q, h (q,v) ∂π v) ∂μ.map Prod.snd) →
      ∀ (s : Finset I), 0 < s.card →
      ∀ (S : I → Finset G) (D : I → (G → Amb n) → V → ℝ)
        (U : I → Config G n × V → G → Amb n)
        (err : I → Config G n × V → ℝ) (A B E Q : ℝ),
      0 ≤ A → 0 ≤ B → 0 ≤ E → 0 ≤ Q →
      (∀ x ∈ s, ∀ v, SpinCOne (fun q => D x q v)) →
      (∀ x ∈ s, Continuous (fun q : Config G n × V =>
        fderiv ℝ (fun v => D x v q.2) (ambientConfig q.1))) →
      (∀ x ∈ s, MemLp (fun q : Config G n × V => D x (ambientConfig q.1) q.2)
        (p : ℝ≥0∞) μ) →
      (∀ x ∈ s, StronglyMeasurable (U x)) →
      (∀ x ∈ s, ∀ v, SpinWeakDivergence (π v) (fun q => U x (q,v))
        (fun q => D x (ambientConfig q) v - err x (q,v))) →
      (∀ x ∈ s, SpinLpLe μ p (err x) E) →
      (∀ x ∈ s, ∀ y, SpinLpLe μ p (fun q => U x q y) (if y ∈ S x then A else 0) ∧
        SpinLpLe μ p (fun q => (spinSiteDeriv (fun v => D x v q.2) q.1 y).toReal)
          (if y ∈ S x then B else 0)) →
      (∑ y : G, ((s.filter fun x => y ∈ S x).card : ℝ)^2 ≤ (s.card : ℝ)*Q^2) →
      eLpNorm (fun q : Config G n × V =>
        (s.card : ℝ)⁻¹ * ∑ x ∈ s, D x (ambientConfig q.1) q.2) (p : ℝ≥0∞) μ ≤
        ENNReal.ofReal (C*(Real.sqrt (A*B)*Q/Real.sqrt s.card + E)) := by
  classical
  obtain ⟨C,hC,henergy⟩ := SpinGrouped.energy_sum p hp
  refine ⟨C,hC,?_⟩
  intro V G I _ _ _ _ n μ _ π hFub s hs S D U err A B E Q hA hB hE hQ
    hc hcont hD hU hw he hsite hcount
  have hnonneg (x : I) (y : G) (t : ℝ) (ht : 0 ≤ t) :
      0 ≤ if y ∈ S x then t else 0 := by split <;> first | assumption | exact le_rfl
  have h := henergy μ π hFub s D U err (fun x y => if y ∈ S x then A else 0)
    (fun x y => if y ∈ S x then B else 0) (fun _ => E) hc hcont hD hU hw
    (fun x hx => ⟨hE,he x hx⟩)
    (fun x hx y => ⟨hnonneg x y A hA,hnonneg x y B hB,hsite x hx y⟩)
  have hsum (t : ℝ) (y : G) :
      (∑ x ∈ s, if y ∈ S x then t else 0) = (s.filter fun x => y ∈ S x).card * t := by
    rw [← Finset.sum_filter]
    simp
  simp_rw [hsum] at h
  have hprod : (∑ y : G, ((s.filter fun x => y ∈ S x).card : ℝ)*A *
        (((s.filter fun x => y ∈ S x).card : ℝ)*B)) =
      (A*B)*∑ y : G, ((s.filter fun x => y ∈ S x).card : ℝ)^2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    ring
  rw [hprod] at h
  have hroot : Real.sqrt ((A*B) * ∑ y : G, ((s.filter fun x => y ∈ S x).card : ℝ)^2) ≤
      Real.sqrt (A*B) * Real.sqrt s.card * Q := by
    refine (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hcount (mul_nonneg hA hB))).trans_eq ?_
    rw [Real.sqrt_mul (mul_nonneg hA hB), Real.sqrt_mul (Nat.cast_nonneg _),
      Real.sqrt_sq hQ]
    ring
  have hn : 0 < (s.card : ℝ) := by exact_mod_cast hs
  change eLpNorm ((s.card : ℝ)⁻¹ • (fun q : Config G n × V =>
    ∑ x ∈ s, D x (ambientConfig q.1) q.2)) (p : ℝ≥0∞) μ ≤ _
  rw [eLpNorm_const_smul, Real.enorm_of_nonneg (inv_nonneg.mpr hn.le)]
  refine (mul_le_mul_right h _).trans ?_
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hn.le)]
  apply ENNReal.ofReal_le_ofReal
  simp only [Finset.sum_const, nsmul_eq_mul]
  calc
    _ ≤ (s.card : ℝ)⁻¹ * (C*(Real.sqrt (A*B)*Real.sqrt s.card*Q + s.card*E)) := by
      gcongr
    _ = _ := by
      have hn' := Real.sqrt_pos.mpr hn
      have heq := Real.sq_sqrt hn.le
      field_simp
      generalize Real.sqrt (s.card : ℝ) = t at heq ⊢
      rw [← heq]
      ring

end SigmaModel.MobRadialReduction
