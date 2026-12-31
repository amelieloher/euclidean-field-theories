module

public import Phi44.Proofs.Foundations.GPPS.Limit.BareUnion
public import Phi44.Proofs.Foundations.GPPS.Limit.OrientedSpin

/-! # Mixing and invariance for exact bare current cylinders -/

open Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace Phi44.Proofs.GPPSLimit

open GPPS

private theorem oriented_weight_nonneg (E : Finset (Site × Fin 4)) (n : Current (Option Site)) :
    0 ≤ orientedWeight E n := by
  unfold orientedWeight
  exact Finset.prod_nonneg fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _)

public theorem bare_atoms_shift_invariant
    (he : GPPSCurrentExpansion.Stmt) (hm : GibbsMoments.Stmt)
    (hext : ExtremalMeasures.Stmt) (hfkg : FKGContinuous.Stmt)
    (hGG : GriffithsGinibre.Stmt) (hf : FreeStateExists.Stmt)
    {g : ℝ} (hg : 0 < g) (lam : ℝ) {γ : Measure Field} (hγ : IsLargestTemperedGibbs g lam γ)
    {ρ : TanglingFamily} (hρ : IsTanglingLimit g lam ρ) {P : Measure (TangledPair Site)}
    (hP : IsMixedCurrentLimit g lam ρ P) (E : Finset (Site × Fin 4))
    {n m : Current (Option Site)}
    (hn : ∀ e, n e ≠ 0 → e ∈ E.image positiveBond)
    (hm' : ∀ e, m e ≠ 0 → e ∈ E.image positiveBond) (a : Site) :
    P (shiftTangled a ⁻¹' orientedAtom E n m) = P (orientedAtom E n m) := by
  unfold orientedAtom
  rw [oriented_atom_preimage, (mixed_limit_oriented_atom_data he hm hext hfkg hf hg lam hγ hρ hP
    (shiftBonds a E) _ _ (shifted_assignment_supported a hn) (shifted_assignment_supported a hm')).1,
    (mixed_limit_oriented_atom_data he hm hext hfkg hf hg lam hγ hρ hP E n m hn hm').1]
  have hinv := ((hext g hg lam).2.2.2.1 γ hγ).1
  simp only [orientedWeight_shift, orientedTest_shift, oriented_test_plus_shift hinv,
    oriented_test_free_shift hm hGG hf hg lam]

public theorem bare_atoms_mixing
    (he : GPPSCurrentExpansion.Stmt) (hm : GibbsMoments.Stmt)
    (hext : ExtremalMeasures.Stmt) (hfkg : FKGContinuous.Stmt)
    (hGG : GriffithsGinibre.Stmt) (hf : FreeStateExists.Stmt)
    {g : ℝ} (hg : 0 < g) (lam : ℝ) {γ : Measure Field} (hγ : IsLargestTemperedGibbs g lam γ)
    {ρ : TanglingFamily} (hρ : IsTanglingLimit g lam ρ) {P : Measure (TangledPair Site)}
    (hP : IsMixedCurrentLimit g lam ρ P) (E F : Finset (Site × Fin 4))
    {n₁ n₂ m₁ m₂ : Current (Option Site)}
    (hn₁ : ∀ e, n₁ e ≠ 0 → e ∈ E.image positiveBond)
    (hn₂ : ∀ e, n₂ e ≠ 0 → e ∈ F.image positiveBond)
    (hm₁ : ∀ e, m₁ e ≠ 0 → e ∈ E.image positiveBond)
    (hm₂ : ∀ e, m₂ e ≠ 0 → e ∈ F.image positiveBond) :
    Tendsto (fun a : Site => P (orientedAtom E n₁ m₁ ∩ shiftTangled a ⁻¹' orientedAtom F n₂ m₂))
      cofinite (𝓝 (P (orientedAtom E n₁ m₁) * P (orientedAtom F n₂ m₂))) := by
  classical
  let ν := freeState g lam
  let B (μ : Measure Field) (E : Finset (Site × Fin 4)) (n : Current (Option Site)) :=
    orientedWeight E n * ∫ φ, orientedTest E n φ ∂μ
  let J (μ : Measure Field) (n m : Current (Option Site)) (a : Site) :=
    (orientedWeight E n * orientedWeight F m) *
      ∫ φ, orientedTest E n φ * orientedTest F m (shiftField a φ) ∂μ
  have H (μ : Measure Field) (n m : Current (Option Site))
      (hs : ∀ a, (∫ φ, orientedTest F m (shiftField a φ) ∂μ) = ∫ φ, orientedTest F m φ ∂μ)
      (hcov : Tendsto (fun a : Site => spinCov μ (orientedTest E n)
        (orientedTest F m ∘ shiftField a)) cofinite (𝓝 0)) :
      Tendsto (J μ n m) cofinite (𝓝 (B μ E n * B μ F m)) := by
    have H' := (hcov.add_const ((∫ φ, orientedTest E n φ ∂μ) * ∫ φ, orientedTest F m φ ∂μ)).const_mul
      (orientedWeight E n * orientedWeight F m)
    have heq (a : Site) : spinCov μ (orientedTest E n) (orientedTest F m ∘ shiftField a) +
        (∫ φ, orientedTest E n φ ∂μ) * ∫ φ, orientedTest F m φ ∂μ =
           ∫ φ, orientedTest E n φ * orientedTest F m (shiftField a φ) ∂μ := by
      simp only [spinCov, Function.comp_apply, hs, sub_add_cancel]
    simpa only [heq, J, B, zero_add, mul_mul_mul_comm] using H'
  have hinv := ((hext g hg lam).2.2.2.1 γ hγ).1
  have hp := H γ n₁ n₂ (oriented_test_plus_shift hinv F n₂)
    (oriented_test_plus_covariance he hm hext hfkg hg lam hγ E F n₁ n₂)
  have ht := H ν m₁ m₂ (oriented_test_free_shift hm hGG hf hg lam F m₂)
    (oriented_test_free_covariance hm hGG hf hg lam E F m₁ m₂)
  have hp' := (ENNReal.continuous_ofReal.tendsto _).comp hp
  have ht' := (ENNReal.continuous_ofReal.tendsto _).comp ht
  have hpq := ENNReal.Tendsto.mul hp' (Or.inr ENNReal.ofReal_ne_top) ht' (Or.inr ENNReal.ofReal_ne_top)
  obtain ⟨hl, hnE, hmE⟩ := mixed_limit_oriented_atom_data he hm hext hfkg hf hg lam hγ hρ hP E n₁ m₁ hn₁ hm₁
  obtain ⟨hr, hnF, hmF⟩ := mixed_limit_oriented_atom_data he hm hext hfkg hf hg lam hγ hρ hP F n₂ m₂ hn₂ hm₂
  have hpE : 0 ≤ B γ E n₁ := mul_nonneg (oriented_weight_nonneg _ _) hnE
  have hfE : 0 ≤ B ν E m₁ := mul_nonneg (oriented_weight_nonneg _ _) hmE
  change P (orientedAtom E n₁ m₁) = ENNReal.ofReal (B γ E n₁) * ENNReal.ofReal (B ν E m₁) at hl
  change P (orientedAtom F n₂ m₂) = ENNReal.ofReal (B γ F n₂) * ENNReal.ofReal (B ν F m₂) at hr
  rw [hl, hr, mul_mul_mul_comm, ← ENNReal.ofReal_mul hpE, ← ENNReal.ofReal_mul hfE]
  apply hpq.congr'
  filter_upwards [eventually_disjoint_shiftBonds E F] with a ha
  have hn := shifted_assignment_supported a hn₂
  have hm' := shifted_assignment_supported a hm₂
  have hpre : shiftTangled a ⁻¹' orientedAtom F n₂ m₂ =
      orientedAtom (shiftBonds a F) (translatedAssignment a n₂) (translatedAssignment a m₂) :=
    oriented_atom_preimage a F n₂ m₂
  simp only [Function.comp_apply]
  rw [hpre, oriented_atom_union ha hn₁ hn hm₁ hm']
  have hv := (mixed_limit_oriented_atom_data he hm hext hfkg hf hg lam hγ hρ hP
    (E ∪ shiftBonds a F) _ _ (oriented_support_add hn₁ hn) (oriented_support_add hm₁ hm')).1
  change P (orientedAtom (E ∪ shiftBonds a F) (n₁ + translatedAssignment a n₂)
    (m₁ + translatedAssignment a m₂)) = _ at hv
  rw [hv, oriented_weight_union ha hn₁ hn, oriented_weight_union ha hm₁ hm', orientedWeight_shift,
    orientedWeight_shift]
  simp only [oriented_test_union ha hn₁ hn, oriented_test_union ha hm₁ hm', orientedTest_shift, J, ν]

end Phi44.Proofs.GPPSLimit
