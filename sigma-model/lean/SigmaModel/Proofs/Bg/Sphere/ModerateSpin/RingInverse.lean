module

public import SigmaModel.Proofs.Bg.Sphere.Moderate.AmbientJets
public import Mathlib.Analysis.Analytic.IteratedFDeriv

/-!
# ModerateRingInverse

The smooth inverse rule for the moving-frame operations at L3883–L3892
and L4016. To bound a jet, translate the input by left multiplication with
the inverse at the point, then use the derivatives of inversion at the unit.
-/

public section

namespace SigmaModel.Bg

open ContinuousLinearMap


private theorem normInverseJetAtOne
    {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R] (i : ℕ) :
    ‖iteratedFDeriv ℝ i (Ring.inverse : R → R) 1‖ ≤ i.factorial * max 1 ‖(1 : R)‖ := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · have hz : iteratedFDeriv ℝ i (Ring.inverse : R → R) 1 = 0 := by
      ext x
      exact Subsingleton.elim _ _
    rw [hz, norm_zero]
    positivity
  have hs : HasFPowerSeriesOnBall (Ring.inverse : R → R)
      (alternatingGeometricSeries ℝ R) 1 1 := by
    convert (hasFPowerSeriesOnBall_inverse_one_add ℝ R).comp_sub (1 : R) using 1
    · funext x
      congr 1
      abel
    · simp
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro v
  rw [hs.iteratedFDeriv_eq_sum_of_completeSpace, mul_assoc]
  calc
    _ ≤ ∑ σ : Equiv.Perm (Fin i), max 1 ‖(1 : R)‖ * ∏ j, ‖v j‖ := by
      refine norm_sum_le_of_le _ fun σ _ => ?_
      refine ((alternatingGeometricSeries ℝ R i).le_opNorm (fun j => v (σ j))).trans ?_
      rw [show (∏ j, ‖v (σ j)‖) = ∏ j, ‖v j‖ from Equiv.prod_comp σ (fun j => ‖v j‖)]
      exact mul_le_mul_of_nonneg_right (alternatingGeometricSeries_apply_norm_le ℝ R i)
        (Finset.prod_nonneg fun j _ => norm_nonneg (v j))
    _ = _ := by simp [Fintype.card_perm]

private theorem normRingInverseJet
    {E R : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R] (r : ℕ) :
    ∀ {U : Set E} {f : E → R} {v : E} {A D : ℝ},
      IsOpen U → v ∈ U → ContDiffOn ℝ ((⊤ : ENat) : WithTop ENat) f U →
      (∀ y ∈ U, IsUnit (f y)) → 1 ≤ A → 1 ≤ D →
      ‖Ring.inverse (f v)‖ ≤ A →
      (∀ i ≤ r, ‖iteratedFDerivWithin ℝ i f U v‖ ≤ D) →
      ‖iteratedFDerivWithin ℝ r (fun y => Ring.inverse (f y)) U v‖ ≤
        (r.factorial : ℝ) ^ 2 * A * (A * D) ^ (r + 1) := by
  intro U f v A D hU hv hf hu hA hD ha hJets
  let P : Set R := {x | IsUnit x}
  have hP : IsOpen P := Units.isOpen
  have hs : ContDiffOn ℝ ((⊤ : ENat) : WithTop ENat) (Ring.inverse : R → R) P := by
    rintro _ ⟨u, rfl⟩
    exact (contDiffAt_ringInverse ℝ u).contDiffWithinAt
  let a := Ring.inverse (f v)
  let L := mul ℝ R a
  let B := (mul ℝ R).flip a
  let g := L ∘ f
  have hg : ContDiffOn ℝ ((⊤ : ENat) : WithTop ENat) g U := L.contDiff.comp_contDiffOn hf
  have hmap : Set.MapsTo g U P := fun y hy => (hu v hv).ringInverse.mul (hu y hy)
  have hv1 : g v = 1 := Ring.inverse_mul_cancel _ (hu v hv)
  have hnL : ‖L‖ ≤ A := (opNorm_mul_apply_le ℝ R a).trans ha
  have hnB : ‖B‖ ≤ A := by
    refine B.opNorm_le_bound (zero_le_one.trans hA) fun x => ?_
    exact (norm_mul_le x a).trans (mul_comm ‖x‖ ‖a‖ ▸
      mul_le_mul_of_nonneg_right ha (norm_nonneg x))
  have hgj i (hi : i ≤ r) : ‖iteratedFDerivWithin ℝ i g U v‖ ≤ A * D :=
    (L.norm_iteratedFDerivWithin_comp_left (hf v hv) hU.uniqueDiffOn hv (by simp)).trans
      (mul_le_mul hnL (hJets i hi) (norm_nonneg _) (zero_le_one.trans hA))
  have hAD : 1 ≤ A * D := one_le_mul_of_one_le_of_one_le hA hD
  have hone : ‖(1 : R)‖ ≤ A * D := by
    simpa [hv1] using hgj 0 (Nat.zero_le r)
  have hInv : ‖iteratedFDerivWithin ℝ r (Ring.inverse ∘ g) U v‖ ≤
      r.factorial * (r.factorial * (A * D)) * (A * D) ^ r := by
    refine norm_iteratedFDerivWithin_comp_le hs hg (by simp) hP.uniqueDiffOn hU.uniqueDiffOn
      hmap hv (fun i hi => ?_) (fun i hi hir => (hgj i hir).trans
        (le_self_pow₀ (one_le_mul_of_one_le_of_one_le hA hD) (Nat.ne_of_gt hi)))
    rw [hv1, iteratedFDerivWithin_of_isOpen i hP (isUnit_one : (1 : R) ∈ P)]
    exact (normInverseJetAtOne i).trans (mul_le_mul
      (by exact_mod_cast Nat.factorial_le hi) (max_le hAD hone) (by positivity) (by positivity))
  have heq : Set.EqOn (fun y => Ring.inverse (f y)) (B ∘ (Ring.inverse ∘ g)) U := by
    intro y hy
    change Ring.inverse (f y) = Ring.inverse (a * f y) * a
    rw [Ring.inverse_mul (Or.inr (hu y hy)), Ring.inverse_mul_cancel_right _ _
      (hu v hv).ringInverse]
  rw [iteratedFDerivWithin_congr heq hv]
  refine (B.norm_iteratedFDerivWithin_comp_left ((hs.comp hg hmap) v hv)
    hU.uniqueDiffOn hv (by simp)).trans ?_
  exact (mul_le_mul hnB hInv (norm_nonneg _) (zero_le_one.trans hA)).trans_eq
    (by rw [pow_succ]; ring)

theorem ModerateRingInverse.proof : ModerateRingInverse.Stmt := by
  intro T O V R _ _ _ _ _ b U hb hU F k hF hu hInverse
  refine ⟨fun o t v hv => ?_, fun r => ?_⟩
  · obtain ⟨u, he⟩ := hu o t v hv
    have h := contDiffAt_ringInverse (n := ((⊤ : ENat) : WithTop ENat)) ℝ u
    rw [he] at h
    exact h.comp_contDiffWithinAt v (hF.1 o t v hv)
  · obtain ⟨d, hd⟩ := ModerateProof.ambientUpTo hb hF r
    refine ⟨k + (k + d) * (r + 1), fun o => ?_⟩
    obtain ⟨C, hC, hCd⟩ := hd o
    obtain ⟨K, hK⟩ := hInverse o
    let M := max 1 K
    have hM : 1 ≤ M := le_max_left _ _
    have hfact : 0 < (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
    refine ⟨(r.factorial : ℝ) ^ 2 * M * (M * C) ^ (r + 1),
      mul_pos (mul_pos (pow_pos hfact _) (zero_lt_one.trans_le hM))
        (pow_pos (mul_pos (zero_lt_one.trans_le hM) (zero_lt_one.trans_le hC)) _),
      fun t v hv => ?_⟩
    have hbase (i : ℕ) := one_le_pow₀ (hb t) (n := i)
    refine (normRingInverseJet r (hU t) hv (hF.1 o t) (hu o t)
      (one_le_mul_of_one_le_of_one_le hM (hbase k))
      (one_le_mul_of_one_le_of_one_le hC (hbase d))
      ((hK t v hv).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (zero_le_one.trans (hbase k)))) (hCd t v hv)).trans_eq ?_
    simp only [mul_pow, ← pow_mul, pow_succ]
    ring

end SigmaModel.Bg
