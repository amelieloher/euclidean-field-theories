module

public import Phi44Eps.Proofs.S1112.Point.Lattice
import Phi44Eps.Proofs.S1112.Point.Riemann
import Phi44Eps.Proofs.S1112.Covariance.Critical

/-!
# The covariance of the averages of the critical field

Paper `paper/phi44eps.tex`, lines 4172–4175: `E[Φ_R(q)Φ_R(q')] = R⁻⁶ ∑_{y,z} q(y/R) q(z/R) R^{3-α} G_∞(x+z-y)`, written in the coordinates of the basis `v₁, v₂, v₃` (`integral_test_mul`).
-/

public section

open MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.PointRate

theorem pi_count : (Measure.pi fun _ : Fin 3 => (Measure.count : Measure ℤ)) = Measure.count := by
  refine Measure.ext_iff_singleton.2 fun a => ?_
  rw [Measure.pi_singleton, Measure.count_singleton]
  simp

/-- A finite sum over the sites, in other coordinates. -/
private theorem integral_equiv (e : (Fin 3 → ℤ) ≃ Site) (S : Finset Site) {f : Site → ℝ} (hf : ∀ x ∉ S, f x = 0) :
    ∫ k, f (e k) ∂(Measure.pi fun _ : Fin 3 => (Measure.count : Measure ℤ)) = ∑ x ∈ S, f x := by
  rw [pi_count, (integral_count_eq_sum (S.map e.symm.toEmbedding) fun k hk => hf _ fun h => hk (Finset.mem_map.2 ⟨e k, h, by simp⟩)).2, Finset.sum_map]
  simp

private theorem scaledSite_add (R : ℝ) (x y : Site) : scaledSite R (x + y) = scaledSite R x + scaledSite R y := by
  rw [scaledSite, scaledSite, scaledSite, ← smul_add]
  congr 1
  ext a
  simp [siteToSpace]

theorem integral_test_mul {ε : ℝ} {g : ℝ≥0∞} (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hg : 0 < g) {R : ℝ} (hR : 1 ≤ R) {n : ℕ} (x : Site) (hq : IsCc (test n))
    (hq' : IsCc fun y => test n (y - scaledSite R x)) :
    ∫ φ, rescaledField ε R (test n) φ * rescaledField ε R (fun y => test n (y - scaledSite R x)) φ ∂criticalLaw ε g =
      ∫ k, (∏ i, latticeWeight R n (k i)) * ∫ l, (∏ i, latticeWeight R n (l i)) * (R ^ (3 - alphaExp ε) * twoPoint (criticalLaw ε g) (x - combine k + combine l))
        ∂(Measure.pi fun _ : Fin 3 => Measure.count) ∂(Measure.pi fun _ : Fin 3 => Measure.count) := by
  classical
  have hR0 : 0 < R := by linarith
  set q' : Space → ℝ := fun y => test n (y - scaledSite R x) with hq'def
  obtain ⟨A, -, hA⟩ := LimitCov.exists_radius hq
  obtain ⟨B, -, hB⟩ := LimitCov.exists_radius hq'
  let S : Finset Site := (LimitCov.finite_ball hR0 A).toFinset ∪ (LimitCov.finite_ball hR0 B).toFinset
  have hS (y : Site) (hy : y ∉ S) : unitSource ε R (test n) y = 0 := by
    have : A < ‖scaledSite R y‖ := by
      by_contra h
      exact hy (Finset.mem_union_left _ (by simpa using h))
    rw [unitSource, hA _ this, mul_zero]
  have hS' (y : Site) (hy : y ∉ S) : unitSource ε R q' y = 0 := by
    have : B < ‖scaledSite R y‖ := by
      by_contra h
      exact hy (Finset.mem_union_right _ (by simpa using h))
    rw [unitSource, hB _ this, mul_zero]
  rw [LimitCov.integral_rescaled_mul hε hg hR hq hq', LimitCov.integral_latticeCorr ε hR0 (LimitCov.critical_twoPoint_nonneg hε hg) hq hq' hS hS']
  have hprod (k : Fin 3 → ℤ) : ∏ i, latticeWeight R n (k i) = R⁻¹ ^ 3 * test n (scaledSite R (combine k)) := by
    simp only [latticeWeight, scaledSite_combine, test_blend, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hpow : R ^ (-((3 + alphaExp ε) / 2)) * R ^ (-((3 + alphaExp ε) / 2)) = R⁻¹ ^ 3 * R⁻¹ ^ 3 * R ^ (3 - alphaExp ε) := by
    rw [← Real.rpow_add hR0, inv_pow, ← Real.rpow_natCast R 3, ← Real.rpow_neg hR0.le, ← Real.rpow_add hR0, ← Real.rpow_add hR0]
    congr 1
    push_cast
    ring
  have h1 (y : Site) : ∑ z ∈ S, unitSource ε R (test n) y * twoPoint (criticalLaw ε g) (z - y) * unitSource ε R q' z =
      R⁻¹ ^ 3 * test n (scaledSite R y) * ∫ l, (∏ i, latticeWeight R n (l i)) * (R ^ (3 - alphaExp ε) * twoPoint (criticalLaw ε g) (x - y + combine l)) ∂(Measure.pi fun _ : Fin 3 => Measure.count) := by
    rw [← integral_equiv (combineEquiv.trans (Equiv.addLeft x)) S fun z hz => by rw [hS' z hz, mul_zero], ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun l => ?_)
    have e1 : (combineEquiv.trans (Equiv.addLeft x)) l = x + combine l := rfl
    have e2 : q' (scaledSite R (x + combine l)) = test n (scaledSite R (combine l)) := by
      simp only [hq'def, scaledSite_add, add_sub_cancel_left]
    simp only [e1, hprod, unitSource, e2]
    rw [show x + combine l - y = x - y + combine l by abel]
    linear_combination (test n (scaledSite R y) * twoPoint (criticalLaw ε g) (x - y + combine l) * test n (scaledSite R (combine l))) * hpow
  rw [Finset.sum_congr rfl fun y _ => h1 y, ← integral_equiv combineEquiv S fun y hy => ?_]
  · refine integral_congr_ae (ae_of_all _ fun k => ?_)
    have e1 : combineEquiv k = combine k := rfl
    simp only [e1, hprod]
  · have h2 : test n (scaledSite R y) = 0 := (mul_eq_zero.1 (hS y hy)).resolve_left (Real.rpow_pos_of_pos hR0 _).ne'
    rw [h2, mul_zero, zero_mul]

end Phi44Eps.Proofs.PointRate
