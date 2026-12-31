module

public import Phi44Eps.Statements.Foundations.FndA.Torus
import Phi44Eps.Proofs.Foundations.RiemannSums.Zone
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Riemann sums with the singularity of the infrared bound

Proof of `Phi44Eps.SingularRiemannSum.Stmt` (paper line 1097). On the unit torus `1/ω(p) ≤ ‖t‖^{-α}` for `t = p/(2π) mod 1`, and `‖t‖^{-α}` is integrable since
`α < 3`. If the corner `r ≠ 0` of a cell of side `1/N` is not the origin, then `‖r‖ ≥ 1/N`, hence `‖t‖ ≤ 2‖r‖` in its cell. So the step function whose integral is
the Riemann sum is dominated by `C ‖t‖^{-α}` for every `N`, and dominated convergence applies.
-/

open MeasureTheory Filter
open scoped Topology

namespace Phi44Eps.Proofs

open Phi44Eps.Proofs.Fourier Phi44Eps.Proofs.RiemannSums

private theorem norm_sq_le_lapSymbol (p : Space) : ‖momentumQuotient p‖ ^ 2 ≤ lapSymbol p := by
  have hterm (i : Fin 3) : 8 * ‖momentumQuotient p i‖ ^ 2 ≤ 1 - Real.cos (p i) := by
    rw [momentumQuotient, UnitAddCircle.norm_eq]
    let x := p i / (2 * Real.pi)
    let y := x - round x
    have hy : |y| ≤ 1 / 2 := abs_sub_round x
    have hcos : Real.cos (p i) = Real.cos (2 * Real.pi * y) := by
      have hx : 2 * Real.pi * y = p i - round x * (2 * Real.pi) := by
        have : 2 * Real.pi * x = p i := mul_div_cancel₀ _ Real.two_pi_pos.ne'
        rw [← this]
        ring
      rw [hx, Real.cos_sub_int_mul_two_pi]
    have hpi := Real.pi_pos
    have h := Real.cos_le_one_sub_mul_cos_sq (x := 2 * Real.pi * y) (by
      rw [abs_mul, abs_of_pos Real.two_pi_pos]
      nlinarith)
    have he : 2 / Real.pi ^ 2 * (2 * Real.pi * y) ^ 2 = 8 * |y| ^ 2 := by
      rw [sq_abs]
      field_simp
      ring
    rw [he, ← hcos] at h
    change 8 * |y| ^ 2 ≤ _
    linarith
  have hsum (i : Fin 3) : ‖momentumQuotient p i‖ ^ 2 ≤ lapSymbol p := by
    have h1 : 1 - Real.cos (p i) ≤ ∑ k, (1 - Real.cos (p k)) :=
      Finset.single_le_sum (f := fun k => 1 - Real.cos (p k)) (fun k _ => sub_nonneg.mpr (Real.cos_le_one _)) (Finset.mem_univ i)
    unfold lapSymbol
    nlinarith [hterm i, sq_nonneg ‖momentumQuotient p i‖]
  refine (Real.le_sqrt (norm_nonneg _) (lapSymbol_nonneg p)).mp ?_
  exact (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i => Real.le_sqrt_of_sq_le (hsum i)

private theorem lapSymbol_eq_zero {p : Space} (h : momentumQuotient p = 0) : lapSymbol p = 0 := by
  obtain ⟨ℓ, hℓ, -⟩ := exists_lapSymbol_lift
  have h0 : momentumQuotient 0 = 0 := by
    funext i
    simp [momentumQuotient]
  rw [← hℓ, h, ← h0, hℓ]
  simp [lapSymbol]

private theorem inv_latticeSymbol_nonneg (ε : ℝ) (p : Space) : 0 ≤ (latticeSymbol ε p)⁻¹ :=
  inv_nonneg.mpr (Real.rpow_nonneg (lapSymbol_nonneg p) _)

/-- The infrared bound `1/ω ≤ ‖t‖^{-α}` on the unit torus. At the origin both sides are zero in Lean. -/
private theorem inv_latticeSymbol_le {ε : ℝ} (hε : 0 ≤ ε) (p : Space) :
    (latticeSymbol ε p)⁻¹ ≤ ‖momentumQuotient p‖ ^ (-alphaExp ε) := by
  have hα : 0 < alphaExp ε := by unfold alphaExp; linarith
  by_cases h : momentumQuotient p = 0
  · rw [latticeSymbol, lapSymbol_eq_zero h, Real.zero_rpow (by linarith), inv_zero]
    exact Real.rpow_nonneg (norm_nonneg _) _
  · have hpos : 0 < ‖momentumQuotient p‖ := norm_pos_iff.mpr h
    rw [Real.rpow_neg hpos.le]
    refine inv_anti₀ (Real.rpow_pos_of_pos hpos _) ?_
    calc
      ‖momentumQuotient p‖ ^ alphaExp ε = (‖momentumQuotient p‖ ^ 2) ^ (alphaExp ε / 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le]
        congr 1
        push_cast
        ring
      _ ≤ _ := Real.rpow_le_rpow (sq_nonneg _) (norm_sq_le_lapSymbol p) (by linarith)

private theorem norm_le_of_mem_zone {p : Space} (hp : p ∈ brillouinZone) : ‖p‖ ≤ 4 * Real.pi * ‖momentumQuotient p‖ := by
  have hpi := Real.pi_pos
  have hi (i : Fin 3) : |p i| ≤ 2 * Real.pi * ‖momentumQuotient p‖ := by
    have h1 : |p i / (2 * Real.pi)| ≤ |(1 : ℝ)| / 2 := by
      rw [abs_div, abs_of_pos Real.two_pi_pos, abs_one, div_le_iff₀ Real.two_pi_pos]
      have : |p i| ≤ Real.pi := abs_le.mpr (hp i)
      linarith
    have h2 : ‖momentumQuotient p i‖ = |p i| / (2 * Real.pi) := by
      rw [momentumQuotient, (AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).mpr h1, abs_div, abs_of_pos Real.two_pi_pos]
    have h3 := norm_le_pi_norm (momentumQuotient p) i
    rw [h2, div_le_iff₀ Real.two_pi_pos] at h3
    linarith
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [EuclideanSpace.real_norm_sq_eq]
  have h (i : Fin 3) : p i ^ 2 ≤ (2 * Real.pi * ‖momentumQuotient p‖) ^ 2 := sq_le_sq' (abs_le.mp (hi i)).1 (abs_le.mp (hi i)).2
  calc
    ∑ i, p i ^ 2 ≤ ∑ _i : Fin 3, (2 * Real.pi * ‖momentumQuotient p‖) ^ 2 := Finset.sum_le_sum fun i _ => h i
    _ ≤ _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      nlinarith [sq_nonneg (2 * Real.pi * ‖momentumQuotient p‖)]

/-- `‖t‖^{-α}` is integrable on the three-dimensional unit torus for `0 < α < 3`. -/
private theorem integrable_norm_rpow {α : ℝ} (hα0 : 0 < α) (hα : α < 3) :
    Integrable fun t : UnitAddTorus (Fin 3) => ‖t‖ ^ (-α) := by
  have hmeas : Measurable fun t : UnitAddTorus (Fin 3) => ‖t‖ ^ (-α) := continuous_norm.measurable.pow_const _
  refine (integrableOn_brillouinZone_comp_iff hmeas.aestronglyMeasurable).mp ?_
  have hdim : Module.finrank ℝ Space = 3 := by simp
  have hloc : LocallyIntegrable (fun p : Space => ‖p‖ ^ (-α)) :=
    locallyIntegrable_of_norm_le_rpow (C := 1) (α := α) (by rw [hdim]; norm_num) (by rw [hdim]; exact_mod_cast hα)
      (Eventually.of_forall fun p => by rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)])
      (continuous_norm.measurable.pow_const _).aestronglyMeasurable
  have hint := (hloc.integrableOn_isCompact isCompact_brillouinZone).const_mul ((4 * Real.pi)⁻¹ ^ (-α))
  refine Integrable.mono' hint (hmeas.comp measurable_momentumQuotient).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_brillouinZone).mpr (Eventually.of_forall fun p hp => ?_)
  have hpi : (0 : ℝ) < (4 * Real.pi)⁻¹ := by positivity
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), ← Real.mul_rpow hpi.le (norm_nonneg _)]
  by_cases h : p = 0
  · have h0 : momentumQuotient p = 0 := by
      funext i
      simp [momentumQuotient, h]
    rw [h0, h, norm_zero, norm_zero, mul_zero]
  · refine Real.rpow_le_rpow_of_nonpos (mul_pos hpi (norm_pos_iff.mpr h)) ?_ (by linarith)
    rw [inv_mul_le_iff₀ (by positivity)]
    exact norm_le_of_mem_zone hp

/-- A corner that is not the origin has the distance at least `1/N` from it. -/
private theorem inv_le_norm_gridPoint {N : ℕ} [NeZero N] {k : TorusSite N} (hk : gridPoint k ≠ 0) : (N : ℝ)⁻¹ ≤ ‖gridPoint k‖ := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hk
  have hzero : N • gridPoint k i = 0 := by
    rw [gridPoint, ← map_nsmul]
    simp
  have hfin : IsOfFinAddOrder (gridPoint k i) := isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨N, NeZero.pos N, hzero⟩
  have h1 := AddCircle.le_add_order_smul_norm_of_isOfFinAddOrder hfin hi
  have h2 : (addOrderOf (gridPoint k i) : ℝ) ≤ N := by exact_mod_cast addOrderOf_le_of_nsmul_eq_zero (NeZero.pos N) hzero
  rw [nsmul_eq_mul] at h1
  refine le_trans ?_ (norm_le_pi_norm (gridPoint k) i)
  rw [inv_le_iff_one_le_mul₀' hN]
  exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))

/-- The singular function at the corner of a cell is dominated by its value in the cell, uniformly in `N`. -/
private theorem norm_gridPoint_rpow_le {N : ℕ} [NeZero N] {α : ℝ} (hα : 0 < α) {t : UnitAddTorus (Fin 3)} (ht : t ≠ 0) :
    ‖gridPoint (cellIndex N t)‖ ^ (-α) ≤ 2 ^ α * ‖t‖ ^ (-α) := by
  have htpos : 0 < ‖t‖ := norm_pos_iff.mpr ht
  by_cases h : gridPoint (cellIndex N t) = 0
  · rw [h, norm_zero, Real.zero_rpow (by linarith)]
    positivity
  · have h1 := inv_le_norm_gridPoint h
    have h2 := norm_sub_gridPoint_le (N := N) t
    have h3 := norm_le_norm_add_norm_sub' t (gridPoint (cellIndex N t))
    calc
      _ ≤ (2⁻¹ * ‖t‖) ^ (-α) := Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
      _ = _ := by rw [Real.mul_rpow (by norm_num) htpos.le, Real.inv_rpow zero_le_two, Real.rpow_neg zero_le_two, inv_inv]

/-- **Riemann sums with the singularity of the infrared bound** (`Phi44Eps.SingularRiemannSum.Stmt`). -/
public theorem singularRiemannSum : Phi44Eps.SingularRiemannSum.Stmt := by
  intro ε hε hε1 f hf hper Ns _ hNs
  have hα0 : 0 < alphaExp ε := by unfold alphaExp; linarith
  have hα3 : alphaExp ε < 3 := by unfold alphaExp; linarith
  obtain ⟨g, hg⟩ := exists_continuous_lift hf hper
  obtain ⟨ℓ, hℓ, -⟩ := exists_lapSymbol_lift
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn g.continuous.continuousOn
  let G (t : UnitAddTorus (Fin 3)) : ℝ := g t * (ℓ t ^ (alphaExp ε / 2))⁻¹
  have hG (p : Space) : G (momentumQuotient p) = f p * (latticeSymbol ε p)⁻¹ := by
    simp only [G, hg, hℓ, latticeSymbol]
  have hbound (t : UnitAddTorus (Fin 3)) : ‖G t‖ ≤ M * ‖t‖ ^ (-alphaExp ε) := by
    obtain ⟨p, rfl⟩ := momentumQuotient_surjective t
    rw [hG, norm_mul, Real.norm_of_nonneg (inv_latticeSymbol_nonneg ε p), ← hg]
    exact mul_le_mul (hM _ (Set.mem_univ _)) (inv_latticeSymbol_le hε p) (inv_latticeSymbol_nonneg ε p)
      ((norm_nonneg _).trans (hM _ (Set.mem_univ (momentumQuotient p))))
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (Set.mem_univ _))
  have hGm : Measurable G := g.continuous.measurable.mul (ℓ.continuous.measurable.pow_const _).inv
  have hne : ∀ᵐ t : UnitAddTorus (Fin 3), t ≠ 0 := by
    have : (volume : Measure (UnitAddTorus (Fin 3))) {0} = 0 := by
      have h0 : (volume : Measure UnitAddCircle) {0} = 0 := by
        rw [← Metric.closedBall_zero, AddCircle.volume_closedBall]
        simp
      rw [← Set.univ_pi_singleton, volume_pi_pi]
      exact Finset.prod_eq_zero (Finset.mem_univ 0) h0
    exact compl_mem_ae_iff.mpr this
  have hcont {t : UnitAddTorus (Fin 3)} (ht : t ≠ 0) : ContinuousAt G t := by
    have hpos : 0 < ℓ t := by
      obtain ⟨p, rfl⟩ := momentumQuotient_surjective t
      rw [hℓ]
      exact (pow_pos (norm_pos_iff.mpr ht) 2).trans_le (norm_sq_le_lapSymbol p)
    exact g.continuous.continuousAt.mul
      ((ℓ.continuous.continuousAt.rpow_const (Or.inl hpos.ne')).inv₀ (Real.rpow_pos_of_pos hpos _).ne')
  have h := tendsto_integral_of_dominated_convergence (μ := (volume : Measure (UnitAddTorus (Fin 3))))
    (F := fun i t => G (gridPoint (cellIndex (Ns i) t))) (f := G) (fun t => M * (2 ^ alphaExp ε * ‖t‖ ^ (-alphaExp ε)))
    (fun i => (stronglyMeasurable_cellIndex fun k => G (gridPoint k)).aestronglyMeasurable)
    (((integrable_norm_rpow hα0 hα3).const_mul _).const_mul _)
    (fun i => hne.mono fun t ht => (hbound _).trans (mul_le_mul_of_nonneg_left (norm_gridPoint_rpow_le hα0 ht) hM0))
    (hne.mono fun t ht => (hcont ht).tendsto.comp (tendsto_gridPoint hNs t))
  have hint : ∫ p in brillouinZone, f p * (latticeSymbol ε p)⁻¹ = (2 * Real.pi) ^ 3 • ∫ t, G t := by
    simp_rw [← hG]
    exact setIntegral_brillouinZone_comp hGm.aestronglyMeasurable
  have hpi : (2 * Real.pi) ^ 3 ≠ 0 := pow_ne_zero _ Real.two_pi_pos.ne'
  rw [hint, smul_eq_mul, inv_pow (2 * Real.pi), inv_mul_cancel_left₀ hpi]
  refine h.congr fun i => ?_
  refine (integral_cellIndex (N := Ns i) fun k => G (gridPoint k)).trans ?_
  simp only [← momentumQuotient_torusMomentum, hG, smul_eq_mul]

end Phi44Eps.Proofs
