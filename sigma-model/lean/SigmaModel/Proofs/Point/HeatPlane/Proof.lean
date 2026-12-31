module

public import SigmaModel.Proofs.Point.HeatPlane.ConditionalBound
public import SigmaModel.Proofs.Point.Limit.Geometry
public import SigmaModel.Proofs.Point.ConditionalHeat.Closed.RangeConditionalHeat
public import SigmaModel.Proofs.Point.ConditionalHeat.Closed.RangeHeatApproximation

/-!
# RangeHeatPlane (L7452, L7490–L7491)

Exhaust the plane with finite conditional heat gradients. The weighted norm is lower
semicontinuous for unweighted L² convergence, by the almost-everywhere subsequence lemma.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace SigmaModel.HeatPlane

open FormCalc Bg

private theorem collar_exhaustion (A : Finset (Site 0 0)) :
    ∀ k : ℕ, ∃ I : Finset (Site 0 0), RangeCollar A I ((k : ℝ) + 1) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (PointLimit.eventually_centered_collar A)
  intro k
  let j := N + 2 * (k + 1)
  obtain ⟨hsub, hdist⟩ := hN j (by dsimp [j]; omega)
  refine ⟨_, hsub, ?_⟩
  intro x hx y hy hboundary
  have h := hdist x hx y hy hboundary
  have hj : (k : ℝ) + 1 ≤ (1 / 4 : ℝ) * (2 * (j : ℝ) + 1) := by
    dsimp [j]
    push_cast
    linarith [show (0 : ℝ) ≤ N by positivity]
  exact hj.trans h

private theorem gradient_unique {n : ℕ} {μ : Measure (Config (Site 0 0) n)}
    (hG : Spectrum.IsClosedGraph (gradGraph μ)) (f : FunL2 μ) (d e : FormL2 μ)
    (hd : WithLp.toLp 2 (f, d) ∈ gradGraph μ)
    (he : WithLp.toLp 2 (f, e) ∈ gradGraph μ) : d = e := by
  have hh : WithLp.toLp 2 ((0 : FunL2 μ), d - e) ∈ gradGraph μ := by
    simpa only [← WithLp.toLp_sub, Prod.mk_sub_mk, sub_self] using
      (gradGraph μ).sub_mem hd he
  exact sub_eq_zero.mp (hG.single_valued _ hh)

private theorem rescale_rate {C β α τ : ℝ} (hC : 0 ≤ C) (hβ : 0 ≤ β)
    (hα : 0 ≤ α) (ha : α ≤ 1) (hτ : 0 ≤ τ) (s : ℝ) (hs : 0 ≤ s) :
    let K := C * β * (Real.exp α - 1) ^ 2
    let K' := (4 * C) * β * α ^ 2
    K * Real.exp (K * τ) * s ≤ K' * Real.exp (K' * τ) * s := by
  intro K K'
  have habs := Real.abs_exp_sub_one_le (show |α| ≤ 1 by rwa [abs_of_nonneg hα])
  rw [abs_of_nonneg hα] at habs
  have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
  rw [sq_abs, mul_pow] at hsq
  norm_num at hsq
  have hK : K ≤ K' := by
    dsimp [K, K']
    nlinarith only [mul_le_mul_of_nonneg_left hsq (mul_nonneg hC hβ)]
  have hK' : 0 ≤ K' := by dsimp [K']; positivity
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul hK (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hK hτ))
      (Real.exp_nonneg _) hK') hs

end SigmaModel.HeatPlane

namespace SigmaModel

open FormCalc Bg HeatPlane

/-- The weighted plane estimate by exhaustion with conditional heat gradients. -/
theorem RangeHeatPlane.proof : RangeHeatPlane.Stmt := by
  obtain ⟨C, hC, hbound⟩ := conditional_bound RangeConditionalHeat.proof
  refine ⟨4 * C, by positivity, ?_⟩
  intro n hn β hβ μ _ hμ A α τ hα ha hτ f hf
  obtain ⟨ε, _, hεlim, happrox⟩ := RangeHeatApproximation.proof β τ hβ hτ
  choose I hI using collar_exhaustion A
  have h (k : ℕ) := happrox n 0 0 hn (Or.inl rfl) (Or.inl rfl) μ hμ A (I k)
    ((k : ℝ) + 1) (by linarith [show (0 : ℝ) ≤ k by positivity]) (hI k) f hf
  choose D DI hD hDI hclose using h
  let d := D 0
  have hPC := PartialGraphClosed.proof n 0 0 (by omega) β μ hμ
  have hG : Spectrum.IsClosedGraph (gradGraph μ) := hPC.1 ▸ (hPC.2 Set.univ).1
  have heq (k : ℕ) : D k = d :=
    gradient_unique hG (heat μ τ f) (D k) d (hD k) (hD 0)
  have hlim : Tendsto DI atTop (𝓝 d) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine squeeze_zero (g := fun k : ℕ => ε ((k : ℝ) + 1) * ‖f‖)
      (fun _ => norm_nonneg _) ?_ ?_
    · intro k
      rw [← heq k]
      exact hclose k
    · have ht : Tendsto (fun k : ℕ => (k : ℝ) + 1) atTop atTop :=
        tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
      simpa using (hεlim.comp ht).mul_const ‖f‖
  refine ⟨d, hD 0, ?_⟩
  let K := C * β * (Real.exp α - 1) ^ 2
  have hweighted (k : ℕ) :
      rangeWeightedNorm (fun x => rangeWeight A α x - 1) (DI k) ^ 2 ≤
        ENNReal.ofReal (K * Real.exp (K * τ) * ‖f‖ ^ 2) :=
    hbound n 0 0 hn (Or.inl rfl) (Or.inl rfl) β hβ μ hμ A (I k) (hI k).1
      α τ hα hτ f (DI k) hf (hDI k)
  exact (weighted_sq_le_of_tendsto _ d DI hlim _ hweighted).trans
    (ENNReal.ofReal_le_ofReal (rescale_rate hC.le hβ.le hα ha hτ.le _ (sq_nonneg _)))

end SigmaModel
