module

public import SigmaModel.Statements.Range.Weighted
public import SigmaModel.Proofs.Point.HeatPlane.Proof

/-! RelaxModelOffSupport, P2:L6567–6586 and L7452, L7490–7491.
Use the conditional estimate on the full finite torus and the plane estimate. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel

open Bg FormCalc

local instance {t w n : ℕ} (μ : Measure (Config (Site t w) n)) (S : Set (Site t w)) :
    CompleteSpace (partialGraph μ S) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

private theorem graphHeat_congr {ι : Type*} [MeasurableSpace ι] {n : ℕ}
    {μ : Measure (Config ι n)}
    (G H : Submodule ℂ (WithLp 2 (FunL2 μ × FormL2 μ)))
    [G.HasOrthogonalProjection] [H.HasOrthogonalProjection] (e : G = H) (t : ℝ) :
    graphHeat G t = graphHeat H t := by
  subst H
  rfl

private theorem rate_mono {a b t s : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (ht : 0 ≤ t) (hs : 0 ≤ s) :
    a * Real.exp (a * t) * s ≤ b * Real.exp (b * t) * s :=
  mul_le_mul_of_nonneg_right
    (mul_le_mul hab (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hab ht))
      (Real.exp_nonneg _) (ha.trans hab)) hs

theorem RelaxModelOffSupport.proof : RelaxModelOffSupport.Stmt := by
  classical
  obtain ⟨C, hC, hfinite⟩ := HeatPlane.conditional_bound RangeConditionalHeat.proof
  obtain ⟨D, hD, hplane⟩ := RangeHeatPlane.proof
  let K := max (4 * C) D
  have hK : 0 < K := hD.trans_le (le_max_right _ _)
  refine ⟨K, hK, ?_⟩
  intro n R hn hR β hβ μ _ hμ A f hf U hU α t hα ha ht
  have hclosed := PartialGraphClosed.proof n R R (by omega) β μ hμ
  rcases hR with rfl | hR
  · obtain ⟨d, hd, hb⟩ := hplane n hn β hβ μ hμ A α t hα ha ht f hf
    have hG : Spectrum.IsClosedGraph (gradGraph μ) := hclosed.1 ▸ (hclosed.2 Set.univ).1
    have hdif : WithLp.toLp 2 ((0 : FunL2 μ), U t - d) ∈ gradGraph μ := by
      simpa only [← WithLp.toLp_sub, Prod.mk_sub_mk, sub_self] using
        (gradGraph μ).sub_mem (hU.2 t ht) hd
    rw [sub_eq_zero.mp (hG.single_valued _ hdif)]
    exact hb.trans (ENNReal.ofReal_le_ofReal (rate_mono (by positivity)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hβ.le)
        (sq_nonneg α)) ht.le (sq_nonneg _)))
  · let : NeZero R := ⟨by omega⟩
    have he : partialGraph μ ((Finset.univ : Finset (Site R R)) : Set _) =
        gradGraph μ := by simpa only [Finset.coe_univ] using hclosed.1
    have hp : WithLp.toLp 2
        (graphHeat (partialGraph μ ((Finset.univ : Finset (Site R R)) : Set _)) t f,
          U t) ∈ partialGraph μ ((Finset.univ : Finset (Site R R)) : Set _) := by
      rw [graphHeat_congr _ _ he, he]
      exact hU.2 t ht
    have hb := hfinite n R R hn (Or.inr hR) (Or.inr hR) β hβ μ hμ A
      Finset.univ (Finset.subset_univ _) α t hα ht f (U t) hf hp
    have habs := Real.abs_exp_sub_one_le (show |α| ≤ 1 by rwa [abs_of_nonneg hα])
    rw [abs_of_nonneg hα] at habs
    have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
    rw [sq_abs, mul_pow] at hsq
    norm_num at hsq
    have hrate : C * β * (Real.exp α - 1) ^ 2 ≤ K * β * α ^ 2 := by
      calc
        _ ≤ (C * β) * (4 * α ^ 2) := mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = (4 * C) * β * α ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left _ _) hβ.le) (sq_nonneg α)
    exact hb.trans (ENNReal.ofReal_le_ofReal
      (rate_mono (by positivity) hrate ht.le (sq_nonneg _)))

end SigmaModel
