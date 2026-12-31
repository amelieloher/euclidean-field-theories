module

public import SigmaModel.Proofs.Spin.Covariance.VectorTransfer
public import SigmaModel.Proofs.Spin.Covariance.ReadoutDerivative
public import SigmaModel.Proofs.Spin.Covariance.WindowMoments
public import SigmaModel.Proofs.Tools.TorusDist.Distance

/-! L3706. A local derivative majorant lifts to the true period with its
inverse-square weight. -/

public section

namespace SigmaModel.SpinCovarianceProof

open Bg MeasureTheory SpinPredictionBounds SpinErrorFieldsBounds
open scoped ENNReal

/-- Push a derivative majorant through an injective lifted window. -/
theorem lifted_derivative_majorant {G : Type} [Fintype G] [DecidableEq G]
    [AddCommGroup G] {n : ℕ} {S : Finset Lattice}
    (T : Periods G) (μ : Measure (Config G n)) (o : S)
    (F : (S → Amb n) → Tensor n 1) (hF : SpinCOne F)
    (A : ℝ) (hA : 0 ≤ A) (hinj : Set.InjOn T.proj S)
    (D : DerivativeMajorant (μ.map (spinRestrict T S)) F
      (fun y => A/(1+euclNorm (y.1-o.1))^2)) :
    Nonempty (DerivativeMajorant μ (fun v => F (fun y => v (T.proj y.1)))
      (fun y => A/(1+T.dist (T.proj o.1) y)^2)) := by
  classical
  let ι := fun y : S => T.proj y.1
  let m := fun y : G => fun q : Config G n =>
    ∑ s ∈ Finset.univ.filter (fun s : S => ι s = y), D.major s (spinRestrict T S q)
  have hmp := lift_measurePreserving T S μ
  refine ⟨⟨m,fun y q => Finset.sum_nonneg fun s _ => D.nonneg s _,?_,?_,?_⟩⟩
  · intro y q
    exact siteDeriv_readout_le ι F q (SpinGrouped.cOne_diff hF (q ∘ ι))
      (fun s => D.major s (spinRestrict T S q)) (fun s => D.nonneg s _)
      (fun s => D.derivative s _) y
  · intro y
    refine integrable_finsetSum _ (fun s _ => ?_)
    exact (integrable_map_measure (D.integrable s).aestronglyMeasurable
      hmp.measurable.aemeasurable).1 (D.integrable s)
  · intro y
    have hi (s : S) : Integrable (fun q => D.major s (spinRestrict T S q)) μ :=
      (integrable_map_measure (D.integrable s).aestronglyMeasurable
        hmp.measurable.aemeasurable).1 (D.integrable s)
    change (∫ q, ∑ s ∈ Finset.univ.filter (fun s : S => ι s = y),
      D.major s (spinRestrict T S q) ∂μ) ≤ _
    rw [integral_finsetSum _ (fun s _ => hi s)]
    have h (s : S) : (∫ q, D.major s (spinRestrict T S q) ∂μ) ≤
        A/(1+euclNorm (s.1-o.1))^2 := by
      rw [← integral_map hmp.measurable.aemeasurable (D.integrable s).aestronglyMeasurable]
      exact D.bound s
    refine (Finset.sum_le_sum (fun s _ => h s)).trans ?_
    by_cases hy : ∃ s : S, ι s = y
    · obtain ⟨s,hs⟩ := hy
      have he : Finset.univ.filter (fun s : S => ι s = y) = {s} := by
        ext v
        simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
        constructor
        · intro hv
          apply Subtype.ext
          exact hinj v.2 s.2 (hv.trans hs.symm)
        · rintro rfl
          exact hs
      rw [he,Finset.sum_singleton,← hs]
      have hd := ObsTorus.dist_sub_le T o.1 s.1
      rw [show o.1-s.1 = -(s.1-o.1) by abel,ObsTorus.euclNorm_neg] at hd
      have hd₀ := Tools.dist_nonneg T (T.proj o.1) (ι s)
      exact div_le_div_of_nonneg_left hA (by positivity)
        (pow_le_pow_left₀ (by linarith : 0 ≤ 1+T.dist (T.proj o.1) (ι s)) (by linarith) 2)
    · have he : Finset.univ.filter (fun s : S => ι s = y) = ∅ := by
        ext s
        simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.notMem_empty,iff_false]
        exact fun h => hy ⟨s,h⟩
      rw [he,Finset.sum_empty]
      positivity

end SigmaModel.SpinCovarianceProof
