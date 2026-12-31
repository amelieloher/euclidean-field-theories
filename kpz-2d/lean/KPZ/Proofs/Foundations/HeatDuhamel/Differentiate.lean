module

public import KPZ.Defs.StationaryLinear
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean
import KPZ.Proofs.Foundations.Weight.Lattice
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Differentiation of parameter integrals with a common spatial derivative bound. -/

public noncomputable section

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace KPZ.Foundations.HeatDuhamel

theorem integral_iteratedFDeriv {T : Type*} [MeasurableSpace T]
    {μ : Measure T} {F : T → Plane → ℝ} {M : T → ℝ} {j : ℕ}
    (hM : Integrable M μ)
    (hMeas : ∀ (i : ℕ), i ≤ j → ∀ x,
      AEStronglyMeasurable (fun r => iteratedFDeriv ℝ i (F r) x) μ)
    (hBound : ∀ᵐ r ∂μ, ContDiff ℝ (j : ℕ∞) (F r) ∧
      ∀ i ≤ j, ∀ x, ‖iteratedFDeriv ℝ i (F r) x‖ ≤ M r) :
    ContDiff ℝ (j : ℕ∞) (fun x => ∫ r, F r x ∂μ) ∧
      ∀ i ≤ j, ∀ x, iteratedFDeriv ℝ i (fun x => ∫ r, F r x ∂μ) x =
        ∫ r, iteratedFDeriv ℝ i (F r) x ∂μ := by
  let G (i : ℕ) (x : Plane) := ∫ r, iteratedFDeriv ℝ i (F r) x ∂μ
  have hInt (i : ℕ) (hi : i ≤ j) (x : Plane) :
      Integrable (fun r => iteratedFDeriv ℝ i (F r) x) μ :=
    hM.mono' (hMeas i hi x) (hBound.mono fun r hr => hr.2 i hi x)
  have hc (i : ℕ) (hi : i ≤ j) : Continuous (G i) := by
    apply continuous_of_dominated
    · exact fun x => hMeas i hi x
    · exact fun x => hBound.mono fun r hr => hr.2 i hi x
    · exact hM
    · exact hBound.mono fun r hr => hr.1.continuous_iteratedFDeriv (by exact_mod_cast hi)
  have hd (i : ℕ) (hi : i < j) (x : Plane) :
      HasFDerivAt (G i)
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (i + 1) => Plane) ℝ
          (G (i + 1) x)) x := by
    let L := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (i + 1) => Plane) ℝ
    have hcomm : (∫ r, L (iteratedFDeriv ℝ (i + 1) (F r) x) ∂μ) = L (G (i + 1) x) := by
      unfold G
      exact ContinuousLinearEquiv.integral_comp_comm (𝕜 := ℝ)
        (E := Plane [×(i + 1)]→L[ℝ] ℝ) (F := Plane →L[ℝ] Plane [×i]→L[ℝ] ℝ)
        L.toContinuousLinearEquiv (fun r => iteratedFDeriv ℝ (i + 1) (F r) x)
    change HasFDerivAt (G i) (L (G (i + 1) x)) x
    rw [← hcomm]
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F' := fun y r => L (iteratedFDeriv ℝ (i+1) (F r) y))
      (s := Set.univ) (by simp) (Filter.Eventually.of_forall (hMeas i hi.le))
      (hInt i hi.le x) ?_ ?_ hM ?_
    · exact L.continuous.comp_aestronglyMeasurable (hMeas (i+1) hi x)
    · exact hBound.mono fun r hr y _ => by
        rw [L.norm_map]
        exact hr.2 (i+1) hi y
    · refine hBound.mono fun r hr y _ => ?_
      rw [← show fderiv ℝ (iteratedFDeriv ℝ i (F r)) y =
        L (iteratedFDeriv ℝ (i+1) (F r) y) from congrFun fderiv_iteratedFDeriv y]
      exact ((hr.1.differentiable_iteratedFDeriv (by exact_mod_cast hi)) y).hasFDerivAt
  have he (i : ℕ) (hi : i ≤ j) :
      iteratedFDeriv ℝ i (fun x => ∫ r, F r x ∂μ) = G i := by
    induction i with
    | zero =>
        funext x
        rw [iteratedFDeriv_zero_eq_comp]
        simp only [Function.comp_apply, G, iteratedFDeriv_zero_eq_comp]
        exact (ContinuousLinearEquiv.integral_comp_comm
          (continuousMultilinearCurryFin0 ℝ Plane ℝ).symm.toContinuousLinearEquiv
          (μ := μ) (fun r => F r x)).symm
    | succ i ih =>
        rw [iteratedFDeriv_succ_eq_comp_left, ih (Nat.le_of_succ_le hi)]
        funext x
        rw [Function.comp_apply, (hd i hi x).fderiv, LinearIsometryEquiv.symm_apply_apply]
  refine ⟨contDiff_nat_iff_continuous_differentiable.mpr ⟨?_, ?_⟩,
    fun i hi x => congrFun (he i hi) x⟩
  · intro i hi
    rw [he i hi]
    exact hc i hi
  · intro i hi
    rw [he i hi.le]
    exact fun x => (hd i hi x).differentiableAt

theorem iterated_enorm_le_spatialCnNorm {j i : ℕ} (hi : i ≤ j)
    (f : Plane → ℝ) (x : Plane) :
    ‖iteratedFDeriv ℝ i f x‖ₑ ≤ spatialCnNorm j f :=
  (le_iSup (fun y => ‖iteratedFDeriv ℝ i f y‖ₑ) x).trans
    (le_iSup (fun k : Fin (j+1) => ⨆ y, ‖iteratedFDeriv ℝ (k : ℕ) f y‖ₑ) ⟨i, Nat.lt_succ_of_le hi⟩)

theorem iterated_periodic {l : ℝ≥0∞} {f : Plane → ℝ} (hf : IsPeriodic l f)
    (i : ℕ) (a : Plane) (ha : a ∈ lattice l) (x : Plane) :
    iteratedFDeriv ℝ i f (x + a) = iteratedFDeriv ℝ i f x := by
  rw [← iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := f) i a x, funext (hf a ha)]

theorem spatialCnNorm_lt_top {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤)
    {j : ℕ} {f : Plane → ℝ} (hf : ContDiff ℝ (j : ℕ∞) f) (hp : IsPeriodic l f) :
    spatialCnNorm j f < ⊤ := by
  have hb (i : Fin (j+1)) : ∃ K : ℝ, ∀ x, ‖iteratedFDeriv ℝ (i : ℕ) f x‖ ≤ K := by
    have hc := hf.continuous_iteratedFDeriv (m := (i : ℕ))
      (by exact_mod_cast Nat.le_of_lt_succ i.isLt)
    obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : Plane) l.toReal).exists_bound_of_continuousOn
      hc.continuousOn
    refine ⟨K, fun x => ?_⟩
    have hx : torusRep l x ∈ Metric.closedBall (0 : Plane) l.toReal := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact Tools.norm_torusRep_le hl hlt x
    have he := iterated_periodic hp (i : ℕ) (torusRep l x - x)
      (WeightAux.torusRep_sub_mem l x) x
    rw [show x + (torusRep l x - x) = torusRep l x by abel] at he
    rw [← he]
    exact hK _ hx
  classical
  choose K hK using hb
  refine lt_of_le_of_lt (b := ENNReal.ofReal (∑ i, max 0 (K i))) ?_ ENNReal.ofReal_lt_top
  unfold spatialCnNorm
  refine iSup_le fun i => iSup_le fun x => ?_
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal ((hK i x).trans ((le_max_right _ _).trans
    (Finset.single_le_sum (fun k _ => le_max_left 0 (K k)) (Finset.mem_univ i))))

theorem norm_iterated_le_toReal {j i : ℕ} (hi : i ≤ j) {f : Plane → ℝ}
    (hf : spatialCnNorm j f < ⊤) (x : Plane) :
    ‖iteratedFDeriv ℝ i f x‖ ≤ (spatialCnNorm j f).toReal := by
  simpa only [toReal_enorm] using ENNReal.toReal_mono hf.ne
    (iterated_enorm_le_spatialCnNorm hi f x)

end KPZ.Foundations.HeatDuhamel
