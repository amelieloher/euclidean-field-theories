module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasurePi

/-! Independence of finite families under weak convergence of their joint laws
(Step 4 of the proof of Theorem 11.1). -/

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace KPZ

/-- Eventual independence of the coordinates of a finite product survives convergence
in distribution of the joint random element. -/
public theorem iIndepFun_of_tendstoInDistribution_finite
    {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, TopologicalSpace (E i)] [∀ i, PolishSpace (E i)]
    [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {Ω' : Type*} [MeasurableSpace Ω']
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Q : Measure Ω'} [IsProbabilityMeasure Q]
    {X : ∀ n, Ω n → (∀ i, E i)} {Y : Ω' → (∀ i, E i)}
    (h : TendstoInDistribution X atTop Y P Q)
    (hIndep : ∀ᶠ n in atTop, iIndepFun (fun i ω => X n ω i) (P n)) :
    iIndepFun (fun i ω => Y ω i) Q := by
  have hm (n : ℕ) (i : ι) : AEMeasurable (fun ω => X n ω i) (P n) :=
    (measurable_pi_apply i).comp_aemeasurable (h.forall_aemeasurable n)
  have hm' (i : ι) : AEMeasurable (fun ω => Y ω i) Q :=
    (measurable_pi_apply i).comp_aemeasurable h.aemeasurable_limit
  let μ (n : ℕ) (i : ι) : ProbabilityMeasure (E i) :=
    ⟨(P n).map (fun ω => X n ω i), by have := (hm n i); infer_instance⟩
  let ν (i : ι) : ProbabilityMeasure (E i) :=
    ⟨Q.map (fun ω => Y ω i), by have := (hm' i); infer_instance⟩
  have hMarginals : Tendsto μ atTop (𝓝 ν) :=
    tendsto_pi_nhds.2 fun i => (h.continuous_comp (continuous_apply i)).tendsto
  have hProd := ProbabilityMeasure.continuous_pi.continuousAt.tendsto.comp hMarginals
  have hEq : (fun n => ProbabilityMeasure.pi (μ n)) =ᶠ[atTop]
      (fun n => (⟨(P n).map (X n),
        by have := h.forall_aemeasurable n; infer_instance⟩ :
          ProbabilityMeasure (∀ i, E i))) := by
    filter_upwards [hIndep] with n hn
    apply Subtype.ext
    exact (hn.map_fun_eq_pi_map (hm n)).symm
  have hUnique := tendsto_nhds_unique h.tendsto (hProd.congr' hEq)
  exact (iIndepFun_iff_map_fun_eq_pi_map hm').2 (congrArg Subtype.val hUnique)

end KPZ
