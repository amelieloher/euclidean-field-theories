module

public import SigmaModel.Proofs.Bg.Laws.Kernel.Markov

/-!
# CondLawDisintegration and CondDistribBridge
The exterior marginal and the explicit Gibbs kernel give the joint law
(L239–L246, L4685–L4710).

-/

public section

open MeasureTheory ProbabilityTheory

namespace SigmaModel.Bg

private theorem measurable_exterior {n t w : ℕ} (Q : Finset (Site t w)) :
    Measurable (exterior Q : Config (Site t w) n → _) :=
  Measurable.of_eval fun x => measurable_pi_apply (x : Site t w)

theorem CondLawDisintegration.proof : CondLawDisintegration.Stmt := by
  intro n t w hn β Q
  obtain ⟨κ, hκ, hκe⟩ := CondLawKernel.proof n t w hn β Q
  obtain ⟨U, hU, hUe⟩ := CondUpdateKernel.proof n t w hn β Q
  refine ⟨κ, hκ, hκe, fun μ _ hμ => ?_⟩
  have hx : Measurable (exterior Q : Config (Site t w) n → _) := measurable_exterior Q
  have hr : Measurable (Q.restrict : Config (Site t w) n → Config Q n) :=
    Finset.measurable_restrict Q
  have hj : Measurable fun q : Config (Site t w) n => (exterior Q q, Q.restrict q) := hx.prodMk hr
  have hUf : condUpdate β Q = (U : Config (Site t w) n → Measure (Config (Site t w) n)) := by
    funext η; exact (hUe η).symm
  refine Measure.ext_prod_iff.mpr ?_
  intro s u hs hu
  rw [Measure.compProd_apply_prod hs hu, Measure.map_apply hj (hs.prod hu),
    setLIntegral_map hs (κ.measurable_coe hu) hx]
  simp only [hκe]
  conv_rhs => rw [← hμ, hUf, Measure.bind_apply (hj (hs.prod hu)) U.aemeasurable]
  rw [← lintegral_indicator (hx hs)]
  refine lintegral_congr fun η => ?_
  rw [hUe, condUpdate, Measure.map_apply (continuous_glue Q η).measurable (hj (hs.prod hu))]
  have e1 : ∀ q : Config Q n, exterior Q (glue Q q η) = exterior Q η := by
    intro q; funext x; simp [exterior, glue, x.2]
  have e2 : ∀ q : Config Q n, Q.restrict (glue Q q η) = q := by
    intro q; funext x; simp [glue]
  by_cases hη : exterior Q η ∈ s
  · rw [Set.indicator_of_mem (by exact hη)]
    congr 1; ext q; simp [e1, e2, hη]
  · rw [Set.indicator_of_notMem (by exact hη)]
    symm
    have hempty : (fun q => glue Q q η) ⁻¹'
        ((fun q => (exterior Q q, Q.restrict q)) ⁻¹' (s ×ˢ u)) = ∅ := by
      ext q
      simp [e1, hη]
    rw [hempty]
    simp

theorem CondDistribBridge.proof : CondDistribBridge.Stmt := by
  intro n t w hn β μ _ Q hμ
  let : Nonempty (Config Q n) := (nonempty_of_isProbabilityMeasure μ).map Q.restrict
  obtain ⟨κ, hκ, he, hj⟩ := CondLawDisintegration.proof n t w hn β Q
  have hx : Measurable (exterior Q : Config (Site t w) n → _) := measurable_exterior Q
  have hr : Measurable (Q.restrict : Config (Site t w) n → Config Q n) :=
    Finset.measurable_restrict Q
  have ha := condDistrib_ae_eq_of_measure_eq_compProd_of_measurable hx hr (hj μ hμ).symm
  filter_upwards [ae_of_ae_map hx.aemeasurable ha] with q hq
  exact hq.trans (he q)

end SigmaModel.Bg
