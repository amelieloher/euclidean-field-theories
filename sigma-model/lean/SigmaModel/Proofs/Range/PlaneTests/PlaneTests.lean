module

public import SigmaModel.Statements.Range.Tests
import SigmaModel.Proofs.Range.PlaneTests.Limits
import SigmaModel.Proofs.Model.Closable.ModelClosable

/-!
# RelaxPlaneTests, u.range.plane-pair, P2:L6462–6475

The common tests are centred by their means in the plane law. Their norms and gradient
energies are limits of those on the tori (local weak convergence). The pairing at a
positive shift is a Laplace integral of heat pairings, which converge at each time by
`PointLocalHeatLimit` (dominated convergence); at shift zero it is the covariance.
The paper's conditional wave passage (P2:L6464) is not used.
-/

public section

open MeasureTheory Filter Set
open scoped Topology

namespace SigmaModel

open RangePlaneTests

namespace RangePlaneTests

variable {n : ℕ}

/-- On all large tori the common tests are the explicit centred lifts, without wrapping. -/
private theorem eventually_torus (hn : 3 ≤ n) {a β z c C : ℝ} (hβ : 0 < β)
    {F G : LocalFun (Site 0 0) n} (hT : RelaxCommonTestPair n a β z c C F G) :
    ∀ᶠ m : ℕ in atTop, ∀ [IsProbabilityMeasure (torusLaw β (m + 3) (m + 3) n)],
      RelaxTestPair (torusLaw β (m + 3) (m + 3) n) β z c C
        (F.sites.image (toTorus (m + 3))) (G.sites.image (toTorus (m + 3)))
        (torusPair β m F (torusMean β m F)) (torusPair β m G (torusMean β m G)) ∧
      InjOn (toTorus (m + 3)) F.sites ∧ InjOn (toTorus (m + 3)) G.sites := by
  obtain ⟨_, _, _, _, htor⟩ := hT
  have hbig : ∀ᶠ m : ℕ in atTop, a * rBeta n β ≤ ((m + 3 : ℕ) : ℝ) :=
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 3)).eventually_ge_atTop _
  filter_upwards [hbig] with m hm hprob
  obtain ⟨hgeo, f, g, ht, hf, hg⟩ := @htor (m + 3) _ (by omega) hm hprob
  have hcl := (ModelClosable.proof.1 n hn β hβ).1 (m + 3) (m + 3) (by omega) (by omega)
  have e1 : f = torusPair β m F (torusMean β m F) :=
    eq_of_fst_eq hcl _ _ ht.2.2.2.2.1 (torusPair_mem β m F _)
      (Lp.ext (hf.trans (torusPair_val β m F (torusMean β m F)).symm))
  have e2 : g = torusPair β m G (torusMean β m G) :=
    eq_of_fst_eq hcl _ _ ht.2.2.2.2.2.1 (torusPair_mem β m G _)
      (Lp.ext (hg.trans (torusPair_val β m G (torusMean β m G)).symm))
  rw [e1, e2] at ht
  have hinj := injOn_of_siteDist _ hgeo
  exact ⟨ht, hinj.mono (Finset.coe_subset.2 Finset.subset_union_left),
    hinj.mono (Finset.coe_subset.2 Finset.subset_union_right)⟩

private theorem mean_zero {ι : Type*} [MeasurableSpace ι] {κ : Measure (Config ι n)}
    {A : Finset ι} {p : RangeState κ} (h : IsInvariantTest κ A p) : ∫ q, p.fst q ∂κ = 0 := by
  obtain ⟨K, _, _, _, h0, hv, _⟩ := h
  rw [integral_congr_ae hv, h0]

end RangePlaneTests

theorem RelaxPlaneTests.proof : RelaxPlaneTests.Stmt := by
  intro n hn a β z c C _ hβ _ _ _ _ F G hT μ _ hlim
  have hn0 : 0 < n := by omega
  have hprob (m : ℕ) := isProbabilityMeasure_torusLaw hn0 β (m + 3) (m + 3)
  have htorus := (eventually_torus hn hβ hT).mono fun m h => @h (hprob m)
  obtain ⟨hFne, hGne, hsep, hdiam, _⟩ := hT
  -- invariance, from one large torus
  obtain ⟨m₀, ht₀, hiF, hiG⟩ := htorus.exists
  have hFinv := planePair_invariant hn0 β m₀ μ F hiF _ _ ht₀.2.2.1
  have hGinv := planePair_invariant hn0 β m₀ μ G hiG _ _ ht₀.2.2.2.1
  have hF1 : ∀ᶠ m in atTop, ‖(torusPair β m F (torusMean β m F)).fst‖ ≤ 1 :=
    htorus.mono fun m hm => hm.1.2.2.2.2.2.2.1
  have hG1 : ∀ᶠ m in atTop, ‖(torusPair β m G (torusMean β m G)).fst‖ ≤ 1 :=
    htorus.mono fun m hm => hm.1.2.2.2.2.2.2.2.1
  refine ⟨planePair μ F (planeMean μ F), planePair μ G (planeMean μ G), hFne, hGne,
    hFinv, hGinv, planePair_mem μ F _, planePair_mem μ G _,
    planePair_norm_le hn hlim F hF1, planePair_norm_le hn hlim G hG1, hsep, hdiam, ?_, ?_⟩
  · have henergy (H : LocalFun (Site 0 0) n) :=
      hlim.tendsto_local H.sites (density H) (continuous_density H) (density_congr H)
    rw [planePair_energy, planePair_energy]
    refine le_of_tendsto ((henergy F).add (henergy G)) ?_
    filter_upwards [htorus] with m hm
    obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, hE, _⟩, hiF, hiG⟩ := hm
    rw [torusPair_energy β m F _ hiF, torusPair_energy β m G _ hiG] at hE
    exact hE
  · intro v hv hv'
    have hlimit := tendsto_pairing hn hβ hlim F G hF1 hG1 v
      (htorus.mono fun m hm => mean_zero hm.1.2.2.1) (mean_zero hFinv)
    refine ge_of_tendsto ((Complex.continuous_re.tendsto _).comp hlimit) ?_
    filter_upwards [htorus] with m hm
    exact hm.1.2.2.2.2.2.2.2.2.2.2.2 v hv hv'

end SigmaModel
