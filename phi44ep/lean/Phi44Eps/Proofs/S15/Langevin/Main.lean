module

public import Phi44Eps.Statements.S15.DynamicsStatements
import Phi44Eps.Proofs.Foundations.InteractionWeight.Noise
import Phi44Eps.Proofs.Foundations.LatticeLangevin.Path
import Phi44Eps.Proofs.Foundations.Noise.WithInitialField
import Phi44Eps.Proofs.S15.Langevin.Limit
import Phi44Eps.Proofs.S15.Langevin.NoiseLaw
import Phi44Eps.Proofs.S15.Langevin.PathSpace

/-!
# Limits of the dynamics on tori

The target is `langevinTorusLimit` (`paper/phi44eps.tex`, Proposition 15.6, Steps 1 to 3, lines 5691–5713). The solution on `ℤ³` exists for almost every path of any given noise, since the
fourth moments of the initial law are bounded; it is unique, and its law `Q` depends only on the initial law. By `tendsto_laws` it is the limit of the laws on the tori, so it is stationary
and reversible, and the correlations converge by the bound of the fourth moments.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace Phi44Eps.Proofs

open TorusLimit

/-- The equation on `ℤ³` is well posed, if one solution with the law `Q` is stationary and reversible. -/
private theorem isWellPosed {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) {g : ℝ≥0∞} {lam : ℝ} {μ : Measure Field} [IsProbabilityMeasure μ] {M : ℝ≥0}
    (hμ : ∀ x, ∫⁻ ψ, ‖ψ x‖ₑ ∂μ ≤ M) {Ω₀ : Type} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {W₀ : Site → ℝ≥0 → Ω₀ → ℝ} (hW₀ : IsSiteNoise W₀ P₀)
    {Z : Field × Ω₀ → C(ℝ≥0, Field)} (hZ : AEMeasurable Z (μ.prod P₀)) (hZs : ∀ᵐ z ∂μ.prod P₀, Solves ε lam g.toReal (z.1, noisePath W₀ z.2) (Z z))
    {Q : Measure C(ℝ≥0, Field)} (hQ : Q = (μ.prod P₀).map Z) (hstat : IsStationaryProcess (fun t (u : C(ℝ≥0, Field)) => u t) Q)
    (hrev : IsReversibleProcess (fun t (u : C(ℝ≥0, Field)) => u t) Q) : IsWellPosedLangevin ε g lam μ Q := by
  classical
  have hg : 0 ≤ g.toReal := ENNReal.toReal_nonneg
  have hclass : ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : Site → ℝ≥0 → Ω → ℝ) (φ₀ : Ω → Field),
      IsNoiseWithInitialField μ W φ₀ P → ∀ᵐ ω ∂P, IsWeightedField ε (φ₀ ω) ∧ IsWeightedDriver ε (noisePath W ω) := fun Ω _ P _ W φ₀ h => by
    have h1 : ∀ᵐ ω ∂P, IsWeightedField ε (φ₀ ω) := by
      refine ae_of_ae_map h.initial_law.aemeasurable ?_
      rw [h.initial_law.map_eq]
      exact ae_isWeightedField hε hμ
    exact h1.and ((weightedDriverOfNoise ε hε Ω P).1 W h.noise)
  refine ⟨fun Ω _ P _ W φ₀ h => ?_, fun Ω _ P _ W φ₀ _ φ φ' h0 h0' hφ hφ' => ?_, fun Ω _ P _ W φ₀ h φ h0 hφ => ?_⟩
  · have hex : ∀ ω, ∃ u : ℝ≥0 → Field, u 0 = φ₀ ω ∧ (IsWeightedField ε (φ₀ ω) ∧ IsWeightedDriver ε (noisePath W ω) →
        IsLangevinPath (latticeInteraction ε) lam g.toReal (noisePath W ω) u) := fun ω => by
      by_cases hω : IsWeightedField ε (φ₀ ω) ∧ IsWeightedDriver ε (noisePath W ω)
      · obtain ⟨u, ⟨h1, h2⟩, -⟩ := latticeLangevinWellPosedPath ε hε lam g.toReal hg _ _ hω.1 hω.2
        exact ⟨u, h1, fun _ => h2⟩
      · exact ⟨fun _ => φ₀ ω, rfl, fun h => (hω h).elim⟩
    choose u hu0 hu using hex
    exact ⟨fun t ω => u ω t, funext hu0, by filter_upwards [hclass Ω P W φ₀ h] with ω hω using hu ω hω⟩
  · filter_upwards [h0, h0', hφ, hφ'] with ω h1 h2 h3 h4
    exact congrFun (LatticeLangevin.langevinPath_unique hε hg h3 h4 (h1.trans h2.symm))
  · obtain ⟨Y, hY, hYs⟩ := exists_randomPath hε hg lam (hasLaw_data h).aemeasurable (hclass Ω P W φ₀ h)
    have hYφ : ∀ᵐ ω ∂P, ∀ t, Y ω t = φ t ω := by
      filter_upwards [hYs, h0, hφ] with ω h1 h2 h3
      exact congrFun (LatticeLangevin.langevinPath_unique hε hg h1.path h3 (h1.zero.trans h2.symm))
    have hlaw : HasPathLaw φ P Q := ⟨Y, ⟨hY, by rw [hQ]; exact map_eq_of_initial hε hg hW₀ h hZ hZs hY hYs⟩, hYφ⟩
    exact ⟨(pathLaw_stationary hlaw).2 hstat, (pathLaw_reversible hlaw).2 hrev, hlaw⟩

/-- **Limits of the dynamics on tori** (`Phi44Eps.LangevinTorusLimit.Stmt`; paper, lines 5691–5713). -/
theorem langevinTorusLimit : Phi44Eps.LangevinTorusLimit.Stmt := by
  intro ε hε' g hg hg' lams ns lam μ hμP hlam hns hloc
  have hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5) := ⟨hε'.1.le, hε'.2⟩
  -- the moments
  obtain ⟨L, hL⟩ : ∃ L, ∀ j, |lams j| ≤ L := by
    obtain ⟨L, hL⟩ := hlam.abs.bddAbove_range
    exact ⟨L, fun j => hL ⟨j, rfl⟩⟩
  obtain ⟨M, hM0, hM⟩ := fourthMoments_torus hε hg hg' L
  have hμ4 := fourthMoments_limit hloc fun j => (hM (ns j) (lams j) (hL j)).2.1
  set M₁ : ℝ≥0 := (1 + M).toNNReal
  have hμ1 : ∀ x, ∫⁻ ψ, ‖ψ x‖ₑ ∂μ ≤ M₁ := fun x => lintegral_first_le (hμ4 x)
  -- the solution on the product space
  obtain ⟨Ω₀, mΩ₀, P₀, W, φ₀, hP₀, hd⟩ := noiseWithInitialField Site μ
  have hW := hd.noise
  have hclass : ∀ᵐ z ∂μ.prod P₀, IsWeightedField ε z.1 ∧ IsWeightedDriver ε (noisePath W z.2) := by
    have h1 := Measure.quasiMeasurePreserving_fst (ν := P₀) |>.ae (ae_isWeightedField hε hμ1)
    have h2 := Measure.quasiMeasurePreserving_snd (μ := μ) |>.ae ((weightedDriverOfNoise ε hε Ω₀ P₀).1 W hW)
    filter_upwards [h1, h2] with z h3 h4 using ⟨h3, h4⟩
  obtain ⟨Z, hZ, hZs⟩ := exists_randomPath hε (g := g.toReal) ENNReal.toReal_nonneg lam (aemeasurable_data μ (aemeasurable_noisePath hW)) hclass
  let Q : ProbabilityMeasure C(ℝ≥0, Field) := ⟨(μ.prod P₀).map Z, (Measure.isProbabilityMeasure_map_iff hZ).2 inferInstance⟩
  -- the limit of the laws on the tori
  have key : ∀ Qs : ℕ → ProbabilityMeasure C(ℝ≥0, Field), (∀ j, IsTorusDynamicsLaw ε g (lams j) (ns j) (Qs j)) → Tendsto Qs atTop (𝓝 Q) := fun Qs hQs =>
    tendsto_laws hε hlam hns hloc hW hμ1 hQs (fun j => (torusDynamics_facts hg hg' (hQs j)).2.2)
      (fun j t x => lintegral_spin_le ((hM (ns j) (lams j) (hL j)).2.2 _ (hQs j)) t x) hZ hZs rfl
  obtain ⟨Qt, hQt⟩ : ∃ Qt : ℕ → ProbabilityMeasure C(ℝ≥0, Field), ∀ j, IsTorusDynamicsLaw ε g (lams j) (ns j) (Qt j) := by
    choose Qt hQt using fun j => (torusDynamicsLawUnique ε hε' g hg hg' (lams j) (ns j)).1
    exact ⟨Qt, fun j => (hQt j _).2 rfl⟩
  have hstat := stationary_of_tendsto (key Qt hQt) fun j => (torusDynamics_facts hg hg' (hQt j)).1
  have hrev := reversible_of_tendsto (key Qt hQt) fun j => (torusDynamics_facts hg hg' (hQt j)).2.1
  have h0 : (Q : Measure C(ℝ≥0, Field)).map (fun u => u 0) = μ := by
    change ((μ.prod P₀).map Z).map (fun u => u 0) = μ
    rw [AEMeasurable.map_map_of_aemeasurable (ContinuousMap.measurable_eval 0).aemeasurable hZ,
      Measure.map_congr (g := Prod.fst) (by filter_upwards [hZs] with z hz using hz.zero), measurePreserving_fst.map_eq]
  have hQ4 : FourthMomentsLe (Q : Measure C(ℝ≥0, Field)) M := fourthMoments_of_initial hstat h0 hμ4
  refine ⟨Q, isWellPosed hε hμ1 hW hZ hZs rfl hstat hrev, fun v w hv hw t => hasPathCorr hQ4 hv hw t, fun Qs hQs => ⟨key Qs hQs, fun v w hv hw t => ?_⟩⟩
  have h4 := fun j => (hM (ns j) (lams j) (hL j)).2.2 _ (hQs j)
  exact ⟨fun j => hasPathCorr (h4 j) hv hw t, tendsto_pathCorr (key Qs hQs) h4 hQ4 hv hw t⟩

end Phi44Eps.Proofs
