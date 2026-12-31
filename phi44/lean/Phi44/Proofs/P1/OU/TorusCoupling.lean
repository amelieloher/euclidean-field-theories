module

public import Phi44.Statements.S1314.DynLimit
public import Phi44.Defs.S9.TunedFlow
public import Phi44.Proofs.P1.DynExist.CoreTori
import Phi44.Proofs.P1.DynExist.Target2
import Phi44.Proofs.P1.DynExist.Tuned

/-!
# Coupled tuned tori for the dynamical limit

The common-noise hypothesis of Lemma 13.1 is realized on a product
extension of the probability space of the given critical solution.
Local convergence with moments supplies uniform second and fourth moment
bounds on a tail of the tuned tori.
-/

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal

namespace Phi44.Proofs

open DynExist

/-- At fixed coupling and setup, realize the tail of the tuned tori and the
given solution on a common space. Their fields converge in `L²` at each
site, uniformly over bounded time intervals. -/
public theorem ou_tuned_dynamics_coupled (hDyn : CriticalDynamicsTorusLimit.Stmt)
    (hEx : TorusLangevinExists.Stmt) (hRev : TorusLangevinStationaryReversible.Stmt)
    (hRestrict : RestrictNoiseIsWhite.Stmt) :
    ∃ g₀ > (0 : ℝ), ∀ g ∈ Set.Ioo 0 g₀, ∀ {D : TunedSetup}, 1 < D.b →
      ∀ T : TunedFlow D g, Tendsto T.lam atTop (𝓝 (criticalMass g)) →
      ConvergesLocallyWithMoments (fun M => torusLaw (D.side M) (T.gibbs M)) (criticalLaw g) →
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (ξ : (ℝ × Site → ℝ) → Ω → ℝ) (φ : ℝ → Ω → Field), IsCriticalLangevin g ξ φ P →
      ∃ (N : ℕ) (u : ∀ M, ℝ → Ω × Rnd → TorusField (D.side (M + N))),
        (∀ M, IsTorusLangevinSolution (D.side (M + N)) (T.lam (M + N)) g (T.gibbs (M + N))
          (restrictNoise (D.side (M + N)) (liftNoise ξ)) (u M) (P.prod rnd)) ∧
        ∀ H : ℝ, 0 ≤ H → ∀ x : Site,
          Tendsto (fun M => ⨆ t ∈ Set.Icc 0 H, ∫⁻ q,
            ‖u M t q (toTorusSite (D.side (M + N)) x) - φ t q.1 x‖ₑ ^ 2 ∂P.prod rnd) atTop (𝓝 0) := by
  obtain ⟨g₀, hg₀, hD⟩ := hDyn
  refine ⟨g₀, hg₀, fun g hg D hb T hlam hconv Ω _ P _ ξ φ hφ => ?_⟩
  let μ := criticalLaw g
  let _ : IsProbabilityMeasure μ := hφ.initial_law.isProbabilityMeasure_iff.mp ‹IsProbabilityMeasure P›
  obtain ⟨C₂, h₂⟩ := gibbs_moment_bound D.side T.lam g hconv 1
  obtain ⟨C₄, h₄⟩ := gibbs_moment_bound D.side T.lam g hconv 2
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h₂.and h₄)
  let Ls := fun M => D.side (M + N)
  let lam := fun M => T.lam (M + N)
  let C := max C₂ 0
  have hC : ∀ M (z : TorusSite (Ls M)),
      ∫⁻ ψ, ENNReal.ofReal (ψ z ^ 2) ∂torusGibbs (Ls M) (lam M) g ≤ ENNReal.ofReal C := by
    intro M z
    obtain ⟨hi, hBound⟩ := (hN (M + N) (Nat.le_add_left _ _)).1 z
    exact lintegral_pow_le _ z 1 hi (hBound.trans (le_max_left _ _))
  have hC₄ : ∀ M (z : TorusSite (Ls M)),
      ∫⁻ ψ, ENNReal.ofReal (ψ z ^ 4) ∂torusGibbs (Ls M) (lam M) g ≤ ENNReal.ofReal C₄ := by
    intro M z
    obtain ⟨hi, hBound⟩ := (hN (M + N) (Nat.le_add_left _ _)).2 z
    exact lintegral_pow_le _ z 2 hi hBound
  have hmono : ∀ M M', M ≤ M' → Ls M ≤ Ls M' :=
    fun M M' h => side_mono D (Nat.add_le_add_right h N)
  have hL : Tendsto Ls atTop atTop := (tendsto_side D hb).comp (tendsto_add_atTop_nat N)
  have hmass : Tendsto lam atTop (𝓝 (criticalMass g)) := hlam.comp (tendsto_add_atTop_nat N)
  have hconv' := ConvergesLocallyWithMoments.shift hconv N
  let hA := hφ.initial_law.aemeasurable
  let φ₀ := hA.mk (φ 0)
  have hAE : φ 0 =ᵐ[P] φ₀ := hA.ae_eq_mk
  have hLaw : HasLaw φ₀ μ P := hφ.initial_law.congr hAE.symm
  have hInd : IndepFun φ₀ (noiseLpCoordinates latticeNoiseIntensity ξ) P :=
    hφ.indep.congr hAE (EventuallyEq.refl _ _)
  obtain ⟨u, hsys, hini, _⟩ := exists_torusSys (L := Ls) (lam := lam) hg.1 hconv' hmono
    (le_max_right C₂ 0) hC hEx hRev hRestrict hφ.noise hA.measurable_mk hLaw.map_eq hInd
  refine ⟨N, u, hsys.sol, ?_⟩
  have hφ' : IsCriticalLangevin g (liftNoise ξ) (fun t (q : Ω × Rnd) => φ t q.1) (P.prod rnd) :=
    DynExist.IsLangevinSolution.comp_fst hφ
  have hq : Measure.QuasiMeasurePreserving (Prod.fst : Ω × Rnd → Ω) (P.prod rnd) P :=
    Measure.quasiMeasurePreserving_fst
  have hIni (x : Site) : Tendsto (fun M => ∫⁻ q,
      ‖u M 0 q (toTorusSite (Ls M) x) - φ 0 q.1 x‖ₑ ^ 2 ∂P.prod rnd) atTop (𝓝 0) := by
    have he (M : ℕ) : (∫⁻ q, ‖u M 0 q (toTorusSite (Ls M) x) - φ 0 q.1 x‖ₑ ^ 2 ∂P.prod rnd) =
        ∫⁻ q, ENNReal.ofReal ((φ₀ q.1 x - ext (Ls M) (u M) 0 q x) ^ 2) ∂P.prod rnd := by
      apply lintegral_congr_ae
      filter_upwards [hq.ae hAE] with q hq'
      rw [ext_zero, hq', ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
        Real.norm_eq_abs, sq_abs, ← neg_sub, neg_sq]
    simp_rw [he]
    exact hini x
  exact hD g hg (Ω × Rnd) (P.prod rnd) (liftNoise ξ) _ hφ' Ls lam u hL hmass
    ⟨ENNReal.ofReal C₄, ENNReal.ofReal_lt_top, hC₄⟩ hsys.sol hIni

end Phi44.Proofs
