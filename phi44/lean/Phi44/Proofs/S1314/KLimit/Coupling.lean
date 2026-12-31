module

public import Phi44.Proofs.P1.DynExist.CoreTori
public import Phi44.Proofs.P1.DynExist.Tuned
import Phi44.Proofs.P1.DynExist.Target2
import Phi44.Proofs.P1.Walk

/-!
# Coupling the torus and lattice dynamics

Use the initial-field coupling of paper line 4469 and apply Lemma 13.1 on
the product space to the lift of the given critical dynamics.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Phi44.Proofs.KLimit

open DynExist

/-- After a shift of the depths, the torus and critical dynamics have
coupled initial fields and use the same noise. Pathwise uniqueness identifies
the given critical dynamics with the measurable limit of torus dynamics. -/
public theorem exists_coupled_dynamics
    {g : ℝ} (hg : 0 < g) (D : TunedSetup) (hb : 2 ≤ D.b)
    {lam : ℕ → ℝ} (hlam : Tendsto lam atTop (𝓝 (criticalMass g)))
    (hconv : ConvergesLocallyWithMoments
      (fun M => torusLaw (D.side M) (torusGibbs (D.side M) (lam M) g)) (criticalLaw g))
    (hExists : TorusLangevinExists.Stmt) (hStationary : TorusLangevinStationaryReversible.Stmt)
    (hRestrict : RestrictNoiseIsWhite.Stmt)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : (ℝ × Site → ℝ) → Ω → ℝ} {φ : ℝ → Ω → Field} (hφ : IsCriticalLangevin g ξ φ P)
    (hUnique : ∀ Y : ℝ → Ω × Rnd → Field,
      IsCriticalLangevin g (liftNoise ξ) Y (P.prod rnd) →
      (∀ᵐ q ∂(P.prod rnd), φ 0 q.1 = Y 0 q) →
      ∀ᵐ q ∂(P.prod rnd), ∀ t, 0 ≤ t → φ t q.1 = Y t q) :
    (∀ t, 0 ≤ t → AEMeasurable (φ t) P) ∧ ∃ N : ℕ, 1 ≤ N ∧ ∃ B C : ℝ≥0∞, B < ⊤ ∧ C < ⊤ ∧
      (∀ M z, ∫⁻ ψ, ENNReal.ofReal (ψ z ^ 2) ∂torusGibbs (D.side (M + N)) (lam (M + N)) g ≤ B) ∧
      (∀ M z, ∫⁻ ψ, ENNReal.ofReal (ψ z ^ 4) ∂torusGibbs (D.side (M + N)) (lam (M + N)) g ≤ C) ∧
      ∃ u : (M : ℕ) → ℝ → Ω × Rnd → TorusField (D.side (M + N)),
        (∀ M, IsTorusLangevinSolution (D.side (M + N)) (lam (M + N)) g
          (torusGibbs (D.side (M + N)) (lam (M + N)) g)
          (restrictNoise (D.side (M + N)) (liftNoise ξ)) (u M) (P.prod rnd)) ∧
        ∀ x : Site, Tendsto (fun M => ∫⁻ q,
          ‖u M 0 q (toTorusSite (D.side (M + N)) x) - φ 0 q.1 x‖ₑ ^ 2 ∂(P.prod rnd)) atTop (𝓝 0) := by
  obtain ⟨B, hB⟩ := gibbs_moment_bound D.side lam g hconv 1
  obtain ⟨C, hC⟩ := gibbs_moment_bound D.side lam g hconv 2
  obtain ⟨E, hE⟩ := gibbs_moment_bound D.side lam g hconv 3
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hB.and (hC.and (hE.and (eventually_ge_atTop (1 : ℕ)))))
  obtain ⟨A, hA⟩ := hlam.norm.bddAbove_range
  let L : ℕ → ℕ := fun M => D.side (M + N)
  let m : ℕ → ℝ := fun M => lam (M + N)
  have hB' (M : ℕ) (z : TorusSite (L M)) :
      ∫⁻ ψ, ENNReal.ofReal (ψ z ^ 2) ∂torusGibbs (L M) (m M) g ≤ ENNReal.ofReal (max B 0) :=
    lintegral_pow_le _ z 1 ((hN _ (Nat.le_add_left _ _)).1 z).1
      (((hN _ (Nat.le_add_left _ _)).1 z).2.trans (le_max_left _ _))
  have hC' (M : ℕ) (z : TorusSite (L M)) :
      ∫⁻ ψ, ENNReal.ofReal (ψ z ^ 4) ∂torusGibbs (L M) (m M) g ≤ ENNReal.ofReal C :=
    lintegral_pow_le _ z 2 ((hN _ (Nat.le_add_left _ _)).2.1 z).1
      ((hN _ (Nat.le_add_left _ _)).2.1 z).2
  have hE' (M : ℕ) (z : TorusSite (L M)) :
      ∫⁻ ψ, ENNReal.ofReal (ψ z ^ 6) ∂torusGibbs (L M) (m M) g ≤ ENNReal.ofReal (max E 0) :=
    lintegral_pow_le _ z 3 ((hN _ (Nat.le_add_left _ _)).2.2.1 z).1
      (((hN _ (Nat.le_add_left _ _)).2.2.1 z).2.trans (le_max_left _ _))
  have hA' (M : ℕ) : m M ^ 2 ≤ A ^ 2 := by
    rw [← sq_abs (m M)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hA ⟨M + N, rfl⟩) 2
  have hL : Tendsto L atTop atTop := (tendsto_side D hb).comp (tendsto_add_atTop_nat N)
  have hc : Tendsto m atTop (𝓝 (criticalMass g)) := hlam.comp (tendsto_add_atTop_nat N)
  have hmono (M M' : ℕ) (h : M ≤ M') : L M ≤ L M' :=
    side_mono D (Nat.add_le_add_right h N)
  have hl := hφ.initial_law
  let ψ := hl.aemeasurable.mk (φ 0)
  have hψ : Measurable ψ := hl.aemeasurable.measurable_mk
  have hae : φ 0 =ᵐ[P] ψ := hl.aemeasurable.ae_eq_mk
  have hψlaw : HasLaw ψ (criticalLaw g) P := hl.congr hae.symm
  have : IsProbabilityMeasure (criticalLaw g) := hψlaw.isProbabilityMeasure_iff.mp inferInstance
  have hψind : IndepFun ψ (noiseLpCoordinates latticeNoiseIntensity ξ) P :=
    hφ.indep.congr hae (Filter.EventuallyEq.refl _ _)
  obtain ⟨u, hsys, hini, _⟩ := exists_torusSys (L := L) (lam := m) hg
    (ConvergesLocallyWithMoments.shift hconv N) hmono (le_max_right B 0) hB'
    hExists hStationary hRestrict hφ.noise hψ hψlaw.map_eq hψind
  have hq : Measure.QuasiMeasurePreserving (Prod.fst : Ω × Rnd → Ω) (P.prod rnd) P :=
    Measure.quasiMeasurePreserving_fst
  have hini' (x : Site) : Tendsto (fun M => ∫⁻ q, ‖u M 0 q (toTorusSite (L M) x) -
      φ 0 q.1 x‖ₑ ^ 2 ∂(P.prod rnd)) atTop (𝓝 0) := by
    refine (hini x).congr fun M => ?_
    apply lintegral_congr_ae
    filter_upwards [hq.ae hae] with q h
    rw [ext_zero, h]
    rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    congr 1
    ring
  have hψm (x : Site) : AEMeasurable (fun q : Ω × Rnd => ψ q.1 x) (P.prod rnd) :=
    ((measurable_pi_apply x).comp (hψ.comp measurable_fst)).aemeasurable
  obtain ⟨j, hj, hu⟩ := hsys.exists_limit Phi44.Proofs.walkBounds hg.le hc hL hψm hini
  have hu' : UniformAlong (P.prod rnd) u j := hu
  have hY0 : limY u j 0 =ᵐ[P.prod rnd] fun q => ψ q.1 := hu'.initial hsys hj hψm hini
  have hY : IsCriticalLangevin g (liftNoise ξ) (limY u j) (P.prod rnd) := by
    exact
      { noise := liftNoise_white hφ.noise
        initial_law := (hasLaw_comp_fst hψlaw).congr hY0
        indep := (indepFun_comp_fst hψind).congr hY0.symm (Filter.EventuallyEq.refl _ _)
        continuous := hu'.continuousOn hsys
        growth := hsys.growth_limit (liftNoise_white hφ.noise) (le_max_right E 0) hE' hA' hj hu' hL
        integral_eq := fun t ht x => hu'.equation hsys hj hc hL ht x }
  have heq := hUnique _ hY (EventuallyEq.trans (hq.ae hae) hY0.symm)
  refine ⟨?_, N, (hN N le_rfl).2.2.2, ENNReal.ofReal (max B 0), ENNReal.ofReal C,
    ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top, hB', hC', u, hsys.sol, hini'⟩
  intro t ht
  exact aemeasurable_of_comp_fst ((hsys.aemeasurable_limY' hu' ht).congr
    (heq.mono fun _ h => (h t ht).symm))

end Phi44.Proofs.KLimit
