module

public import Phi44.Proofs.P1.DynExist.CoreTori
public import Phi44.Proofs.P1.DynExist.GrowthLimit
public import Phi44.Statements.Foundations.P1b.Dynamics

/-!
# The limit of the tori solves the critical dynamics

On the product space, the limit `Y` of the periodic extensions of the torus solutions solves the critical Langevin equation
for the lifted noise, with `Y(0) = φ₀`.
-/

@[expose] public section

open MeasureTheory Filter ProbabilityTheory
open scoped ENNReal Topology unitInterval

namespace Phi44.Proofs.DynExist

theorem exists_limit_solution {L : ℕ → ℕ} [∀ M, NeZero (L M)] {lam : ℕ → ℝ} {g : ℝ} (hg : 0 < g)
    {μ : Measure Field} [IsProbabilityMeasure μ] {c : ℝ} (hlam : Tendsto lam atTop (𝓝 c))
    (hL : Tendsto L atTop atTop)
    (hconv : ConvergesLocallyWithMoments (fun M => torusLaw (L M) (torusGibbs (L M) (lam M) g)) μ)
    (hmono : ∀ M M', M ≤ M' → L M ≤ L M') {C C6 Λ2 : ℝ} (hC0 : 0 ≤ C) (hC60 : 0 ≤ C6)
    (hC : ∀ M (z : TorusSite (L M)), ∫⁻ φ, ENNReal.ofReal (φ z ^ 2) ∂torusGibbs (L M) (lam M) g ≤ ENNReal.ofReal C)
    (hC6 : ∀ M (z : TorusSite (L M)), ∫⁻ φ, ENNReal.ofReal (φ z ^ 6) ∂torusGibbs (L M) (lam M) g ≤ ENNReal.ofReal C6)
    (hΛ : ∀ M, lam M ^ 2 ≤ Λ2)
    (h8 : TorusLangevinExists.Stmt) (h10 : TorusLangevinStationaryReversible.Stmt)
    (h11 : RestrictNoiseIsWhite.Stmt) (h12 : WalkBounds.Stmt)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {ξ : (ℝ × Site → ℝ) → Ω → ℝ}
    (hξ : IsWhiteNoise latticeNoiseIntensity ξ P) {φ₀ : Ω → Field} (hφ₀ : Measurable φ₀) (hlaw : P.map φ₀ = μ)
    (hind : IndepFun φ₀ (noiseLpCoordinates latticeNoiseIntensity ξ) P) :
    ∃ (φT : (M : ℕ) → ℝ → Ω × Rnd → TorusField (L M)) (m : ℕ → ℕ),
      TorusSys (P.prod rnd) (liftNoise ξ) lam g φT C ∧ StrictMono m ∧ UniformAlong (P.prod rnd) φT m ∧
      (∀ M, ∀ T : ℝ, 0 ≤ T → ∀ (n : ℕ) (t : Fin n → ℝ), (∀ i, t i ∈ Set.Icc 0 T) →
        (P.prod rnd).map (fun q i => φT M (T - t i) q) = (P.prod rnd).map (fun q i => φT M (t i) q)) ∧
      (∀ᵐ q ∂(P.prod rnd), limY φT m 0 q = φ₀ q.1) ∧
      IsLangevinSolution c g μ (liftNoise ξ) (limY φT m) (P.prod rnd) := by
  obtain ⟨φT, hsys, hini, hrev⟩ := exists_torusSys hg hconv hmono hC0 hC h8 h10 h11 hξ hφ₀ hlaw hind
  have hm0 : ∀ y, AEMeasurable (fun q : Ω × Rnd => φ₀ q.1 y) (P.prod rnd) := fun y =>
    ((measurable_pi_apply y).comp (hφ₀.comp measurable_fst)).aemeasurable
  obtain ⟨m, hm, hu⟩ := hsys.exists_limit h12 hg.le hlam hL hm0 hini
  have hu' : UniformAlong (P.prod rnd) φT m := hu
  have hY0 := hu'.initial hsys hm hm0 hini
  refine ⟨φT, m, hsys, hm, hu', hrev, hY0, ?_⟩
  have hlawφ : HasLaw (fun q : Ω × Rnd => φ₀ q.1) μ (P.prod rnd) :=
    hasLaw_comp_fst ⟨hφ₀.aemeasurable, hlaw⟩
  exact
    { noise := liftNoise_white hξ
      initial_law := hlawφ.congr hY0
      indep := (indepFun_comp_fst hind).congr (hY0.mono fun q hq => hq.symm) (Filter.EventuallyEq.refl _ _)
      continuous := hu'.continuousOn hsys
      growth := hsys.growth_limit (liftNoise_white hξ) hC60 hC6 hΛ hm hu' hL
      integral_eq := fun t ht x => hu'.equation hsys hm hlam hL ht x }

end Phi44.Proofs.DynExist
