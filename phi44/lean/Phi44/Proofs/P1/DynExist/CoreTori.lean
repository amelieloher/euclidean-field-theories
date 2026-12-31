module

public import Phi44.Proofs.P1.DynExist.CouplingSpace
public import Phi44.Proofs.P1.DynExist.Limit
public import Phi44.Proofs.P1.DynExist.ProdNoise
public import Phi44.Proofs.P1.DynExist.Moments
public import Phi44.Proofs.P1.DynExist.Bridge
public import Phi44.Statements.S1314.DynLimit
public import Mathlib.Probability.Independence.InfinitePi

/-!
# The torus solutions on the product space

On `Ω × (ℕ → I)`, with the lifted noise `ξ̃`, the initial fields `ψ_M = F_M(φ₀, u_M)` have the Gibbs laws, are independent of the
noise, and converge to `φ₀` in `L²`. The solutions of the torus dynamics driven by the restrictions of `ξ̃` form a `TorusSys`.
-/

@[expose] public section

open MeasureTheory Filter ProbabilityTheory
open scoped ENNReal Topology unitInterval

namespace Phi44.Proofs.DynExist

/-- The space of the extra randomness. -/
abbrev Rnd : Type := ℕ → unitInterval

/-- The law of the extra randomness. -/
noncomputable def rnd : Measure Rnd := Measure.infinitePi fun _ : ℕ => (volume : Measure unitInterval)

instance : IsProbabilityMeasure rnd := by unfold rnd; infer_instance

/-- The noise lifted to the product space. -/
def liftNoise {Ω : Type*} (ξ : (ℝ × Site → ℝ) → Ω → ℝ) : (ℝ × Site → ℝ) → Ω × Rnd → ℝ :=
  fun h q => ξ h q.1

theorem liftNoise_white {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : (ℝ × Site → ℝ) → Ω → ℝ} (h : IsWhiteNoise latticeNoiseIntensity ξ P) :
    IsWhiteNoise latticeNoiseIntensity (liftNoise ξ) (P.prod rnd) :=
  IsWhiteNoise.comp_fst h

/-- **The torus solutions.** -/
theorem exists_torusSys {L : ℕ → ℕ} [∀ M, NeZero (L M)] {lam : ℕ → ℝ} {g : ℝ} (hg : 0 < g)
    {μ : Measure Field} [IsProbabilityMeasure μ]
    (hconv : ConvergesLocallyWithMoments (fun M => torusLaw (L M) (torusGibbs (L M) (lam M) g)) μ)
    (hmono : ∀ M M', M ≤ M' → L M ≤ L M') {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ M (z : TorusSite (L M)), ∫⁻ φ, ENNReal.ofReal (φ z ^ 2) ∂torusGibbs (L M) (lam M) g ≤ ENNReal.ofReal C)
    (h8 : TorusLangevinExists.Stmt) (h10 : TorusLangevinStationaryReversible.Stmt)
    (h11 : RestrictNoiseIsWhite.Stmt)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {ξ : (ℝ × Site → ℝ) → Ω → ℝ}
    (hξ : IsWhiteNoise latticeNoiseIntensity ξ P) {φ₀ : Ω → Field} (hφ₀ : Measurable φ₀) (hlaw : P.map φ₀ = μ)
    (hind : IndepFun φ₀ (noiseLpCoordinates latticeNoiseIntensity ξ) P) :
    ∃ φT : (M : ℕ) → ℝ → Ω × Rnd → TorusField (L M),
      TorusSys (P.prod rnd) (liftNoise ξ) lam g φT C ∧
      InitialConverges (P.prod rnd) (fun q => φ₀ q.1) φT ∧
      ∀ M, ∀ T : ℝ, 0 ≤ T → ∀ (n : ℕ) (t : Fin n → ℝ), (∀ i, t i ∈ Set.Icc 0 T) →
        (P.prod rnd).map (fun q i => φT M (T - t i) q) = (P.prod rnd).map (fun q i => φT M (t i) q) := by
  classical
  have : ∀ M, IsProbabilityMeasure (torusGibbs (L M) (lam M) g) := fun M =>
    isProbabilityMeasure_torusGibbs _ _ _ hg
  have hpm : ∀ M, Measurable (periodize (L M)) := fun M => by unfold periodize; fun_prop
  obtain ⟨F, hFm, hFlaw, hFconv⟩ := exists_coupled_fields (Y := fun M => TorusField (L M))
    (ν := fun M => torusGibbs (L M) (lam M) g) (p := fun M => periodize (L M)) hφ₀ hlaw hpm hconv
  set ψ : ∀ M, Ω × Rnd → TorusField (L M) := fun M q => F M (φ₀ q.1) (q.2 M) with hψ
  have hG : ∀ M, Measurable (fun a : Field × Rnd => F M a.1 (a.2 M)) := fun M =>
    (hFm M).comp (measurable_fst.prodMk ((measurable_pi_apply M).comp measurable_snd))
  have hψm : ∀ M, Measurable (ψ M) := fun M =>
    (hG M).comp ((hφ₀.comp measurable_fst).prodMk measurable_snd)
  have hψlaw : ∀ M, HasLaw (ψ M) (torusGibbs (L M) (lam M) g) (P.prod rnd) := fun M =>
    ⟨(hψm M).aemeasurable, hFlaw M⟩
  have hψind : ∀ M, IndepFun (ψ M)
      (noiseLpCoordinates (torusNoiseIntensity (L M)) (restrictNoise (L M) (liftNoise ξ))) (P.prod rnd) := by
    intro M
    have h1 : IndepFun (ψ M) (noiseLpCoordinates latticeNoiseIntensity (liftNoise ξ)) (P.prod rnd) :=
      indepFun_coupled (U := Rnd) hφ₀ hind (hG M)
    exact (h11 (L M) (Ω × Rnd) (P.prod rnd) (liftNoise ξ) (liftNoise_white hξ)).2 _ (ψ M) h1
  have hex : ∀ M, ∃ φ : ℝ → Ω × Rnd → TorusField (L M), φ 0 = ψ M ∧
      IsTorusLangevinSolution (L M) (lam M) g (torusGibbs (L M) (lam M) g)
        (restrictNoise (L M) (liftNoise ξ)) φ (P.prod rnd) := fun M =>
    h8 (L M) (lam M) g hg (Ω × Rnd) (P.prod rnd) (restrictNoise (L M) (liftNoise ξ)) (ψ M) _
      (h11 (L M) (Ω × Rnd) (P.prod rnd) (liftNoise ξ) (liftNoise_white hξ)).1 (hψlaw M) (hψind M)
  choose φT h0 hsol using hex
  have hst := fun M => h10 (L M) (lam M) g hg (Ω × Rnd) (P.prod rnd) _ (φT M) (hsol M)
  refine ⟨φT, ⟨hsol, fun M t ht => (hst M).1 t ht, hC0, hC, hmono⟩, ?_, fun M => (hst M).2⟩
  intro y
  have e : ∀ M (q : Ω × Rnd), ext (L M) (φT M) 0 q y = periodize (L M) (F M (φ₀ q.1) (q.2 M)) y := fun M q => by
    rw [ext_zero, h0 M]; rfl
  simp_rw [e]
  exact hFconv y

end Phi44.Proofs.DynExist
