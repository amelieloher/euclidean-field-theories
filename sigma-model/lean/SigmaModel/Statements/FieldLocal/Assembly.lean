module

public import SigmaModel.Statements.FieldLocal.Convergence
public import Mathlib.Topology.TietzeExtension
public import Mathlib.MeasureTheory.Measure.Portmanteau

/-! # u.model.local-topology (L515–L522, L8308–L8314)

Assembly from Theorem G, with a uniform threshold.
-/

@[expose] public section

open Filter MeasureTheory Topology
open scoped ContDiff SchwartzMap NNReal Topology

namespace SigmaModel

private theorem cutoffPath_unique {n : ℕ} {ε T : ℝ} {χ : E2 → ℝ}
    {U : ℝ → E2 → Amb n} {u v : PathSpace n ε T}
    (hu : IsCutoffPath χ U u) (hv : IsCutoffPath χ U v) : u = v := by
  apply ContinuousMap.ext
  intro t
  apply BesselPotentialSpace.ext
  apply ContinuousLinearMap.ext
  intro g
  exact (hu t g).trans (hv t g).symm

private theorem extendSphereTest {n : ℕ} {ε T : ℝ}
    (G : BoundedContinuousFunction (Sph n × PathSpace n ε T) ℝ) :
    ∃ H : BoundedContinuousFunction (Amb n × PathSpace n ε T) ℝ,
      ∀ (d : Sph n) x, H ((d : Amb n), x) = G (d, x) := by
  have he : IsClosedEmbedding
      (Prod.map (Subtype.val : Sph n → Amb n) (id : PathSpace n ε T → PathSpace n ε T)) :=
    Metric.isClosed_sphere.isClosedEmbedding_subtypeVal.prodMap IsClosedEmbedding.id
  obtain ⟨H, _, hH⟩ := G.exists_extension_norm_eq_of_isClosedEmbedding he
  exact ⟨H, fun d x => congrFun hH (d, x)⟩

/-- The sequential convergence statement implies a uniform threshold for any
family of admissible laws with uniform single-cutoff thresholds. -/
private theorem uniformLocalTests (topology : FieldLocalTopology.Stmt)
    (n : ℕ) (ε T : ℝ) (hε : 0 < ε) (hT : 0 < T)
    (χ : ℕ → 𝓢(E2, ℂ)) (hχ : IsFieldCutoffExhaustion χ)
    (ν : ProbabilityMeasure (Sph n × LocalFieldPath n ε T χ))
    (S : ℝ → Set (ProbabilityMeasure (Sph n × LocalFieldPath n ε T χ)))
    (hS : ∀ j (G : BoundedContinuousFunction (Sph n × PathSpace n ε T) ℝ)
      (η : ℝ), 0 < η → ∃ M : ℝ, 1 ≤ M ∧ ∀ m : ℝ, M ≤ m → ∀ μ ∈ S m,
        |∫ z, G (localFieldProjection (χ := χ) j z) ∂(μ : Measure _) -
          ∫ z, G (localFieldProjection (χ := χ) j z) ∂(ν : Measure _)| ≤ η)
    (G : BoundedContinuousFunction (Sph n × LocalFieldPath n ε T χ) ℝ)
    (η : ℝ) (hη : 0 < η) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ m : ℝ, M ≤ m → ∀ μ ∈ S m,
      |∫ z, G z ∂(μ : Measure _) - ∫ z, G z ∂(ν : Measure _)| ≤ η := by
  by_contra! hbad
  have hk (k : ℕ) : 1 ≤ (k : ℝ) + 1 := by
    linarith [Nat.cast_nonneg (α := ℝ) k]
  choose m hm μ hmem hbad' using fun k : ℕ => hbad ((k : ℝ) + 1) (hk k)
  have hconv : Tendsto μ atTop (𝓝 ν) := by
    apply topology n ε T hε hT χ hχ μ ν
    intro j F
    apply Metric.tendsto_atTop.mpr
    intro δ hδ
    obtain ⟨M, _, hM⟩ := hS j F (δ / 2) (by positivity)
    obtain ⟨N, hN⟩ := exists_nat_ge M
    refine ⟨N, fun k hkN => ?_⟩
    have hkm : M ≤ m k := by
      have hNk : (N : ℝ) ≤ k := by exact_mod_cast hkN
      linarith [hm k]
    have hb := hM (m k) hkm (μ k) (hmem k)
    rw [Real.dist_eq]
    exact hb.trans_lt (by linarith)
  have htest := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hconv G
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htest η hη
  exact (not_lt_of_ge (le_of_lt (by simpa only [Real.dist_eq] using hN N le_rfl)))
    (hbad' N)

/-- The local-topology corollary with its actual spherical directions, on the same
noise space as Theorem G. The auxiliary statements are its named hypotheses. -/
theorem assembleFieldLocalConvergence (theoremG : TheoremG.Stmt)
    (exhaustion : FieldCutoffExhaustion.Stmt) (spin : FieldLocalSpinPaths.Stmt)
    (versions : FieldLocalVersions.Stmt) (topology : FieldLocalTopology.Stmt) :
    FieldLocalConvergence.Stmt := by
  classical
  refine ⟨exhaustion, ?_⟩
  intro n hn a ha
  obtain ⟨β₀, hβ₀, H⟩ := (theoremG n hn).2.1 a ha
  refine ⟨β₀, hβ₀, ?_⟩
  intro h hh
  obtain ⟨Ω', mΩ', P', hP', E, W, hdata, hkernel, hcut⟩ := H h hh
  refine ⟨Ω', mΩ', P', hP', E, W, hdata, hkernel, ?_⟩
  intro T ε hT hε χ hχ
  have hs (j : ℕ) : ContDiff ℝ ∞ (fun x => (χ j x).re) :=
    Complex.reCLM.contDiff.comp ((χ j).smooth ⊤)
  have hc (j : ℕ) : HasCompactSupport (fun x => (χ j x).re) :=
    (hχ.compactSupport j).comp_left (by simp)
  choose V hVmeas hVpath hVtest using fun j =>
    hcut T ε hT hε (fun x => (χ j x).re) (hs j) (hc j)
  obtain ⟨D, Y, hEY, hDY, hDE, hY, hYV⟩ :=
    versions n hn h hh T ε hT hε χ hχ hkernel Ω' P' E W hdata V
      (fun j => ⟨hVmeas j, hVpath j⟩)
  refine ⟨D, Y, hEY, hDY, hDE, hY, ?_, ?_⟩
  · intro β _ R _ hR _ r B hrem Ω _ P _ q hq
    exact spin n hn h hh T ε hT hε χ hχ β R r B hR hrem Ω P q hq
  · intro G η hη
    let Z := Sph n × LocalFieldPath n ε T χ
    let ν : ProbabilityMeasure Z :=
      ⟨P'.map (fun o => (D o, Y o)), (Measure.isProbabilityMeasure_map_iff
        hDY.aemeasurable).2 hP'⟩
    let S : ℝ → Set (ProbabilityMeasure Z) := fun m μ =>
      ∃ (β : ℝ) (R : ℕ) (_ : NeZero R) (r B : ℝ),
        IsFieldRange n a β₀ m β R r B ∧
        ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
          (q : ℝ≥0 → Ω → Config (Site R R) n), IsLangevin β R P q ∧
          ∃ (D₀ : Ω → Sph n) (X : Ω → LocalFieldPath n ε T χ),
            IsLocalSpinSample P β r B h q D₀ X ∧
            (μ : Measure Z) = P.map (fun o => (D₀ o, X o))
    have hS : ∀ j (F : BoundedContinuousFunction (Sph n × PathSpace n ε T) ℝ)
        (δ : ℝ), 0 < δ → ∃ M : ℝ, 1 ≤ M ∧ ∀ m : ℝ, M ≤ m → ∀ μ ∈ S m,
          |∫ z, F (localFieldProjection (χ := χ) j z) ∂(μ : Measure Z) -
            ∫ z, F (localFieldProjection (χ := χ) j z) ∂(ν : Measure Z)| ≤ δ := by
      intro j F δ hδ
      obtain ⟨F', hF'⟩ := extendSphereTest F
      obtain ⟨M, hM, HM⟩ := hVtest j F' δ hδ
      refine ⟨M, hM, ?_⟩
      intro m hm μ hμ
      obtain ⟨β, R, hRnz, r, B, hRange, Ω, mΩ, P, hP, q, hq,
        D₀, X, hX, hμ⟩ := hμ
      obtain ⟨hβ, hR, hRa, hr, hB, hrem⟩ := hRange
      obtain ⟨_, U, _, hU, hbound⟩ :=
        HM β hβ R hR hRa r B (hm.trans hr) (hm.trans hB) hrem Ω P q hq
      have hUX (o : Ω) : U o = (X o).val j := cutoffPath_unique (hU o) (hX.2.2.2 o j)
      have hspin :
          (fun o => F (D₀ o, (X o).val j)) =ᵐ[P]
            fun o => F' (anchorDir β r B h (fun t => q t o), U o) := by
        filter_upwards [hX.2.2.1] with o ho
        rw [← hUX o, ← ho, hF']
      have hlimit :
          (fun o => F (D o, (Y o).val j)) =ᵐ[P']
            fun o => F' (E o, V j o) := by
        filter_upwards [hDE, hYV j] with o ho hp
        rw [← ho, ← hp, hF']
      rw [hμ]
      change |(∫ z, F (localFieldProjection (χ := χ) j z) ∂P.map (fun o => (D₀ o, X o))) -
        ∫ z, F (localFieldProjection (χ := χ) j z) ∂P'.map (fun o => (D o, Y o))| ≤ δ
      have hFcont : Continuous (fun z : Z => F (localFieldProjection (χ := χ) j z)) :=
        F.continuous.comp (localFieldProjection (χ := χ) j).continuous
      rw [integral_map hX.1.aemeasurable hFcont.aestronglyMeasurable,
        integral_map hDY.aemeasurable hFcont.aestronglyMeasurable]
      change |(∫ o, F (D₀ o, (X o).val j) ∂P) -
        ∫ o, F (D o, (Y o).val j) ∂P'| ≤ δ
      rw [integral_congr_ae hspin, integral_congr_ae hlimit]
      exact hbound
    obtain ⟨M, hM, HM⟩ := uniformLocalTests topology n ε T hε hT χ hχ ν S hS G η hη
    refine ⟨M, hM, ?_⟩
    intro β hβ R hRnz hR hRa r B hr hB hrem Ω mΩ P hP q hq D₀ X hX
    let μ : ProbabilityMeasure Z :=
      ⟨P.map (fun o => (D₀ o, X o)), (Measure.isProbabilityMeasure_map_iff
        hX.1.aemeasurable).2 hP⟩
    have hμ : μ ∈ S M :=
      ⟨β, R, hRnz, r, B, ⟨hβ, hR, hRa, hr, hB, hrem⟩, Ω, mΩ, P, hP, q, hq,
        D₀, X, hX, rfl⟩
    have hb := HM M le_rfl μ hμ
    change |(∫ z, G z ∂P.map (fun o => (D₀ o, X o))) -
      ∫ z, G z ∂P'.map (fun o => (D o, Y o))| ≤ η at hb
    rw [integral_map hX.1.aemeasurable G.continuous.aestronglyMeasurable,
      integral_map hDY.aemeasurable G.continuous.aestronglyMeasurable] at hb
    exact hb

end SigmaModel
