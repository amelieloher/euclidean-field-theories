module

public import Phi44.Statements.S1314.Columns
public import Phi44.Statements.S8b.TunedMass
public import Phi44.Statements.S9.TunedTori
public import Phi44.Statements.S8b.Exports
public import Phi44.Statements.S12.Integration
public import Phi44.Statements.S1314.DynLimit
public import Phi44.Statements.S1314.Kernel
public import Phi44.Statements.Foundations.P1b.Walk
import Phi44.Proofs.S1314.LocalApprox.TunedCutoff
import Phi44.Proofs.S1314.LocalApprox.CorrectorLaplace
import Phi44.Proofs.P1.Linear.Isonormal
import Phi44.Proofs.P1.DynExist.ProdNoise
import Phi44.Proofs.S1314.Bridge.Intertwine
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
The corrector at one site is approximated by a bounded continuous function
of the spins in a fixed box, as in Theorem D, Step 3 (paper lines 4977–4985).
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace Phi44.Proofs

open LocalApprox TorusRev TorusRev.Infra

private theorem localApprox_solution (hex : TorusLangevinExists.Stmt)
    {L : ℕ} [NeZero L] (m g : ℝ) (hg : 0 < g) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ξ : (ℝ × TorusSite L → ℝ) → Ω → ℝ) (φ : ℝ → Ω → TorusField L),
      IsTorusLangevinSolution L m g (torusGibbs L m g) ξ φ P := by
  let I := torusNoiseIntensity L
  let μ := torusGibbs L m g
  let : IsProbabilityMeasure μ := (Bridge.torus_density m g hg).isProbabilityMeasure
  let : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  let : SecondCountableTopology (Lp ℝ 2 I) := by
    unfold I torusNoiseIntensity
    infer_instance
  obtain ⟨W, mW, ν, S, hν, hS⟩ := Linear.exists_isonormal (Lp ℝ 2 I)
  let : IsProbabilityMeasure ν := hν
  let ζ := Linear.noiseFromIsonormal S
  let Ω := W × TorusField L
  let P := ν.prod μ
  let ξ (f : ℝ × TorusSite L → ℝ) (p : Ω) := ζ f p.1
  have hn : IsWhiteNoise I ξ P := DynExist.IsWhiteNoise.comp_fst (Linear.isWhiteNoise_noiseFromIsonormal S hS)
  have hl : HasLaw (Prod.snd : Ω → TorusField L) μ P :=
    ⟨measurable_snd.aemeasurable, by
      change (ν.prod μ).map Prod.snd = μ
      rw [Measure.map_snd_prod, measure_univ, one_smul]⟩
  have hme : Measurable (noiseLpCoordinates I ζ) := Linear.measurable_noiseFromIsonormal S
  have hind : IndepFun (Prod.snd : Ω → TorusField L) (noiseLpCoordinates I ξ) P := by
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro E F hE hF
    let V := (noiseLpCoordinates I ζ) ⁻¹' F
    change (ν.prod μ) (Prod.snd ⁻¹' E ∩ Prod.fst ⁻¹' V) =
      (ν.prod μ) (Prod.snd ⁻¹' E) * (ν.prod μ) (Prod.fst ⁻¹' V)
    have hset : Prod.snd ⁻¹' E ∩ Prod.fst ⁻¹' V = V ×ˢ E := by ext; simp [and_comm]
    have hsnd : Prod.snd ⁻¹' E = (Set.univ : Set W) ×ˢ E := by ext; simp
    have hfst : Prod.fst ⁻¹' V = V ×ˢ (Set.univ : Set (TorusField L)) := by ext; simp
    rw [hset, hsnd, hfst, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod]
    simp only [measure_univ, one_mul, mul_comm]
  obtain ⟨φ, _, hφ⟩ := hex L m g hg Ω P ξ Prod.snd μ hn hl hind
  exact ⟨Ω, inferInstance, P, inferInstance, ξ, φ, hφ⟩

private theorem localApprox_fixed
    (h1 : WalkBounds.Stmt) (h2 : KernelTorus.Stmt) (h3 : CorrectorResponseBridge.Stmt)
    (h4 : HResolventExistsUnique.Stmt) (h5 : OneFormIdentity.Stmt)
    (h6 : TorusLangevinExists.Stmt) (h8 : TorusLangevinStationaryReversible.Stmt)
    {D : TunedSetup} (hb : 1 < D.b) {g : ℝ} (hg : 0 < g) (flow : TunedFlow D g)
    (hlam : Tendsto flow.lam atTop (𝓝 (criticalMass g))) {B : ℝ} (hB : 0 ≤ B)
    (hmom : ∀ M, 1 ≤ M → ∀ y : TorusSite (D.side M),
      eLpNorm (fun a : TorusE (D.side M) => a y) 2
        (HelfferSjostrand.gibbs (torusPot (D.side M) (flow.lam M) g)) ≤ ENNReal.ofReal B)
    (r : ℝ) (hr : 0 < r) (ε : ℝ) (hε : 0 < ε) :
    ∃ (ρ M₀ : ℕ) (f : (box ρ → ℝ) → ℝ), Continuous f ∧ (∃ a : ℝ, ∀ u, |f u| ≤ a) ∧
        ∀ M ≥ M₀, 1 ≤ M →
        ∀ (N : TorusField (D.side M) → TorusSite (D.side M) → ℂ)
          (GN : TorusSite (D.side M) → TorusField (D.side M) → TorusSite (D.side M) → ℂ),
          IsCorrector (flow.gibbs M) (flow.lam M) g r N GN →
          eLpNorm (fun ψ => N ψ 0 - ((f fun x => ψ (toTorusSite (D.side M) x.1) : ℝ) : ℂ))
            2 (flow.gibbs M) ≤ ENNReal.ofReal ε := by
  let s := (r ^ 2)⁻¹
  have hs : 0 < s := by dsimp only [s]; positivity
  have hDecay : Tendsto (fun H : ℝ => 2 * Real.exp (-(s / 2) * H)) atTop (𝓝 0) := by
    have hh := Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg (neg_neg_of_pos (half_pos hs))).2 tendsto_id)
    simpa only [mul_zero, Function.comp_apply, id_eq] using hh.const_mul 2
  obtain ⟨H, hH, htail⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    (hDecay.eventually_lt_const (half_pos hε))).exists
  let δ := (ε / 2) / (s * (H + 1))
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  obtain ⟨ρ, hcut⟩ := tuned_walk_cutoff_small h1 hb hg flow hlam hB hmom hH hδ
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 hcut
  let ν := (Wiener.wienerMeasure (box ρ)).map (fun w : BoxDriver ρ => Real.sqrt 2 • w)
  let : IsProbabilityMeasure ν := inferInstanceAs (IsProbabilityMeasure
    ((Wiener.wienerMeasure (box ρ)).map (fun w : BoxDriver ρ => Real.sqrt 2 • w)))
  let f := boxApproximation (m := criticalMass g) (g := g) (hg := hg.le) ν s H
  refine ⟨ρ, M₀, f, continuous_boxApproximation h1 ν hs.le hH,
    ⟨s * (Real.exp (|criticalMass g| * H) * H), norm_boxApproximation_le h1 ν hs.le hH⟩, ?_⟩
  intro M hM _ N GN hN
  let L := D.side M
  let m := flow.lam M
  let μ := flow.gibbs M
  let μE := HelfferSjostrand.gibbs (torusPot L m g)
  let : IsProbabilityMeasure μ := (Bridge.torus_density m g hg).isProbabilityMeasure
  let A (a : TorusField L) : ℝ := s * ∫ t in (0 : ℝ)..H, Real.exp (-s * t) *
    torusWalkAverage m g hg.le t.toNNReal (WithLp.toLp 2 a)
  let F (a : TorusField L) : ℝ := f (fun y => a (toTorusSite L y))
  obtain ⟨Ω, _, P, _, ξ, φ, hsol⟩ := localApprox_solution h6 (L := L) m g hg
  have hT := corrector_origin_time_cutoff h1 h2 h3 h4 h8 h5 hg hsol hr hH hN
  have hA : eLpNorm (fun a => N a 0 - (A a : ℂ)) 2 μ ≤ ENNReal.ofReal (ε / 2) :=
    hT.trans (ENNReal.ofReal_le_ofReal htail.le)
  have he : MeasurePreserving (WithLp.ofLp (p := 2) : TorusE L → TorusField L) μE μ := by
    refine ⟨(PiLp.continuous_ofLp 2 _).measurable, ?_⟩
    rw [show μE = _ from gibbs_torusPot m g, Measure.map_map
      (PiLp.continuous_ofLp 2 _).measurable (PiLp.continuous_toLp 2 _).measurable]
    exact Measure.map_id
  have hc := cutoff_laplace_error (L := L) (ρ := ρ) h1 (criticalMass g) m g hg hs.le hH
    (d := ENNReal.ofReal δ) (hM₀ M hM)
  have hmA : AEStronglyMeasurable (fun a => A a - F a) μ := by
    have hi := torusWalkAverage_screen_integrable_prod h1 h2 h8 hg hsol hs
    have hc' := MeasurePreserving.integrable_comp_of_integrable
      ((MeasurePreserving.id (volume.restrict (Ioi (0 : ℝ)))).prod
        (show MeasurePreserving (WithLp.toLp 2 : TorusField L → TorusE L) μ μE from
          ⟨(PiLp.continuous_toLp 2 _).measurable, (gibbs_torusPot m g).symm⟩)) hi
    have hI : Integrable (fun p : ℝ × TorusField L => Real.exp (-s * p.1) *
        torusWalkAverage m g hg.le p.1.toNNReal (WithLp.toLp 2 p.2))
        ((volume.restrict (Ioc 0 H)).prod μ) :=
      hc'.mono_measure (Measure.prod_mono (Measure.restrict_mono_set volume Ioc_subset_Ioi_self) le_rfl)
    apply AEStronglyMeasurable.sub
    · simp only [A, intervalIntegral.integral_of_le hH]
      exact hI.integral_prod_right.aestronglyMeasurable.const_mul _
    · exact ((continuous_boxApproximation h1 ν hs.le hH).comp
        (continuous_pi fun y => continuous_apply (toTorusSite L y.1))).aestronglyMeasurable
  have hreal : eLpNorm (fun a => A a - F a) 2 μ ≤
      ENNReal.ofReal s * (ENNReal.ofReal H * ENNReal.ofReal δ) := by
    rw [← eLpNorm_comp_measurePreserving hmA he]
    exact hc
  have hsmall : ENNReal.ofReal s * (ENNReal.ofReal H * ENNReal.ofReal δ) ≤ ENNReal.ofReal (ε / 2) := by
    rw [← ENNReal.ofReal_mul hH, ← ENNReal.ofReal_mul hs.le]
    apply ENNReal.ofReal_le_ofReal
    have hh : s * H ≤ s * (H + 1) := by gcongr; linarith
    rw [← mul_assoc, ← le_div_iff₀ (show 0 < δ from hδ)]
    dsimp only [δ]
    field_simp
    linarith only [hh, hε]
  have hcast : eLpNorm (fun a => ((A a - F a : ℝ) : ℂ)) 2 μ = eLpNorm (fun a => A a - F a) 2 μ :=
    eLpNorm_congr_norm_ae (Complex.continuous_ofReal.comp_aestronglyMeasurable hmA)
      hmA (ae_of_all _ fun _ => Complex.norm_real _)
  have heq (a : TorusField L) : N a 0 - (F a : ℂ) =
      (N a 0 - (A a : ℂ)) + ((A a - F a : ℝ) : ℂ) := by
    push_cast
    ring
  change eLpNorm (fun a => N a 0 - (F a : ℂ)) 2 μ ≤ _
  simp_rw [heq]
  refine (eLpNorm_add_le (p := 2) (by norm_num)).trans ?_
  rw [hcast, ← add_halves ε, ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le]
  exact add_le_add hA (hreal.trans hsmall)

/-- The origin corrector on the tuned tori is nearly a bounded continuous
function of the spins in a finite box. -/
public theorem correctorLocalApproximation_of (h1 : Phi44.WalkBounds.Stmt)
    (h2 : Phi44.KernelTorus.Stmt) (h3 : Phi44.CorrectorResponseBridge.Stmt)
    (h4 : Phi44.HResolventExistsUnique.Stmt) (h5 : Phi44.OneFormIdentity.Stmt)
    (h6 : Phi44.TorusLangevinExists.Stmt) (_h7 : Phi44.TorusLangevinUniqueLaw.Stmt)
    (h8 : Phi44.TorusLangevinStationaryReversible.Stmt) (h9 : Phi44.FlowExports.Stmt)
    (_h10 : Phi44.TunedMass.Stmt) (h11 : Phi44.TunedTori.Stmt) :
    Phi44.CorrectorLocalApproximation.Stmt := by
  have hM := tuned_initial_spin_moments h9
  unfold CorrectorLocalApproximation.Stmt TunedSetup.Eventually
  unfold TunedTori.Stmt TunedSetup.Eventually at h11
  unfold TunedSetup.Eventually at hM
  filter_upwards [h11, hM] with κ ht hm
  filter_upwards [ht, hm, eventually_gt_atTop (1 : ℕ)] with b ht hm hb
  intro bp bo
  filter_upwards [ht bp bo, hm bp bo] with θ ht hm
  intro Q hQ hratio
  filter_upwards [ht Q hQ hratio, hm Q hQ hratio] with Cbar ht hm
  filter_upwards [ht, hm] with K' ht hm
  obtain ⟨B, hB, hm⟩ := hm
  filter_upwards [ht, hm, (self_mem_nhdsWithin : ∀ᶠ g : ℝ in 𝓝[>] 0, g ∈ Ioi 0)] with g ht hm hg
  intro flow r hr ε hε
  exact localApprox_fixed h1 h2 h3 h4 h5 h6 h8 hb hg flow (TunedTori.Stmt.tunedFlow ht flow).1
    hB.le (hm flow) r (zero_lt_one.trans_le hr) ε hε

end Phi44.Proofs
