module

public import Phi44Eps.Statements.S20.ChainStatements
import Phi44Eps.Proofs.S20.Chain.Disintegration
import Phi44Eps.Proofs.S20.Free.Law
import Phi44Eps.Proofs.S20.Free.Moments
import Phi44Eps.Proofs.S20.Identity.Decomp
import Phi44Eps.Proofs.S20.Identity.Flow
import Phi44Eps.Proofs.S20.Identity.Psi
import Phi44Eps.Proofs.S20.Kernels.Levels
import Phi44Eps.Proofs.S20.Reduction.Version
import Phi44Eps.Proofs.S20.Tangent.Driver
import Phi44Eps.Proofs.S9.ChainEquation.Unique
import Phi44Eps.Proofs.S9.ChainExists.Existence
import Phi44Eps.Proofs.S16.Laws.Joint

/-!
# Bounds given `h_0` and bounds without condition

Paper `paper/phi44eps.tex`, line 9276 ("Lemma 20.13 given `h_0`"). Let `G ≥ 0` be a function of the path on the levels `0 ≤ t ≤ K-1`. If its mean is at most `m(k)` for every chain with the base `(r_0,k)`, then its mean for the chain without cutoff is at
most the mean of `m(h_0)` (`lintegral_path_le`). The mean for the base `(r_0,k)` is a measurable function of `k`, since all these chains are given by one measurable function of the Brownian path and of `k` (`exists_flow_map`).
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace Phi44Eps.Proofs.CoarseDeriv

open LowerTangent Reversible.Wiener LowerReduction

variable {B : LowerBlock} (hε : 0 < B.ε) (hε1 : B.ε ≤ 1 / 5) (hr : 0 < B.r₀) (hg : IsFerroParam B.g (-B.lam))
include hε hε1 hr hg

/-- All chains with the bases `(r_0,k)` are given by one measurable function. -/
private theorem exists_flow_map : ∃ U : ℝ → WienerPath (TorusSite B.N) × B.Fld → B.Fld, Measurable (Function.uncurry U) ∧
    ∀ (k : B.Fld) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (φ : Ω → B.Fld) (H : ℝ → Ω → B.Fld), B.IsChainFrom 0 k φ H P →
      ∃ Z : Ω → WienerPath (TorusSite B.N), AEMeasurable Z P ∧ P.map Z = wienerMeasure (TorusSite B.N) ∧ ∀ᵐ ω ∂P, ∀ s ∈ Icc 0 B.last, B.path H ω s = U s (Z ω, k) := by
  have hl := LowerIdentity.last_nonneg (B := B) hε
  have hR := B.len_pos hr 0
  have hmem : B.len B.last ∈ Ioc 0 (B.len 0) := ⟨B.len_pos hr B.last, LowerKernel.len_anti hr hl⟩
  choose F hF _ using fun (k : B.Fld) (z : WienerPath (TorusSite B.N)) => observationChainUnique B.N B.ε B.g B.lam (B.len 0) hε.le hε1 hg hR (pathOf z) (continuous_pathOf z) k
  obtain ⟨Λ, hΛ, hL⟩ := LowerIdentity.exists_lipschitz_flow (N := B.N) hε.le hε1 hg hR hmem
  have hproj (s : ℝ) : (projIcc 0 B.last hl s : ℝ) ∈ Icc 0 B.last := (projIcc 0 B.last hl s).2
  have hs1 (s : ℝ) : B.len (projIcc 0 B.last hl s) ∈ Ioc 0 (B.len 0) := ⟨B.len_pos hr _, LowerKernel.len_anti hr (hproj s).1⟩
  have hcs : Continuous fun s : ℝ => B.len (projIcc 0 B.last hl s) := (LowerIdentity.continuous_len B).comp (continuous_subtype_val.comp continuous_projIcc)
  refine ⟨fun s p => F p.2 p.1 (B.len (projIcc 0 B.last hl s)), ?_, fun k Ω _ P φ H hch => ?_⟩
  · refine measurable_uncurry_of_continuous_of_measurable (u := fun (s : ℝ) (p : WienerPath (TorusSite B.N) × B.Fld) => F p.2 p.1 (B.len (projIcc 0 B.last hl s))) (fun p => ?_) fun s => ?_
    · exact (hF p.2 p.1).continuousOn |> continuousOn_pi.2 |>.comp_continuous hcs hs1
    · refine Continuous.measurable (continuous_prod_of_continuous_lipschitzWith' _ ⟨Λ, hΛ⟩ (fun z => LipschitzWith.of_dist_le_mul fun k k' => ?_) fun k => ?_)
      · rw [dist_eq_norm, dist_eq_norm]
        exact hL _ _ _ _ _ (hF k z) (hF k' z) _ ⟨LowerKernel.len_anti hr (hproj s).2, (hs1 s).2⟩
      · exact continuous_solution hε.le hε1 hg hR (hF k) (hs1 s)
  · obtain ⟨Z, hZ, hZl, hZe⟩ := ae_solution hε.le hε1 hg hR (hF k) hch
    refine ⟨Z, hZ, hZl, hZe.mono fun ω hω s hs => ?_⟩
    change H (B.len s) ω = F k (Z ω) (B.len (projIcc 0 B.last hl s))
    rw [projIcc_of_mem hl hs]
    exact hω _ ⟨B.len_pos hr s, LowerKernel.len_anti hr hs.1⟩

/-- A chain with the base `(r_0,k)` starts at `k`. -/
theorem ae_path_zero {k : B.Fld} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {φ : Ω → B.Fld} {H : ℝ → Ω → B.Fld} (hch : B.IsChainFrom 0 k φ H P) : ∀ᵐ ω ∂P, B.path H ω 0 = k := by
  obtain ⟨hm, hlaw⟩ := LowerFree.map_path hε hε1 hg hr hch le_rfl
  rw [LowerBlock.stepLaw, ObsLaws.obsLaw_self hg.1 (B.len_pos hr 0) k] at hlaw
  have h2 : ∀ᵐ z ∂P.map (H (B.len 0)), z = k := by rw [hlaw, ae_dirac_iff (measurableSet_eq)]
  exact ae_of_ae_map hm.aemeasurable h2

/-- **From the chains with the bases `(r_0,k)` to the chain without cutoff.** -/
theorem lintegral_path_le {G : (ℝ → B.Fld) → ℝ≥0∞} (hG : ∀ (Z : Type) [MeasurableSpace Z] (p : ℝ → Z → B.Fld), Measurable (Function.uncurry p) → Measurable fun z => G fun s => p s z)
    (hG' : ∀ p q : ℝ → B.Fld, (∀ s ∈ Icc 0 B.last, p s = q s) → G p = G q) {m : B.Fld → ℝ≥0∞}
    (h : ∀ (k : B.Fld) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (φ : Ω → B.Fld) (H : ℝ → Ω → B.Fld), B.IsChainFrom 0 k φ H P → ∫⁻ ω, G (B.path H ω) ∂P ≤ m k)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {φ : Ω → B.Fld} {H : ℝ → Ω → B.Fld} (hch : B.IsChain φ H P) :
    AEMeasurable (fun ω => G (B.path H ω)) P ∧ ∫⁻ ω, G (B.path H ω) ∂P ≤ ∫⁻ k, m k ∂B.obsLaw 0 := by
  have hR := B.len_pos hr 0
  obtain ⟨U, hU, hUe⟩ := exists_flow_map hε hε1 hr hg
  obtain ⟨L, V, hd⟩ := LowerIdentity.exists_pathData hε hε1 hg hr hch
  let Φ : B.Fld × (Ioc (0 : ℝ) (B.len 0) → B.Fld) → ℝ≥0∞ := fun z => G fun s => readPath hr s z.2
  have hΦ : Measurable Φ := hG _ (fun s (z : B.Fld × (Ioc (0 : ℝ) (B.len 0) → B.Fld)) => readPath hr s z.2) ((measurable_readPath hr).comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  have key {Ω' : Type} {H' : ℝ → Ω' → B.Fld} {ω : Ω'} {f : B.Fld} (hω : ContinuousOn (B.path H' ω) (Icc 0 B.last)) : Φ (f, obsPath H' (Ioc 0 (B.len 0)) ω) = G (B.path H' ω) :=
    hG' _ _ fun s hs => readPath_eq hr hω hs
  have hcont : ∀ᵐ ω ∂P, ContinuousOn (B.path H ω) (Icc 0 B.last) := hd.path.mono fun ω hω =>
    ((LowerIdentity.continuous_evalAt.comp (continuous_id.prodMk (continuous_const (y := L (H (B.len B.last) ω) + V ω)))).continuousOn).congr fun s hs => (hω s ⟨by linarith [hs.1], hs.2⟩).symm
  have e1 : (fun ω => Φ (φ ω, obsPath H (Ioc 0 (B.len 0)) ω)) =ᵐ[P] fun ω => G (B.path H ω) := hcont.mono fun ω hω => key hω
  have hobs : Measurable (obsPath H (Ioc 0 (B.len 0))) := Measurable.of_eval fun s => hch.measurable_obs s ⟨s.2.1, le_top⟩
  refine ⟨(hΦ.comp (hch.measurable_field.prodMk hobs)).aemeasurable.congr e1, ?_⟩
  -- the mean as a function of `k`
  let M : B.Fld → ℝ≥0∞ := fun k => ∫⁻ z, G (fun s => U s (z, k)) ∂wienerMeasure (TorusSite B.N)
  have hGU : Measurable fun p : WienerPath (TorusSite B.N) × B.Fld => G fun s => U s p := hG _ U hU
  have hM : Measurable M := hGU.lintegral_prod_left'
  have hMe (k : B.Fld) (Ω' : Type) [MeasurableSpace Ω'] (P' : Measure Ω') (φ' : Ω' → B.Fld) (H' : ℝ → Ω' → B.Fld) (hch' : B.IsChainFrom 0 k φ' H' P') : ∫⁻ ω, G (B.path H' ω) ∂P' = M k := by
    obtain ⟨Z, hZ, hZl, hZe⟩ := hUe k Ω' P' φ' H' hch'
    have h1 : Measurable fun z => G fun s => U s (z, k) := hGU.comp measurable_prodMk_right
    change _ = ∫⁻ z, G (fun s => U s (z, k)) ∂wienerMeasure (TorusSite B.N)
    rw [← hZl, lintegral_map' h1.aemeasurable hZ]
    exact lintegral_congr_ae (hZe.mono fun ω hω => hG' _ _ hω)
  have h2 := (chainDisintegration B.N B.ε B.g B.lam ⊤ 0 hε.le hε1 hg (LowerIdentity.isChainBase_top B.N) Ω P φ H hch (B.len 0) ⟨hR, le_top⟩).1 Φ M hΦ hM fun k Ω' _ P' φ' H' hch' => by
    obtain ⟨_, -, hrep⟩ := LowerFree.exists_representation hε hε1 hg hr hch'
    rw [← hMe k Ω' P' φ' H' hch']
    exact lintegral_congr_ae (hrep.mono fun ω hω => key (hω.1.mono Icc_subset_Ici_self))
  rw [← lintegral_congr_ae e1, h2]
  refine lintegral_mono fun k => ?_
  obtain ⟨Ω', _, P', φ', H', hch'⟩ := observationChainExists.1 B.N B.ε B.g B.lam (.ofReal (B.len 0)) k hε.le hε1 hg ⟨ENNReal.ofReal_pos.2 hR, fun e => absurd e ENNReal.ofReal_ne_top⟩
  exact (hMe k Ω' P' φ' H' hch').symm.trans_le (h k Ω' P' φ' H' hch')

omit hε hε1 hr hg in
/-- From a bound for the integral in `[0,∞]` to the integral. -/
theorem integrable_of_lintegral_le {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {f : Ω → ℝ} (h0 : ∀ ω, 0 ≤ f ω) (hm : AEMeasurable (fun ω => ENNReal.ofReal (f ω)) P) {C : ℝ} (hC : 0 ≤ C)
    (h : ∫⁻ ω, ENNReal.ofReal (f ω) ∂P ≤ ENNReal.ofReal C) : Integrable f P ∧ ∫ ω, f ω ∂P ≤ C := by
  have h1 : AEStronglyMeasurable f P := (hm.ennreal_toReal.congr (.of_forall fun ω => ENNReal.toReal_ofReal (h0 ω))).aestronglyMeasurable
  refine ⟨⟨h1, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_ofReal (.of_forall h0)]
    exact h.trans_lt ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae (.of_forall h0) h1]
    exact ENNReal.toReal_le_of_le_ofReal hC h

end Phi44Eps.Proofs.CoarseDeriv
