module

public import Phi44Eps.Statements.S15.GoodStatements
public import Phi44Eps.Statements.S9.ChainStatements
import Phi44Eps.Proofs.Foundations.ObservationEnergy.Gaussian
import Phi44Eps.Proofs.Foundations.ObservationEnergy.Law
import Phi44Eps.Proofs.Foundations.ObservationEnergy.Window
import Phi44Eps.Proofs.S9.Chain.Bayes
import Phi44Eps.Proofs.S9.Chain.Coarse
import Phi44Eps.Proofs.S9.Chain.Disintegration
import Phi44Eps.Proofs.S9.ChainExists.PairLaw

/-!
# The chain of observations: Lemma 9.7(i) and the conditional covariance

Paper `paper/phi44eps.tex`, `l.src.chain` (line 2961), proof lines 2984–2992. The targets are `observationChainConditionalLaw` and `meanConditionalCovariance`.

Given `h_r` the field has the law `E_{r,h_r}` (`Bayes.lean`). The coarse observations are `h_u = h + D_{u,R} D_{r,R}⁻¹ (h_r - h) + ζ_{u|r}` with a noise that is independent of
`(φ, h_r)` (`Coarse.lean`), so they contain no further information on the field, and the law of the field given all of them is the same. The covariance under `E_{r,h_r}` is then a
conditional covariance (`Disintegration.lean`).
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Matrix

namespace Phi44Eps.Proofs

namespace Chain

variable {N : ℕ} [NeZero N] {ε : ℝ} {g : ℝ≥0∞} {lam : ℝ} {R : ℝ≥0∞} {h : TorusField N} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {φ : Ω → TorusField N}
  {H : ℝ → Ω → TorusField N} {r : ℝ}

/-- The law of `h_r` in a chain, and the law of `(h_r, φ)`: that of `h_r` followed by the kernel `k ↦ E_{r,k}`. -/
private theorem map_obs (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 5) (hg : IsFerroParam g (-lam)) (hb : IsChainBase R h) (hch : IsTorusChain N ε g lam R h φ H P) (hr : r ∈ chainLengths R) :
    P.map (H r) = torusObsLaw N ε g lam r R h ∧ P.map (fun ω => (H r ω, φ ω)) = P.map (H r) ⊗ₘ fieldKernel N ε g lam r := by
  have hpair := observationPairLaw N ε g lam R h hε hε1 hg hb Ω P φ H hch r hr
  have hm : Measurable fun ω => (φ ω, H r ω) := hch.measurable_field.prodMk (hch.measurable_obs r hr)
  have h1 : P.map (H r) = torusObsLaw N ε g lam r R h := by
    rw [torusObsLaw, ← hpair, Measure.map_map measurable_snd hm]
    rfl
  refine ⟨h1, ?_⟩
  rw [h1, ← pairLaw_swap hε hε1 hg.1 lam hr h, ← hpair, Measure.map_map measurable_swap hm]
  rfl

/-- Given the coarse observations the field has the law `E_{r,h_r}`. -/
private theorem hasConditionalLaw_field (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 5) (hg : IsFerroParam g (-lam)) (hb : IsChainBase R h) (hch : IsTorusChain N ε g lam R h φ H P)
    (hr : 0 < r) (hrR : ENNReal.ofReal r < R) :
    HasConditionalLaw (fun ω => torusCutLaw N ε g lam r (H r ω)) φ P (obsSigma H (coarseLengths r R)) := by
  have hP := hch.isProbabilityMeasure
  have hK := isMarkovKernel_fieldKernel (N := N) ε hg.1 lam r
  have hrc := mem_chainLengths_of_lt hr hrR
  have hrC : r ∈ coarseLengths r R := ⟨le_rfl, hrR.le⟩
  have hφ := hch.measurable_field
  have hHr := hch.measurable_obs r hrc
  let M (u : ℝ) := torusWindowMatrix N ε u R * (torusWindowMatrix N ε r R)⁻¹
  let Ψ : TorusField N × (coarseLengths r R → TorusField N) → coarseLengths r R → TorusField N := fun p u => h + M u *ᵥ (p.1 - h) + p.2 u
  have hΨ : Measurable Ψ := Measurable.of_eval fun u =>
    (((measurable_mulVec (M u)).comp (measurable_fst.sub_const h)).const_add h).add ((measurable_pi_apply u).comp measurable_snd)
  let e : (coarseLengths r R → TorusField N) → TorusField N := fun w => w ⟨r, hrC⟩
  have he : Measurable e := measurable_pi_apply _
  let Z := obsPath (coarseNoise N ε r R h H) (coarseLengths r R)
  have hZ : Measurable Z := Measurable.of_eval fun u =>
    ((hch.measurable_obs u (coarse_subset hr u.2)).sub_const h).sub ((measurable_mulVec (M u)).comp (hHr.sub_const h))
  have hW (ω : Ω) : Ψ (H r ω, Z ω) = obsPath H (coarseLengths r R) ω := by
    funext u
    change h + M u *ᵥ (H r ω - h) + (H u ω - h - M u *ᵥ (H r ω - h)) = H u ω
    abel
  have hind : IndepFun (fun ω => (φ ω, H r ω)) Z P := by
    have hev : Measurable fun p : TorusField N × (Ioc 0 r → TorusField N) => (p.1, p.2 ⟨r, hr, le_rfl⟩) :=
      measurable_fst.prodMk ((measurable_pi_apply _).comp measurable_snd)
    exact (indepFun_coarse hε hε1 hch hr hrR).comp hev measurable_id
  have hdis := map_prod_coarse hHr hφ hZ (map_obs hε hε1 hg hb hch hrc).2 hind hΨ he fun ω => by rw [hW]; rfl
  simp only [hW] at hdis
  have hWm : Measurable (obsPath H (coarseLengths r R)) := Measurable.of_eval fun u => hch.measurable_obs u (coarse_subset hr u.2)
  exact fun F hF hi => condExp_kernel hWm hφ hdis hF hi

end Chain

/-- **Lemma 9.7(i), The chain of observations** (`Phi44Eps.ObservationChain.partConditionalLaw.Stmt`). -/
theorem observationChainConditionalLaw : Phi44Eps.ObservationChain.partConditionalLaw.Stmt := by
  intro N _ ε g lam R h hε hε1 hg hb Ω _ P φ H hch r hr hrR
  have hS := ObsEnergy.torusWindowMatrix_posDef (N := N) hε (by linarith) hr hrR
  have hZ := ObsEnergy.torusZTop_pos (N := N) hg.1 ε lam R h
  refine ⟨⟨Chain.hasConditionalLaw_field hε hε1 hg hb hch hr hrR, Chain.fineNoise hch hr hrR, Chain.indepFun_fine hch hr hrR⟩, hS, hZ, ?_⟩
  rw [(Chain.map_obs hε hε1 hg hb hch (Chain.mem_chainLengths_of_lt hr hrR)).1, ObsEnergy.torusObsLaw_eq_gibbsMeasure hg.1 ε lam r R h hS, gibbsMeasure]
  congr 1
  funext k
  rw [observationEnergy, neg_neg, Real.exp_log (mul_pos (div_pos (ObsEnergy.torusZ_pos hg.1 ε lam r k) hZ) (ObsEnergy.gaussianDensity_pos hS h k))]

/-- **The conditional covariance** (`Phi44Eps.MeanConditionalCovariance.Stmt`). -/
theorem meanConditionalCovariance : Phi44Eps.MeanConditionalCovariance.Stmt := by
  intro N _ ε g lam R h hε hε1 hg hb Ω _ P φ H hch r hr F F' hF hF' hL hL'
  have hP := hch.isProbabilityMeasure
  have hK := Chain.isMarkovKernel_fieldKernel (N := N) ε hg.1 lam r
  have hφ := hch.measurable_field
  have hHr := hch.measurable_obs r hr
  obtain ⟨h1, h2⟩ := Chain.map_obs hε hε1 hg hb hch hr
  rw [← hch.field_law] at hL hL'
  have hi : Integrable (fun ω => F (φ ω)) P := ((memLp_map_measure_iff hF.aestronglyMeasurable hφ.aemeasurable).1 hL).integrable one_le_two
  have h3 := Chain.conditionalCovariance hHr hφ h2 hF hF' hL hL'
  rw [h1] at h3
  exact ⟨h3.1, h3.2.1, Chain.condExp_kernel hHr hφ h2 hF hi, h3.2.2⟩

end Phi44Eps.Proofs
