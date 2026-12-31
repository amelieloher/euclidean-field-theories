module

public import Phi44Eps.Statements.S16.Facts
import Phi44Eps.Proofs.S9.Chain.Bayes
import Phi44Eps.Proofs.S9.Chain.Coarse
import Phi44Eps.Proofs.S9.ChainExists.Existence
import Phi44Eps.Proofs.S9.ChainExists.PairLaw
import Phi44Eps.Proofs.S16.Laws.Joint
import Phi44Eps.Proofs.S16.Laws.Matrices
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# The conditional laws of the observations and e.obs.backward

Paper `paper/phi44eps.tex`, lines 5992–5997 and 6305. The targets are `observationTower` and `backwardObservation`. Both are read off from one chain that belongs to `(R,h)`: the law of
`(h_t, (φ, h_s))` is the mixture of `Joint.lean`, and by Lemma 9.7(ii) it is also the image of the law of `(φ, h_s)` and of an independent Gaussian noise.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Matrix MatrixOrder

namespace Phi44Eps.Proofs

namespace ObsLaws

/-- The marginal of a mixture `∫ δ_k ⊗ ν_k dμ(k)`. -/
private theorem map_snd_bind {E F : Type} [MeasurableSpace E] [MeasurableSpace F] {μ : Measure E} {ν : E → Measure F} (hν : Measurable ν)
    (hν' : Measurable fun k => (ν k).map fun q => (k, q)) : (μ.bind fun k => (ν k).map fun q => (k, q)).map Prod.snd = μ.bind ν := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have hf' : Measurable fun p : E × F => f p.2 := hf.comp measurable_snd
  rw [lintegral_map hf measurable_snd, Measure.lintegral_bind hν'.aemeasurable hf'.aemeasurable, Measure.lintegral_bind hν.aemeasurable hf.aemeasurable]
  exact lintegral_congr fun k => lintegral_map hf' measurable_prodMk_left

end ObsLaws

/-- **The conditional laws** (`Phi44Eps.ObservationTower.Stmt`, line 5992). -/
theorem observationTower : Phi44Eps.ObservationTower.Stmt := by
  intro M hM R h hb s hs hsR
  have hg := hM.param
  refine ⟨ObsLaws.isProbabilityMeasure_cutLawTop hg.1 R h, ObsLaws.isProbabilityMeasure_pairLaw hg.1 s R h, ObsLaws.isProbabilityMeasure_obsLaw hg.1 s R h, fun t hst htR => ?_, ?_, ?_⟩
  · have ht := hs.trans_le hst
    have hm : Measurable fun k => M.pairLaw s (.ofReal t) k := ObsLaws.measurable_pairLaw hg.1 s ht
    refine ⟨hm, ?_⟩
    obtain ⟨Ω, _, P, φ, H, hch⟩ := observationChainExists.1 M.N M.ε M.g M.lam R h hM.ε_nonneg hM.ε_le hg hb
    have hφ := hch.measurable_field
    have hHs := hch.measurable_obs s ⟨hs, hsR⟩
    have hHt := hch.measurable_obs t ⟨ht, htR⟩
    have h1 := congrArg (Measure.map Prod.snd) (ObsLaws.joint_law hM.ε_nonneg hM.ε_le hg hb hch hs hst htR)
    rw [Measure.map_map measurable_snd (hHt.prodMk (hφ.prodMk hHs)), ObsLaws.map_snd_bind (ObsLaws.measurable_pairLaw hg.1 s ht) (ObsLaws.measurable_pairLaw_mk hg.1 s ht)] at h1
    exact (observationPairLaw M.N M.ε M.g M.lam R h hM.ε_nonneg hM.ε_le hg hb Ω P φ H hch s ⟨hs, hsR⟩).symm.trans h1
  · have e : (fun q => M.spinLaw (.ofReal s) q) = Chain.fieldKernel M.N M.ε M.g M.lam s := funext fun q => ObsLaws.cutLawTop_ofReal hs q
    rw [e]
    exact (Chain.fieldKernel M.N M.ε M.g M.lam s).measurable
  · have hK := Chain.isMarkovKernel_fieldKernel (N := M.N) M.ε hg.1 M.lam s
    have hP := ObsLaws.isProbabilityMeasure_obsLaw (N := M.N) (ε := M.ε) (lam := M.lam) hg.1 s R h
    have hsw := Chain.pairLaw_swap (N := M.N) hM.ε_nonneg hM.ε_le hg.1 M.lam (r := s) (R := R) ⟨hs, hsR⟩ h
    have hk (q : M.Fld) : (M.spinLaw (.ofReal s) q).map (fun φ => (φ, q)) = (Kernel.id ×ₖ Chain.fieldKernel M.N M.ε M.g M.lam s).map Prod.swap q := by
      rw [Kernel.map_apply _ measurable_swap, Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod, Measure.map_map measurable_swap measurable_prodMk_left, Chain.fieldKernel_apply,
        ← ObsLaws.cutLawTop_ofReal hs]
      rfl
    have hm : Measurable fun q : M.Fld => (M.spinLaw (.ofReal s) q).map fun φ => (φ, q) := by
      rw [funext hk]
      exact Kernel.measurable _
    refine Measure.ext_of_lintegral _ fun f hf => ?_
    have hfs : Measurable fun p : M.Fld × M.Fld => f p.swap := hf.comp measurable_swap
    have h1 : ∫⁻ p, f p ∂M.pairLaw s R h = ∫⁻ p, f p.swap ∂(M.pairLaw s R h).map Prod.swap := (lintegral_map hfs measurable_swap).symm
    rw [h1, Measure.lintegral_bind hm.aemeasurable hf.aemeasurable]
    change ∫⁻ p, f p.swap ∂(torusObsPairLaw M.N M.ε M.g M.lam s R h).map Prod.swap = _
    rw [hsw, Measure.lintegral_compProd hfs]
    refine lintegral_congr fun q => ?_
    rw [lintegral_map hf measurable_prodMk_right, Chain.fieldKernel_apply, ← ObsLaws.cutLawTop_ofReal hs]
    rfl

/-- **The coarser observation as a function of the finer one** (`Phi44Eps.BackwardObservation.Stmt`, lines 5994 and 6305). -/
theorem backwardObservation : Phi44Eps.BackwardObservation.Stmt := by
  intro M hM R h hb
  have hg := hM.param
  refine ⟨fun s s' hs hss hR => ?_, fun ρ hρ hρR => ObsLaws.hatNoise_cov hM hρ hρR⟩
  have hs' := hs.trans hss
  have hsR : ENNReal.ofReal s < R := ((ENNReal.ofReal_lt_ofReal_iff hs').2 hss).trans_le hR
  have hpsd := ObsLaws.posSemidef_backward (N := M.N) hM.ε_nonneg hM.ε_le hs hss hR
  obtain ⟨Ω, _, P, φ, H, hch⟩ := observationChainExists.1 M.N M.ε M.g M.lam R h hM.ε_nonneg hM.ε_le hg hb
  obtain ⟨hpd, hn, hind⟩ := observationChainCoarse M.N M.ε M.g M.lam R h hM.ε_nonneg hM.ε_le hg hb Ω P φ H hch s hs hsR
  refine ⟨hpd, hpsd, ?_⟩
  have hP := hch.isProbabilityMeasure
  have hφ := hch.measurable_field
  have hHs := hch.measurable_obs s ⟨hs, hsR.le⟩
  have hHs' := hch.measurable_obs s' ⟨hs', hR⟩
  have hsc : s' ∈ coarseLengths s R := ⟨hss.le, hR⟩
  let A : M.Mat := M.window s' R * (M.window s R)⁻¹
  let Z : Ω → M.Fld := coarseNoise M.N M.ε s R h H s'
  have hZe (ω : Ω) : Z ω = H s' ω - h - A *ᵥ (H s ω - h) := rfl
  have hZ : Measurable Z := (hHs'.sub_const h).sub ((Chain.measurable_mulVec A).comp (hHs.sub_const h))
  have hcomm : Commute (M.window s R)⁻¹ (M.window s' R) := ObsLaws.commute_inv (ObsLaws.isUnit_det hpd) (ObsLaws.commute_window _ _ _ _)
  have hC : M.window s' R - M.window s' R * (M.window s R)⁻¹ * M.window s' R = M.window s' R * (1 - M.window s' R * (M.window s R)⁻¹) := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc, hcomm.eq]
  have hlaw : P.map Z = centredGaussian (M.window s' R * (1 - M.window s' R * (M.window s R)⁻¹)) :=
    ObsLaws.map_eq_centredGaussian hZ (hn.gaussian.comp_right fun x : TorusSite M.N => ((⟨s', hsc⟩ : coarseLengths s R), x)) (hn.mean_zero s' hsc) hpsd fun x y => by
      rw [hn.covariance s' hsc s' hsc x y, max_self, ← hC]
      rfl
  have hind' : IndepFun (fun ω => (φ ω, H s ω)) Z P :=
    hind.comp (φ := fun p : M.Fld × (Ioc 0 s → M.Fld) => (p.1, p.2 ⟨s, hs, le_rfl⟩)) (ψ := fun f : coarseLengths s R → M.Fld => f ⟨s', hsc⟩)
      (measurable_fst.prodMk ((measurable_pi_apply _).comp measurable_snd)) (measurable_pi_apply _)
  have hprod := hind'.map_prod_eq_prod_map_map (hφ.prodMk hHs).aemeasurable hZ.aemeasurable
  rw [hlaw, observationPairLaw M.N M.ε M.g M.lam R h hM.ε_nonneg hM.ε_le hg hb Ω P φ H hch s ⟨hs, hsR.le⟩] at hprod
  have hm : Measurable fun p : (M.Fld × M.Fld) × M.Fld => (h + A *ᵥ (p.1.2 - h) + p.2, p.1) :=
    (by fun_prop : Continuous fun p : (M.Fld × M.Fld) × M.Fld => (h + A *ᵥ (p.1.2 - h) + p.2, p.1)).measurable
  refine (ObsLaws.joint_law hM.ε_nonneg hM.ε_le hg hb hch hs hss.le hR).symm.trans ?_
  change _ = ((torusObsPairLaw M.N M.ε M.g M.lam s R h).prod _).map _
  rw [← hprod, Measure.map_map hm ((hφ.prodMk hHs).prodMk hZ)]
  congr 1
  funext ω
  simp only [Function.comp_apply, hZe]
  congr 1
  abel

end Phi44Eps.Proofs
