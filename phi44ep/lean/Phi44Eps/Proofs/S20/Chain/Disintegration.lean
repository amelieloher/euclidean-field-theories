module

public import Phi44Eps.Statements.S20.ChainStatements
import Phi44Eps.Proofs.S20.Chain.Coarse
import Phi44Eps.Proofs.S20.Chain.Kernel
import Phi44Eps.Proofs.S9.Chain.Bayes
import Phi44Eps.Proofs.S9.Chain.Coarse
import Phi44Eps.Proofs.S9.Chain.Disintegration
import Phi44Eps.Proofs.S9.Chain.Main
import Phi44Eps.Proofs.S9.ChainExists.PairLaw
import Phi44Eps.Proofs.Foundations.FerroLaw.Probability
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# From chains with a fixed base to conditional means

Paper `paper/phi44eps.tex`, line 8901 and Lemma 9.7(i). The target is `chainDisintegration`.

Let `r < R`. In a chain with the base `(R,h)` one has `h_s = h_r + D_{s,r} φ + ζ'_s` for `s ≤ r`. Given the observations at the lengths `≥ r` the field has the law `E_{r,h_r}`, and `ζ'` is independent of them and of the field. On the product of
`E_{r,k}` with the given probability space the variables `ψ` and `k + D_{s,r} ψ + ζ'_s` are a chain with the base `(r,k)` (`isTorusChain_product`). So the mean `m(k)` is an explicit integral, and no uniqueness of the law of the paths is
needed. For `r = R` the observation `h_r` is almost surely `h`.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Matrix

namespace Phi44Eps.Proofs

namespace LowerChainPath

/-! ### A Gaussian noise on a product space -/

/-- A Gaussian noise read through a measure preserving map. -/
private theorem isGaussianNoise_comp {X Ω Ω' : Type} [Fintype X] [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'} {S : Set ℝ}
    {C : ℝ → ℝ → X → X → ℝ} {ζ : ℝ → Ω → X → ℝ} (hn : IsGaussianNoise S C ζ P) {p : Ω' → Ω} (hp : MeasurePreserving p P' P) :
    IsGaussianNoise S C (fun s ω => ζ s (p ω)) P' := by
  have hae {f : Ω → ℝ} (hf : AEMeasurable f P) : AEMeasurable f (P'.map p) := by rwa [hp.map_eq]
  have hm (s : ℝ) (hs : s ∈ S) (x : X) : AEMeasurable (fun ω => ζ s ω x) P := hn.gaussian.aemeasurable (⟨s, hs⟩, x)
  refine ⟨⟨fun I => ?_⟩, fun s hs x => ?_, fun s hs s' hs' x y => ?_, hp.quasiMeasurePreserving.ae hn.continuous⟩
  · have h1 := hn.gaussian.hasGaussianLaw I
    have h2 := h1.aemeasurable
    rw [← hp.map_eq] at h2
    refine ⟨h2.comp_aemeasurable hp.measurable.aemeasurable, ?_⟩
    have h3 := h1.isGaussian_map
    rw [← hp.map_eq, AEMeasurable.map_map_of_aemeasurable h2 hp.measurable.aemeasurable] at h3
    exact h3
  · rw [← hn.mean_zero s hs x, ← hp.map_eq, integral_map hp.measurable.aemeasurable (hae (hm s hs x)).aestronglyMeasurable]
  · rw [← hn.covariance s hs s' hs' x y, ← hp.map_eq, covariance_map (hae (hm s hs x)).aestronglyMeasurable (hae (hm s' hs' y)).aestronglyMeasurable hp.measurable.aemeasurable]
    rfl

/-! ### The chain on the product space -/

variable {N : ℕ} [NeZero N] {ε : ℝ} {g : ℝ≥0∞} {lam : ℝ} {R : ℝ≥0∞} {h : TorusField N} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {φ : Ω → TorusField N}
  {H : ℝ → Ω → TorusField N} {r : ℝ}

/-- The noise `ζ'_s = h_s - h_r - D_{s,r} φ` of the finer observations. -/
private noncomputable def fine (ε r : ℝ) (φ : Ω → TorusField N) (H : ℝ → Ω → TorusField N) (s : ℝ) (ω : Ω) : TorusField N :=
  H s ω - H r ω - torusWindowMatrix N ε s (.ofReal r) *ᵥ φ ω

omit [MeasurableSpace Ω] in
private theorem obsNoise_eq (D : ℝ → Matrix (TorusSite N) (TorusSite N) ℝ) (k φ : Ω → TorusField N) (H : ℝ → Ω → TorusField N) (s : ℝ) (ω : Ω) :
    obsNoise D k φ H s ω = H s ω - k ω - D s *ᵥ φ ω := by
  funext x
  simp only [obsNoise, tsum_fintype, Pi.sub_apply, Matrix.mulVec, dotProduct]

private theorem measurable_fine (hch : IsTorusChain N ε g lam R h φ H P) (hr : r ∈ chainLengths R) {s : ℝ} (hs : s ∈ Ioc 0 r) : Measurable (fine ε r φ H s) :=
  ((hch.measurable_obs s (Chain.fine_subset hr hs)).sub (hch.measurable_obs r hr)).sub ((Chain.measurable_mulVec _).comp hch.measurable_field)

/-- The field and the finer observations as a function of `h_r = k`, the field and the noise. -/
private noncomputable def build (N : ℕ) [NeZero N] (ε r : ℝ) (p : TorusField N × (TorusField N × (Ioc 0 r → TorusField N))) : TorusField N × (Ioc 0 r → TorusField N) :=
  (p.2.1, fun s => p.1 + torusWindowMatrix N ε s (.ofReal r) *ᵥ p.2.1 + p.2.2 s)

private theorem measurable_build : Measurable (build N ε r) := by
  refine measurable_snd.fst.prodMk (Measurable.of_eval fun s => ?_)
  exact (measurable_fst.add ((Chain.measurable_mulVec _).comp measurable_snd.fst)).add ((measurable_pi_apply s).comp measurable_snd.snd)

/-- The field with the law `E_{r,k}` and the observations `k + D_{s,r} ψ + ζ'_s` belong to the base `(r,k)`. -/
private theorem isTorusChain_product (hg : 0 < g) (hch : IsTorusChain N ε g lam R h φ H P) (hr : r ∈ chainLengths R) (hc : IsTorusConditionalChain N ε g lam r R φ H P)
    (k : TorusField N) : IsTorusChain N ε g lam (.ofReal r) k (Prod.fst : TorusField N × Ω → TorusField N)
      (fun s p => k + torusWindowMatrix N ε s (.ofReal r) *ᵥ p.1 + fine ε r φ H s p.2) ((torusCutLaw N ε g lam r k).prod P) := by
  have hP := hch.isProbabilityMeasure
  have hL : IsProbabilityMeasure (torusCutLaw N ε g lam r k) := isProbabilityMeasure_ferroLaw hg _ _ _
  have hS := Chain.chainLengths_ofReal hr.1
  have hZ (s : ℝ) (hs : s ∈ chainLengths (.ofReal r)) : Measurable (fine ε r φ H s) := measurable_fine hch hr (hS ▸ hs)
  have e1 : obsNoise (fun s => torusWindowMatrix N ε s (.ofReal r)) (H r) φ H = fine ε r φ H := funext fun s => funext fun ω => obsNoise_eq _ _ _ _ s ω
  have e2 : obsNoise (fun s => torusWindowMatrix N ε s (.ofReal r)) (fun _ => k) (Prod.fst : TorusField N × Ω → TorusField N)
      (fun s p => k + torusWindowMatrix N ε s (.ofReal r) *ᵥ p.1 + fine ε r φ H s p.2) = fun s p => fine ε r φ H s p.2 := by
    funext s p
    rw [obsNoise_eq]
    abel
  have hn := hc.noise
  rw [e1] at hn
  refine ⟨inferInstance, measurable_fst, fun s hs => ?_, ?_, ?_, ?_⟩
  · exact (((Chain.measurable_mulVec _).comp measurable_fst).const_add k).add ((hZ s hs).comp measurable_snd)
  · rw [Measure.map_fst_prod, measure_univ, one_smul, torusCutLawTop, torusCutLaw, torusCutKernelTop, ite_eq_right ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hr.1.le]
  · rw [e2]
    exact isGaussianNoise_comp hn measurePreserving_snd
  · rw [e2]
    exact indepFun_prod measurable_id (Measurable.of_eval fun s : chainLengths (.ofReal r) => hZ s s.2)

/-! ### The joint law -/

/-- The law of the coarse observations, the field and the noise of the finer observations. -/
private theorem map_joint (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 5) (hg : IsFerroParam g (-lam)) (hb : IsChainBase R h) (hch : IsTorusChain N ε g lam R h φ H P)
    (hr : 0 < r) (hrR : ENNReal.ofReal r < R) (hc : IsTorusConditionalChain N ε g lam r R φ H P) (hrC : r ∈ coarseLengths r R) :
    P.map (fun ω => (obsPath H (coarseLengths r R) ω, (φ ω, obsPath (fine ε r φ H) (Ioc 0 r) ω))) =
      P.map (obsPath H (coarseLengths r R)) ⊗ₘ
        ((Chain.fieldKernel N ε g lam r).comap (fun w : coarseLengths r R → TorusField N => w ⟨r, hrC⟩) (measurable_pi_apply _) ×ₖ
          Kernel.const _ (P.map (obsPath (fine ε r φ H) (Ioc 0 r)))) := by
  have hP := hch.isProbabilityMeasure
  have hK := Chain.isMarkovKernel_fieldKernel (N := N) ε hg.1 lam r
  have hrc := Chain.mem_chainLengths_of_lt hr hrR
  have hφ := hch.measurable_field
  have hHr := hch.measurable_obs r hrc
  have hWm : Measurable (obsPath H (coarseLengths r R)) := Measurable.of_eval fun u => hch.measurable_obs u (Chain.coarse_subset hr u.2)
  have hZm : Measurable (obsPath (fine ε r φ H) (Ioc 0 r)) := Measurable.of_eval fun s => measurable_fine hch hrc s.2
  -- the law of the coarse observations and the field
  have hpair := observationPairLaw N ε g lam R h hε hε1 hg hb Ω P φ H hch r hrc
  have hm : Measurable fun ω => (φ ω, H r ω) := hφ.prodMk hHr
  have h0 : P.map (fun ω => (H r ω, φ ω)) = P.map (H r) ⊗ₘ Chain.fieldKernel N ε g lam r := by
    have h1 : P.map (H r) = torusObsLaw N ε g lam r R h := by
      rw [torusObsLaw, ← hpair, Measure.map_map measurable_snd hm]
      rfl
    rw [h1, ← Chain.pairLaw_swap hε hε1 hg.1 lam hrc h, ← hpair, Measure.map_map measurable_swap hm]
    rfl
  let A (u : ℝ) := torusWindowMatrix N ε u R * (torusWindowMatrix N ε r R)⁻¹
  let Ψ : TorusField N × (coarseLengths r R → TorusField N) → coarseLengths r R → TorusField N := fun p u => h + A u *ᵥ (p.1 - h) + p.2 u
  have hΨ : Measurable Ψ := Measurable.of_eval fun u =>
    (((Chain.measurable_mulVec (A u)).comp (measurable_fst.sub_const h)).const_add h).add ((measurable_pi_apply u).comp measurable_snd)
  let Z := obsPath (coarseNoise N ε r R h H) (coarseLengths r R)
  have hZ : Measurable Z := Measurable.of_eval fun u =>
    ((hch.measurable_obs u (Chain.coarse_subset hr u.2)).sub_const h).sub ((Chain.measurable_mulVec (A u)).comp (hHr.sub_const h))
  have hW (ω : Ω) : Ψ (H r ω, Z ω) = obsPath H (coarseLengths r R) ω := by
    funext u
    change h + A u *ᵥ (H r ω - h) + (H u ω - h - A u *ᵥ (H r ω - h)) = H u ω
    abel
  have hind : IndepFun (fun ω => (φ ω, H r ω)) Z P := by
    have hev : Measurable fun p : TorusField N × (Ioc 0 r → TorusField N) => (p.1, p.2 ⟨r, hr, le_rfl⟩) :=
      measurable_fst.prodMk ((measurable_pi_apply _).comp measurable_snd)
    exact (Chain.indepFun_coarse hε hε1 hch hr hrR).comp hev measurable_id
  have hdis := Chain.map_prod_coarse hHr hφ hZ h0 hind hΨ (measurable_pi_apply (⟨r, hrC⟩ : coarseLengths r R)) fun ω => by rw [hW]; rfl
  simp only [hW] at hdis
  -- the noise is independent of both
  refine map_prod_indep hWm hφ hZm hdis ?_
  have e1 : obsNoise (fun s => torusWindowMatrix N ε s (.ofReal r)) (H r) φ H = fine ε r φ H := funext fun s => funext fun ω => obsNoise_eq _ _ _ _ s ω
  have hi := hc.indep
  rw [e1, Chain.chainLengths_ofReal hr] at hi
  exact hi.comp measurable_swap measurable_id

/-! ### The case `r = R` -/

private theorem centredGaussian_zero {X : Type} [Fintype X] [DecidableEq X] : centredGaussian (0 : Matrix X X ℝ) = Measure.dirac 0 := by
  have h : multivariateGaussian (0 : EuclideanSpace ℝ X) (0 : Matrix X X ℝ) = Measure.dirac 0 := by
    simp [multivariateGaussian]
  rw [centredGaussian, h]
  exact Measure.map_dirac' (WithLp.measurable_ofLp 2 (X → ℝ)) 0

/-- At the base length the observation is `h`. -/
private theorem obs_base (hr : 0 < r) (hch : IsTorusChain N ε g lam (.ofReal r) h φ H P) : ∀ᵐ ω ∂P, H r ω = h := by
  have hrc : r ∈ chainLengths (.ofReal r) := ⟨hr, le_rfl⟩
  have e0 : torusWindowMatrix N ε r (.ofReal r) = 0 := by
    funext x y
    rw [torusWindowMatrix, torusWindowKernel_ofReal N ε r hr, sub_self]
    rfl
  have h1 := (map_noise hch.noise hrc (Chain.measurable_chainNoise hch hrc)).2
  have h2 : Matrix.of (torusWindowMatrix N ε (max r r) (.ofReal r)) = 0 := by rw [max_self, e0]; rfl
  rw [h2, centredGaussian_zero] at h1
  have h3 : ∀ᵐ ω ∂P, Chain.chainNoise N ε (.ofReal r) h φ H r ω = 0 := by
    refine ae_of_ae_map (p := fun z => z = 0) (Chain.measurable_chainNoise hch hrc).aemeasurable ?_
    exact h1 ▸ (ae_dirac_iff (measurableSet_singleton (0 : TorusField N))).2 rfl
  filter_upwards [h3] with ω hω
  rw [Chain.chainNoise_eq, e0, Matrix.zero_mulVec, sub_zero] at hω
  exact sub_eq_zero.1 hω

end LowerChainPath

open LowerChainPath in
/-- **From chains with a fixed base to conditional means** (`Phi44Eps.ChainDisintegration.Stmt`). -/
theorem chainDisintegration : Phi44Eps.ChainDisintegration.Stmt := by
  intro N _ ε g lam R h hε hε1 hg hb Ω _ P φ H hch r hrc
  have hP := hch.isProbabilityMeasure
  have hr := hrc.1
  have hHr := hch.measurable_obs r hrc
  have hφ := hch.measurable_field
  have hfm : Measurable fun ω => (φ ω, obsPath H (Ioc 0 r) ω) := hφ.prodMk (Measurable.of_eval fun s => hch.measurable_obs s (Chain.fine_subset hrc s.2))
  have hWm : Measurable (obsPath H (coarseLengths r R)) := Measurable.of_eval fun u => hch.measurable_obs u (Chain.coarse_subset hr u.2)
  have hobs : torusObsLaw N ε g lam r R h = P.map (H r) := by
    rw [torusObsLaw, ← observationPairLaw N ε g lam R h hε hε1 hg hb Ω P φ H hch r hrc, Measure.map_map measurable_snd (hφ.prodMk hHr)]
    rfl
  rw [hobs]
  rcases hrc.2.lt_or_eq with hrR | rfl
  · have hc := (observationChainConditionalLaw N ε g lam R h hε hε1 hg hb Ω P φ H hch r hr hrR).1
    have hrC : r ∈ coarseLengths r R := ⟨le_rfl, hrR.le⟩
    have hK := Chain.isMarkovKernel_fieldKernel (N := N) ε hg.1 lam r
    have hZm : Measurable (obsPath (fine ε r φ H) (Ioc 0 r)) := Measurable.of_eval fun s => measurable_fine hch hrc s.2
    have hPZ : IsProbabilityMeasure (P.map (obsPath (fine ε r φ H) (Ioc 0 r))) := (Measure.isProbabilityMeasure_map_iff hZm.aemeasurable).2 inferInstance
    have hj := map_joint hε hε1 hg hb hch hr hrR hc hrC
    have he : Measurable fun w : coarseLengths r R → TorusField N => w ⟨r, hrC⟩ := measurable_pi_apply _
    have hB : Measurable fun p : (coarseLengths r R → TorusField N) × (TorusField N × (Ioc 0 r → TorusField N)) => build N ε r (p.1 ⟨r, hrC⟩, p.2) :=
      measurable_build.comp ((he.comp measurable_fst).prodMk measurable_snd)
    have hBe (ω : Ω) : build N ε r (H r ω, (φ ω, obsPath (fine ε r φ H) (Ioc 0 r) ω)) = (φ ω, obsPath H (Ioc 0 r) ω) := by
      refine Prod.ext rfl (funext fun s => ?_)
      change H r ω + _ *ᵥ φ ω + (H s ω - H r ω - _ *ᵥ φ ω) = H s ω
      abel
    -- the mean for the base `(r,k)`
    have hq (k : TorusField N) : Measurable fun q : TorusField N × (Ioc 0 r → TorusField N) => build N ε r (k, q) := measurable_build.comp measurable_prodMk_left
    have hid : Measurable (Prod.map id (obsPath (fine ε r φ H) (Ioc 0 r)) : TorusField N × Ω → _) := measurable_id.prodMap hZm
    have hmap (k : TorusField N) : ((torusCutLaw N ε g lam r k).prod P).map (Prod.map id (obsPath (fine ε r φ H) (Ioc 0 r))) =
        (torusCutLaw N ε g lam r k).prod (P.map (obsPath (fine ε r φ H) (Ioc 0 r))) := by
      have hL : IsProbabilityMeasure (torusCutLaw N ε g lam r k) := isProbabilityMeasure_ferroLaw hg.1 _ _ _
      rw [← Measure.map_prod_map _ _ measurable_id hZm, Measure.map_id]
    refine ⟨fun Φ m hΦ hm hmk => ?_, fun Φ m hΦ hi hmk => ?_⟩
    · have h1 (k : TorusField N) : ∫⁻ q, Φ (build N ε r (k, q)) ∂(torusCutLaw N ε g lam r k).prod (P.map (obsPath (fine ε r φ H) (Ioc 0 r))) = m k := by
        rw [← hmk k _ _ _ _ (isTorusChain_product hg.1 hch hrc hc k), ← hmap,
          lintegral_map (show Measurable fun q => Φ (build N ε r (k, q)) from hΦ.comp (hq k)) hid]
        rfl
      rw [lintegral_map hm hHr]
      have h2 := lintegral_map (μ := P) (hΦ.comp hB) (hWm.prodMk (hφ.prodMk hZm))
      rw [hj, Measure.lintegral_compProd (hΦ.comp hB), lintegral_map (hΦ.comp hB).lintegral_kernel_prod_right' hWm] at h2
      simp only [Kernel.prod_apply, Kernel.comap_apply, Kernel.const_apply, Chain.fieldKernel_apply, Function.comp_apply] at h2
      refine Eq.trans ?_ (h2.symm.trans (lintegral_congr fun ω => h1 (H r ω)))
      exact lintegral_congr fun ω => congrArg Φ (hBe ω).symm
    · have h1 (k : TorusField N) : ∫ q, Φ (build N ε r (k, q)) ∂(torusCutLaw N ε g lam r k).prod (P.map (obsPath (fine ε r φ H) (Ioc 0 r))) = m k := by
        rw [← hmk k _ _ _ _ (isTorusChain_product hg.1 hch hrc hc k), ← hmap,
          integral_map hid.aemeasurable (show Measurable fun q => Φ (build N ε r (k, q)) from hΦ.comp (hq k)).aestronglyMeasurable]
        rfl
      have e : (fun ω => (Φ ∘ fun p : (coarseLengths r R → TorusField N) × (TorusField N × (Ioc 0 r → TorusField N)) => build N ε r (p.1 ⟨r, hrC⟩, p.2))
          (obsPath H (coarseLengths r R) ω, (φ ω, obsPath (fine ε r φ H) (Ioc 0 r) ω))) = fun ω => Φ (φ ω, obsPath H (Ioc 0 r) ω) :=
        funext fun ω => congrArg Φ (hBe ω)
      have h2 := condExp_compProd hWm (hφ.prodMk hZm) hj (hΦ.comp hB) (by rw [e]; exact hi)
      rw [e] at h2
      refine h2.trans (.of_forall fun ω => ?_)
      simp only [Kernel.prod_apply, Kernel.comap_apply, Kernel.const_apply, Chain.fieldKernel_apply, Function.comp_apply]
      exact h1 (H r ω)
  · have h0 := obs_base hr hch
    refine ⟨fun Φ m hΦ hm hmk => ?_, fun Φ m hΦ hi hmk => ?_⟩
    · rw [hmk h Ω P φ H hch, lintegral_map hm hHr, lintegral_congr_ae (h0.mono fun ω hω => by rw [hω])]
      simp
    · have hX : Measurable fun ω => Φ (φ ω, obsPath H (Ioc 0 r) ω) := hΦ.comp hfm
      have hWc : (fun _ => fun _ => h) =ᵐ[P] obsPath H (coarseLengths r (.ofReal r)) := by
        filter_upwards [h0] with ω hω
        funext u
        have hu : (u : ℝ) = r := le_antisymm ((ENNReal.ofReal_le_ofReal_iff hr.le).1 u.2.2) u.2.1
        change h = H u ω
        rw [hu, hω]
      have hind : IndepFun (obsPath H (coarseLengths r (.ofReal r))) (fun ω => Φ (φ ω, obsPath H (Ioc 0 r) ω)) P :=
        (indepFun_const_left _ _).congr hWc .rfl
      have h2 := condExp_indep hWm hX hind (F := Prod.snd) measurable_snd hi
      refine h2.trans ?_
      filter_upwards [h0] with ω hω
      rw [hω, ← hmk h Ω P φ H hch]
      exact integral_map hX.aemeasurable measurable_id.aestronglyMeasurable

end Phi44Eps.Proofs
