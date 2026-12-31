module

public import Phi44Eps.Statements.S9.ChainStatements
public import Mathlib.Probability.Kernel.Defs
import Phi44Eps.Proofs.Foundations.FerroLaw.Probability
import Phi44Eps.Proofs.Foundations.ObservationEnergy.Gaussian
import Phi44Eps.Proofs.Foundations.ObservationEnergy.Law
import Phi44Eps.Proofs.S9.Chain.Bayes
import Phi44Eps.Proofs.S9.Chain.Coarse
import Phi44Eps.Proofs.S9.ChainExists.PairLaw
import Phi44Eps.Proofs.S16.Laws.Matrices
import Mathlib.Probability.Distributions.Gaussian.CharFun
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Kernel.Composition.Prod

/-!
# The joint law of two observations and the field

Paper `paper/phi44eps.tex`, line 5992, from Lemma 9.7(i): in a chain that belongs to `(R,h)`, for `0 < s ≤ t ≤ R`, the law of `(h_t, (φ, h_s))` is the mixture over `h_t = k` of the laws
of `(φ, h_s)` under `E_{t,k}` (`joint_law`).
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Matrix RealInnerProductSpace

namespace Phi44Eps.Proofs.ObsLaws

/-! ### Gaussian vectors -/

section Gaussian

variable {X : Type} [Fintype X] [DecidableEq X]

/-- A centred Gaussian vector with the covariance matrix `S` has the law `centredGaussian S`. (The private lemma of `S9/ChainExists/PairLaw`.) -/
theorem map_eq_centredGaussian {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → X → ℝ} (hZ : Measurable Z)
    (hG : IsGaussianProcess (fun x ω => Z ω x) P) (h0 : ∀ x, ∫ ω, Z ω x ∂P = 0) {S : Matrix X X ℝ} (hS : S.PosSemidef)
    (hc : ∀ x y, cov[fun ω => Z ω x, fun ω => Z ω y; P] = S x y) : P.map Z = centredGaussian S := by
  have hP : IsProbabilityMeasure P := hG.isProbabilityMeasure
  let L : (↥(Finset.univ : Finset X) → ℝ) →L[ℝ] EuclideanSpace ℝ X :=
    (EuclideanSpace.equiv X ℝ).symm.toContinuousLinearMap ∘L ContinuousLinearMap.pi fun x => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ↥(Finset.univ : Finset X) => ℝ) ⟨x, Finset.mem_univ x⟩
  have hL : HasGaussianLaw (fun ω => WithLp.toLp 2 (Z ω)) P := (hG.hasGaussianLaw Finset.univ).map L
  have hZ2 (x : X) : MemLp (fun ω => Z ω x) 2 P := (hG.hasGaussianLaw_eval x).memLp_two
  have hZL : Measurable fun ω => WithLp.toLp 2 (Z ω) := (WithLp.measurable_toLp 2 _).comp hZ
  have key : P.map (fun ω => WithLp.toLp 2 (Z ω)) = multivariateGaussian 0 S := by
    have hI := hL.isGaussian_map
    refine IsGaussian.ext ?_ ?_
    · rw [integral_id_multivariateGaussian', integral_map hZL.aemeasurable (by fun_prop)]
      ext x
      have h := (EuclideanSpace.proj (𝕜 := ℝ) x).integral_comp_comm (μ := P) (φ := fun ω => WithLp.toLp 2 (Z ω)) (hL.memLp_two.integrable one_le_two)
      exact h.symm.trans (h0 x)
    · rw [← ContinuousLinearMap.toBilinForm_inj]
      refine LinearMap.BilinForm.ext_basis (EuclideanSpace.basisFun X ℝ).toBasis fun i j => ?_
      rw [ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply, covarianceBilin_multivariateGaussian hS,
        covarianceBilin_apply_pi (X := fun x ω => Z ω x) hZ2]
      simp [hc, dotProduct, Matrix.mulVec]
  rw [centredGaussian, ← key, Measure.map_map (WithLp.measurable_ofLp 2 _) hZL]
  rfl

theorem centredGaussian_zero : centredGaussian (0 : Matrix X X ℝ) = Measure.dirac 0 := by
  have h : multivariateGaussian (0 : EuclideanSpace ℝ X) (0 : Matrix X X ℝ) = Measure.dirac 0 := by
    simp [multivariateGaussian]
  rw [centredGaussian, h]
  exact Measure.map_dirac' (WithLp.measurable_ofLp 2 (X → ℝ)) 0

end Gaussian

/-! ### The kernel `k ↦` law of `(φ, h_s)` under `E_{t,k}` -/

variable {N : ℕ} [NeZero N] {ε : ℝ} {g : ℝ≥0∞} {lam : ℝ}

theorem cutLawTop_ofReal {t : ℝ} (ht : 0 < t) (k : TorusField N) : torusCutLawTop N ε g lam (.ofReal t) k = torusCutLaw N ε g lam t k := by
  rw [torusCutLawTop, torusCutLaw, torusCutKernelTop, ite_eq_right ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal ht.le]

private theorem measurable_shift (S : Matrix (TorusSite N) (TorusSite N) ℝ) :
    Measurable fun p : TorusField N × TorusField N × TorusField N => (p.2.1, p.1 + S *ᵥ p.2.1 + p.2.2) :=
  (by fun_prop : Continuous fun p : TorusField N × TorusField N × TorusField N => (p.2.1, p.1 + S *ᵥ p.2.1 + p.2.2)).measurable

/-- The kernel `k ↦` law of `(φ, h_s)` under `E_{t,k}`. -/
theorem exists_pairKernel (hg : 0 < g) (s : ℝ) {t : ℝ} (ht : 0 < t) :
    ∃ κ : Kernel (TorusField N) (TorusField N × TorusField N), IsMarkovKernel κ ∧ ∀ k, κ k = torusObsPairLaw N ε g lam s (.ofReal t) k := by
  have hK := Chain.isMarkovKernel_fieldKernel (N := N) ε hg lam t
  have hν := ObsEnergy.isGaussian_centredGaussian (torusWindowMatrix N ε s (.ofReal t))
  refine ⟨(Kernel.id ×ₖ (Chain.fieldKernel N ε g lam t ×ₖ Kernel.const _ (centredGaussian (torusWindowMatrix N ε s (.ofReal t))))).map
    fun p => (p.2.1, p.1 + torusWindowMatrix N ε s (.ofReal t) *ᵥ p.2.1 + p.2.2), Kernel.IsMarkovKernel.map _ (measurable_shift _), fun k => ?_⟩
  rw [Kernel.map_apply _ (measurable_shift _), Kernel.prod_apply, Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply, Measure.dirac_prod,
    Measure.map_map (measurable_shift _) measurable_prodMk_left, torusObsPairLaw, cutLawTop_ofReal ht, Chain.fieldKernel_apply]
  rfl

theorem measurable_pairLaw (hg : 0 < g) (s : ℝ) {t : ℝ} (ht : 0 < t) : Measurable fun k : TorusField N => torusObsPairLaw N ε g lam s (.ofReal t) k := by
  obtain ⟨κ, -, h⟩ := exists_pairKernel (N := N) (ε := ε) (lam := lam) hg s ht
  exact (funext h : ⇑κ = _) ▸ κ.measurable

theorem measurable_pairLaw_mk (hg : 0 < g) (s : ℝ) {t : ℝ} (ht : 0 < t) :
    Measurable fun k : TorusField N => (torusObsPairLaw N ε g lam s (.ofReal t) k).map fun q => (k, q) := by
  obtain ⟨κ, hκ, h⟩ := exists_pairKernel (N := N) (ε := ε) (lam := lam) hg s ht
  have e : ⇑(Kernel.id ×ₖ κ) = fun k : TorusField N => (torusObsPairLaw N ε g lam s (.ofReal t) k).map fun q => (k, q) := funext fun k => by
    rw [Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod, h]
  exact e ▸ (Kernel.id ×ₖ κ).measurable

theorem isProbabilityMeasure_cutLawTop (hg : 0 < g) (R : ℝ≥0∞) (h : TorusField N) : IsProbabilityMeasure (torusCutLawTop N ε g lam R h) :=
  isProbabilityMeasure_ferroLaw hg _ _ _

theorem isProbabilityMeasure_pairLaw (hg : 0 < g) (s : ℝ) (R : ℝ≥0∞) (h : TorusField N) : IsProbabilityMeasure (torusObsPairLaw N ε g lam s R h) := by
  have hμ := isProbabilityMeasure_cutLawTop (N := N) (ε := ε) (lam := lam) hg R h
  have hν := ObsEnergy.isGaussian_centredGaussian (torusWindowMatrix N ε s R)
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance

theorem isProbabilityMeasure_obsLaw (hg : 0 < g) (s : ℝ) (R : ℝ≥0∞) (h : TorusField N) : IsProbabilityMeasure (torusObsLaw N ε g lam s R h) := by
  have hμ := isProbabilityMeasure_pairLaw (N := N) (ε := ε) (lam := lam) hg s R h
  exact (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 hμ

/-- `h_R = h`. -/
theorem obsLaw_self (hg : 0 < g) {t : ℝ} (ht : 0 < t) (h : TorusField N) : torusObsLaw N ε g lam t (.ofReal t) h = Measure.dirac h := by
  have hμ := isProbabilityMeasure_cutLawTop (N := N) (ε := ε) (lam := lam) hg (.ofReal t) h
  rw [ObsEnergy.torusObsLaw_eq_map, window_self ht, centredGaussian_zero, Measure.prod_dirac, Measure.map_map (by fun_prop) (by fun_prop)]
  have e : (fun p : TorusField N × TorusField N => h + (0 : Matrix (TorusSite N) (TorusSite N) ℝ) *ᵥ p.1 + p.2) ∘ (fun φ : TorusField N => (φ, (0 : TorusField N))) = fun _ => h := by
    funext φ
    simp
  rw [e, Measure.map_const, measure_univ, one_smul]

/-! ### The joint law -/

section Joint

variable {R : ℝ≥0∞} {h : TorusField N} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {φ : Ω → TorusField N} {H : ℝ → Ω → TorusField N}

private theorem joint_law_lt (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 5) (hg : IsFerroParam g (-lam)) (hb : IsChainBase R h) (hch : IsTorusChain N ε g lam R h φ H P) {s t : ℝ} (hs : 0 < s)
    (hst : s ≤ t) (htR : ENNReal.ofReal t < R) :
    P.map (fun ω => (H t ω, (φ ω, H s ω))) = (torusObsLaw N ε g lam t R h).bind fun k => (torusObsPairLaw N ε g lam s (.ofReal t) k).map fun q => (k, q) := by
  have hP := hch.isProbabilityMeasure
  have ht := hs.trans_le hst
  have htc : t ∈ chainLengths R := ⟨ht, htR.le⟩
  have hsc : s ∈ chainLengths R := ⟨hs, (ENNReal.ofReal_le_ofReal hst).trans htR.le⟩
  have hst' : s ∈ chainLengths (ENNReal.ofReal t) := ⟨hs, ENNReal.ofReal_le_ofReal hst⟩
  have hK := Chain.isMarkovKernel_fieldKernel (N := N) ε hg.1 lam t
  have hφ := hch.measurable_field
  have hHt := hch.measurable_obs t htc
  have hHs := hch.measurable_obs s hsc
  set S := torusWindowMatrix N ε s (.ofReal t) with hSdef
  have hν := ObsEnergy.isGaussian_centredGaussian S
  let Z : Ω → TorusField N := obsNoise (fun s => torusWindowMatrix N ε s (.ofReal t)) (H t) φ H s
  have hZe (ω : Ω) : Z ω = H s ω - H t ω - S *ᵥ φ ω := by
    funext x
    simp only [Z, obsNoise, tsum_fintype, Pi.sub_apply, Matrix.mulVec, dotProduct, hSdef]
  have hZ : Measurable Z := by
    rw [funext hZe]
    exact (hHs.sub hHt).sub ((Chain.measurable_mulVec S).comp hφ)
  have hn := Chain.fineNoise hch ht htR
  have hlaw : P.map Z = centredGaussian S := map_eq_centredGaussian hZ (hn.gaussian.comp_right fun x : TorusSite N => ((⟨s, hst'⟩ : chainLengths (ENNReal.ofReal t)), x))
    (hn.mean_zero s hst') (posSemidef_window hε hε1 hs hst'.2) fun x y => by
      rw [hn.covariance s hst' s hst' x y, max_self]
  have hind : IndepFun (fun ω => (φ ω, H t ω)) Z P :=
    (Chain.indepFun_fine hch ht htR).comp (φ := fun p : TorusField N × (coarseLengths t R → TorusField N) => (p.1, p.2 ⟨t, le_rfl, htR.le⟩))
      (ψ := fun f : chainLengths (ENNReal.ofReal t) → TorusField N => f ⟨s, hst'⟩) (measurable_fst.prodMk ((measurable_pi_apply _).comp measurable_snd)) (measurable_pi_apply _)
  have hprod := hind.map_prod_eq_prod_map_map (hφ.prodMk hHt).aemeasurable hZ.aemeasurable
  have hpair := observationPairLaw N ε g lam R h hε hε1 hg hb Ω P φ H hch t htc
  have hswap := Chain.pairLaw_swap (N := N) hε hε1 hg.1 lam htc h
  rw [hlaw, hpair] at hprod
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have hu : Measurable fun q : (TorusField N × TorusField N) × TorusField N => f (q.1.2, (q.1.1, q.1.2 + S *ᵥ q.1.1 + q.2)) :=
    hf.comp (by fun_prop : Continuous fun q : (TorusField N × TorusField N) × TorusField N => (q.1.2, (q.1.1, q.1.2 + S *ᵥ q.1.1 + q.2))).measurable
  have h1 : ∫⁻ ω, f (H t ω, (φ ω, H s ω)) ∂P = ∫⁻ q, f (q.1.2, (q.1.1, q.1.2 + S *ᵥ q.1.1 + q.2)) ∂(torusObsPairLaw N ε g lam t R h).prod (centredGaussian S) := by
    rw [← hprod, lintegral_map hu ((hφ.prodMk hHt).prodMk hZ)]
    refine lintegral_congr fun ω => ?_
    simp only [hZe]
    congr 3
    abel
  have hv : Measurable fun p : TorusField N × TorusField N => ∫⁻ z, f (p.1, (p.2, p.1 + S *ᵥ p.2 + z)) ∂centredGaussian S :=
    Measurable.lintegral_prod_right' (f := fun q : (TorusField N × TorusField N) × TorusField N => f (q.1.1, (q.1.2, q.1.1 + S *ᵥ q.1.2 + q.2)))
      (hf.comp (by fun_prop : Continuous fun q : (TorusField N × TorusField N) × TorusField N => (q.1.1, (q.1.2, q.1.1 + S *ᵥ q.1.2 + q.2))).measurable)
  have h2 : ∫⁻ q, f (q.1.2, (q.1.1, q.1.2 + S *ᵥ q.1.1 + q.2)) ∂(torusObsPairLaw N ε g lam t R h).prod (centredGaussian S) =
      ∫⁻ p, ∫⁻ z, f (p.1, (p.2, p.1 + S *ᵥ p.2 + z)) ∂centredGaussian S ∂(torusObsPairLaw N ε g lam t R h).map Prod.swap := by
    rw [lintegral_prod _ hu.aemeasurable, lintegral_map hv measurable_swap]
    rfl
  have hsf := isProbabilityMeasure_obsLaw (N := N) (ε := ε) (lam := lam) hg.1 t R h
  rw [lintegral_map hf (hHt.prodMk (hφ.prodMk hHs)), h1, h2, hswap, Measure.lintegral_compProd hv, Measure.lintegral_bind (measurable_pairLaw_mk hg.1 s ht).aemeasurable hf.aemeasurable]
  refine lintegral_congr fun k => ?_
  have hfk : Measurable fun q : TorusField N × TorusField N => f (k, q) := hf.comp measurable_prodMk_left
  have hsh : Measurable fun p : TorusField N × TorusField N => (p.1, k + S *ᵥ p.1 + p.2) :=
    (by fun_prop : Continuous fun p : TorusField N × TorusField N => (p.1, k + S *ᵥ p.1 + p.2)).measurable
  have hμ := isProbabilityMeasure_cutLawTop (N := N) (ε := ε) (lam := lam) hg.1 (.ofReal t) k
  rw [lintegral_map hf measurable_prodMk_left, torusObsPairLaw, lintegral_map hfk hsh]
  refine Eq.trans ?_ (lintegral_prod _ (hfk.comp hsh).aemeasurable).symm
  rw [Chain.fieldKernel_apply, cutLawTop_ofReal ht]
  rfl

/-- **The joint law** (line 5992): the law of `(h_t, (φ, h_s))` is the mixture over `h_t = k` of the laws of `(φ, h_s)` under `E_{t,k}`, for `0 < s ≤ t ≤ R`. -/
theorem joint_law (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 5) (hg : IsFerroParam g (-lam)) (hb : IsChainBase R h) (hch : IsTorusChain N ε g lam R h φ H P) {s t : ℝ} (hs : 0 < s)
    (hst : s ≤ t) (htR : ENNReal.ofReal t ≤ R) :
    P.map (fun ω => (H t ω, (φ ω, H s ω))) = (torusObsLaw N ε g lam t R h).bind fun k => (torusObsPairLaw N ε g lam s (.ofReal t) k).map fun q => (k, q) := by
  rcases htR.lt_or_eq with hlt | heq
  · exact joint_law_lt hε hε1 hg hb hch hs hst hlt
  have ht := hs.trans_le hst
  have htc : t ∈ chainLengths R := ⟨ht, htR⟩
  have hsc : s ∈ chainLengths R := ⟨hs, (ENNReal.ofReal_le_ofReal hst).trans htR⟩
  have hφ := hch.measurable_field
  have hHt := hch.measurable_obs t htc
  have hpair := observationPairLaw N ε g lam R h hε hε1 hg hb Ω P φ H hch
  have h1 : P.map (H t) = Measure.dirac h := by
    rw [← obsLaw_self (N := N) (ε := ε) (lam := lam) hg.1 ht h, heq, torusObsLaw, ← hpair t htc, Measure.map_map measurable_snd (hφ.prodMk hHt)]
    rfl
  have h2 : ∀ᵐ ω ∂P, H t ω = h := by
    have h3 : ∀ᵐ k ∂P.map (H t), k = h := by
      rw [h1]
      exact (ae_dirac_iff (measurableSet_singleton h)).2 rfl
    exact ae_of_ae_map hHt.aemeasurable h3
  have h4 : (fun ω => (H t ω, (φ ω, H s ω))) =ᵐ[P] fun ω => (h, (φ ω, H s ω)) := by
    filter_upwards [h2] with ω hω
    rw [hω]
  rw [Measure.map_congr h4]
  subst heq
  rw [obsLaw_self hg.1 ht, Measure.dirac_bind (measurable_pairLaw_mk hg.1 s ht), ← hpair s hsc, Measure.map_map measurable_prodMk_left (hφ.prodMk (hch.measurable_obs s hsc))]
  rfl

end Joint

end Phi44Eps.Proofs.ObsLaws
