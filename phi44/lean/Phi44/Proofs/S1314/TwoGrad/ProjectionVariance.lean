module

public import Phi44.Statements.Foundations.S8b.FlowDomain
public import Phi44.Statements.Foundations.S12.Existence
public import Phi44.Defs.S12.Forward
import Phi44.Proofs.S1314.TwoGrad.ForwardPoincare
import Phi44.Proofs.S1314.TwoGrad.OneStepConditional
import Phi44.Proofs.S1314.TwoGrad.ScalarNorm
import Phi44.Proofs.S1314.TwoGrad.SmoothTest
import Phi44.Proofs.S1314.TwoGrad.BochnerBound
import Phi44.Proofs.S12.OneForm.L2Calculus
import Phi44.Proofs.S12.OneForm.Smooth
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Projection variance for forward and backward expectations

The first inequality of line 5313 follows from the adjoint
conditional kernels and contraction. The second follows by
integrating the Gaussian Poincaré inequality.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal ContDiff Topology InnerProductSpace ComplexConjugate

namespace Phi44.Proofs.TwoGrad

/-- Pairing duality and contraction bound the change after a
round trip through the earlier observation by the conditional
variance. -/
public theorem round_trip_variance_le (hD : FlowDomain.Stmt) (hCons : ChainConsistency.Stmt)
    (b Q M : ℕ) [NeZero b] [NeZero Q] (mass g : ℝ) (hg : 0 < g)
    (e d : ℕ) (he : e + d ≤ M + 1) :
    let C := depthChain b Q M mass g
    let μ := C.extLaw e
    let ν := C.extLaw (e + d)
    ∀ f : TorusField (C.extSide (e + d)) → ℂ, MemLp f 2 ν →
      let P := C.condExpDown e d he f
      let AP := C.condExpUp e d he P
      (sqNorm ν (fun x => AP x - f x)).toReal ≤ (sqNorm ν f).toReal - (sqNorm μ P).toReal := by
  intro C μ ν f hf P AP
  obtain ⟨hP, _⟩ := condExpDown_memLp hD hCons b Q M mass g hg e d he f hf
  obtain ⟨hAP, hcontract⟩ := condExpUp_memLp hD hCons b Q M mass g hg e d he P hP
  have hc : ‖hAP.toLp AP‖ ^ 2 ≤ ‖hP.toLp P‖ ^ 2 := by
    rw [← scalar_sqNorm_eq hAP, ← scalar_sqNorm_eq hP]
    exact ENNReal.toReal_mono (scalar_sqNorm_ne_top hP) hcontract
  have he : ⟪hAP.toLp AP, hf.toLp f⟫_ℂ = ⟪hP.toLp P, hP.toLp P⟫_ℂ := by
    rw [← scalar_pairing_eq hAP hf, ← scalar_pairing_eq hP hP]
    exact (chain_pairing hD hCons b Q M mass g hg e d he P f hP hf).symm
  change (sqNorm ν (AP - f)).toReal ≤ (sqNorm ν f).toReal - (sqNorm μ P).toReal
  rw [scalar_sqNorm_eq (hAP.sub hf), scalar_sqNorm_eq hf, scalar_sqNorm_eq hP,
    MemLp.toLp_sub hAP hf, norm_sub_sq (𝕜 := ℂ), he, inner_self_eq_norm_sq_to_K]
  change ‖hAP.toLp AP‖ ^ 2 - 2 * RCLike.re (((‖hP.toLp P‖ : ℝ) : ℂ) ^ 2) +
    ‖hf.toLp f‖ ^ 2 ≤ ‖hf.toLp f‖ ^ 2 - ‖hP.toLp P‖ ^ 2
  have hRe : RCLike.re ((((‖hP.toLp P‖ : ℝ) : ℂ)) ^ 2) = ‖hP.toLp P‖ ^ 2 :=
    by rw [← Complex.ofReal_pow]; exact Complex.ofReal_re _
  rw [hRe]
  linarith only [hc]

private theorem integral_prob_bind_real {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [IsProbabilityMeasure μ] (K : X → Measure Y)
    (hK : Measurable K) (hp : ∀ x, IsProbabilityMeasure (K x))
    (f : Y → ℝ) (hf : Integrable f (μ.bind K)) :
    (∫ y, f y ∂μ.bind K) = ∫ x, ∫ y, f y ∂K x ∂μ := by
  let k : Kernel X Y := ⟨K, hK⟩
  have _hk : IsMarkovKernel k := ⟨hp⟩
  exact ProbabilityTheory.Kernel.integral_comp (η := k) (κ := Kernel.const Unit μ) (a := ()) hf

/-- Integrated conditional Gaussian Poincaré for smooth compactly
supported tests. It bounds the difference of the two second
moments in (5233). -/
public theorem forward_variance_le_smooth (hD : FlowDomain.Stmt) (hCons : ChainConsistency.Stmt)
    (b Q M : ℕ) [NeZero b] [NeZero Q] (hb : Odd b) (hb₂ : 2 ≤ b) (mass g : ℝ) (hg : 0 < g)
    (e d : ℕ) (he : e + d ≤ M + 1) :
    let C := depthChain b Q M mass g
    let μ := C.extLaw e
    let ν := C.extLaw (e + d)
    ∀ (f : TorusField (C.extSide (e + d)) → ℂ), ContDiff ℝ ∞ f → HasCompactSupport f →
      (sqNorm ν f).toReal - (sqNorm μ (C.condExpDown e d he f)).toReal ≤
        (Real.pi ^ 2 / 4) * ∫ ψ, ∑ i, ‖partialAt f i ψ‖ ^ 2 ∂ν := by
  intro C μ ν f hf hfc
  let L := C.extSide (e + d)
  let K := C.forwardLaw e d he
  let P := C.condExpDown e d he f
  obtain ⟨hm, hp, hb'⟩ := forwardLaw_marginal hD hCons b Q M mass g hg e d he
  have prob (n : ℕ) (hn : n ≤ M + 1) : IsProbabilityMeasure (C.extLaw n) := by
    obtain ⟨hspin, _, hlevel, _⟩ := hD b Q M mass g hg
    cases n with
    | zero => exact hspin.isProbabilityMeasure
    | succ n => exact (hlevel n (by omega)).isProbabilityMeasure
  have _hμ : IsProbabilityMeasure μ := prob e (by omega)
  have _hν : IsProbabilityMeasure ν := prob (e + d) he
  obtain ⟨c, hc, hCs⟩ := hfc.exists_bound_iteratedFDeriv hf 1
  let s := (Fintype.card (TorusSite L) : ℝ)
  let B := (1 + s) * c
  have hB : 0 ≤ B := by dsimp [B, s]; positivity
  have hfv (ψ : TorusField L) : ‖f ψ‖ ≤ c := by
    simpa only [norm_iteratedFDeriv_zero] using hCs 0 (by omega) ψ
  have hg1 (ψ : TorusField L) (i : TorusSite L) : ‖partialAt f i ψ‖ ≤ c := by
    have H := (fderiv ℝ f ψ).le_opNorm (Pi.single i (1 : ℝ))
    have hnorm : ‖(Pi.single i (1 : ℝ) : TorusField L)‖ ≤ 1 := by
      apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
      intro j
      by_cases h : j = i <;> simp [h]
    have H' := H.trans (mul_le_of_le_one_right (norm_nonneg _) hnorm)
    exact H'.trans (by simpa only [norm_iteratedFDeriv_one] using hCs 1 le_rfl ψ)
  have hgrad (ψ : TorusField L) : ∑ i, ‖partialAt f i ψ‖ ^ 2 ≤ B ^ 2 := by
    calc
      _ ≤ ∑ _ : TorusSite L, c ^ 2 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hg1 ψ i) _
      _ = s * c ^ 2 := by simp [s]
      _ ≤ B ^ 2 := by
        dsimp only [B]
        rw [mul_pow]
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg c)
        nlinarith only [show 0 ≤ s from Nat.cast_nonneg _, sq_nonneg s]
  have hval (ψ : TorusField L) : ‖f ψ‖ ≤ B := (hfv ψ).trans
    (le_mul_of_one_le_left hc (le_add_of_nonneg_right (by dsimp only [s]; positivity)))
  have hLp : MemLp f 2 ν := hf.continuous.memLp_of_hasCompactSupport hfc
  have hPLp : MemLp P 2 μ := (condExpDown_memLp hD hCons b Q M mass g hg e d he f hLp).1
  let A (ψ : TorusField L) : ℝ := ‖f ψ‖ ^ 2
  let G (ψ : TorusField L) : ℝ := ∑ i, ‖partialAt f i ψ‖ ^ 2
  have hb'' : μ.bind K = ν := hb'
  have hA : Integrable A (μ.bind K) := hb''.symm ▸ OneForm.integrableNormSq hLp
  have hG : Integrable G (μ.bind K) := by
    rw [hb'']
    exact Integrable.of_bound
      ((continuous_finsetSum _ fun i _ => (OneForm.smoothPartial hf i).continuous.norm.pow 2).aestronglyMeasurable)
      (B ^ 2) (ae_of_all _ fun ψ => by
        rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        exact hgrad ψ)
  let κ : Kernel (TorusField (C.extSide e)) (TorusField L) := ⟨K, hm⟩
  have _hκ : IsMarkovKernel κ := ⟨hp⟩
  have hAI : Integrable (fun φ => ∫ ψ, A ψ ∂K φ) μ := by
    have H := Measure.integrable_integral_norm_of_integrable_comp (κ := κ) hA
    change Integrable (fun φ => ∫ ψ, ‖A ψ‖ ∂K φ) μ at H
    have he (φ : TorusField L) : ‖A φ‖ = A φ := Real.norm_of_nonneg (sq_nonneg _)
    simpa only [he] using H
  have hGI : Integrable (fun φ => ∫ ψ, G ψ ∂K φ) μ := by
    have H := Measure.integrable_integral_norm_of_integrable_comp (κ := κ) hG
    have he (φ : TorusField L) : ‖G φ‖ = G φ :=
      Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    change Integrable (fun φ => ∫ ψ, ‖G ψ‖ ∂K φ) μ at H
    simpa only [he] using H
  have hpt (φ : TorusField (C.extSide e)) :
      (∫ ψ, A ψ ∂K φ) - ‖P φ‖ ^ 2 ≤ (Real.pi ^ 2 / 4) * ∫ ψ, G ψ ∂K φ := by
    have := hp φ
    have hf' : MemLp f 2 (K φ) := hf.continuous.memLp_of_hasCompactSupport hfc
    have H := forward_poincare C hb hb₂ e d he φ f (hf.of_le (by simp)) hB hval hgrad
    change (∫ ψ, ‖f ψ - P φ‖ ^ 2 ∂K φ) ≤ (Real.pi ^ 2 / 4) * ∫ ψ, G ψ ∂K φ at H
    rw [show (∫ ψ, ‖f ψ - P φ‖ ^ 2 ∂K φ) =
      (∫ ψ, A ψ ∂K φ) - ‖P φ‖ ^ 2 from complex_variance_eq_sub hf'] at H
    exact H
  have h := integral_mono (hAI.sub (OneForm.integrableNormSq hPLp))
    (hGI.const_mul (Real.pi ^ 2 / 4)) hpt
  change (∫ φ, (∫ ψ, A ψ ∂K φ) - ‖P φ‖ ^ 2 ∂μ) ≤
    ∫ φ, (Real.pi ^ 2 / 4) * ∫ ψ, G ψ ∂K φ ∂μ at h
  rw [integral_sub hAI (OneForm.integrableNormSq hPLp), integral_const_mul,
    ← integral_prob_bind_real μ K hm hp A hA, ← integral_prob_bind_real μ K hm hp G hG, hb''] at h
  change (∫ ψ, ‖f ψ‖ ^ 2 ∂ν) - (∫ φ, ‖P φ‖ ^ 2 ∂μ) ≤ _ at h
  rw [← OneForm.sqNormReal hLp, ← OneForm.sqNormReal hPLp] at h
  exact h

private theorem forward_sub_ae (hD : FlowDomain.Stmt) (hCons : ChainConsistency.Stmt)
    (b Q M : ℕ) [NeZero b] [NeZero Q] (mass g : ℝ) (hg : 0 < g)
    (e d : ℕ) (he : e + d ≤ M + 1) :
    let C := depthChain b Q M mass g
    let μ := C.extLaw e
    let ν := C.extLaw (e + d)
    ∀ f z : TorusField (C.extSide (e + d)) → ℂ, MemLp f 2 ν → MemLp z 2 ν →
      C.condExpDown e d he (f - z) =ᵐ[μ] C.condExpDown e d he f - C.condExpDown e d he z := by
  intro C μ ν f z hf hz
  obtain ⟨hm, hp, hb⟩ := forwardLaw_marginal hD hCons b Q M mass g hg e d he
  let k : Kernel (TorusField (C.extSide e)) (TorusField (C.extSide (e + d))) :=
    ⟨C.forwardLaw e d he, hm⟩
  have _hk : IsMarkovKernel k := ⟨hp⟩
  have hP : IsProbabilityMeasure ν := by
    obtain ⟨hspin, _, hlevel, _⟩ := hD b Q M mass g hg
    have hh (n : ℕ) (hn : n ≤ M + 1) : IsProbabilityMeasure (C.extLaw n) := by
      cases n with
      | zero => exact hspin.isProbabilityMeasure
      | succ n => exact (hlevel n (by omega)).isProbabilityMeasure
    exact hh (e + d) he
  have hbb : k ∘ₘ μ = ν := hb
  have hI : Integrable f (k ∘ₘ μ) := hbb.symm ▸ hf.integrable (by norm_num)
  have hJ : Integrable z (k ∘ₘ μ) := hbb.symm ▸ hz.integrable (by norm_num)
  filter_upwards [Measure.ae_integrable_of_integrable_comp hI, Measure.ae_integrable_of_integrable_comp hJ]
    with φ hfφ hzφ
  exact integral_sub hfφ hzφ

private theorem dist_cast_measure {I : Type*} {μ ν : Measure (I → ℝ)}
    (h : μ = ν) {f z : (I → ℝ) → ℂ} (hf : MemLp f 2 μ) (hz : MemLp z 2 μ) :
    dist ((h ▸ hf).toLp f) ((h ▸ hz).toLp z) = dist (hf.toLp f) (hz.toLp z) := by
  subst ν
  rfl

/-- The averaged forward variance bound extends to the full weak
form domain of the later observation. -/
public theorem forward_variance_le_weak (hD : FlowDomain.Stmt) (hCons : ChainConsistency.Stmt)
    (b Q M : ℕ) [NeZero b] [NeZero Q] (hb : Odd b) (hb₂ : 2 ≤ b) (mass g : ℝ) (hg : 0 < g)
    (e d : ℕ) (he : e + d ≤ M + 1) :
    let C := depthChain b Q M mass g
    let μ := C.extLaw e
    let ν := C.extLaw (e + d)
    ∀ (H : TorusField (C.extSide (e + d)) → ℝ), ν = gibbsLaw H → Continuous H → HasGibbsDensity H →
    ∀ (f : TorusField (C.extSide (e + d)) → ℂ)
      (G : TorusField (C.extSide (e + d)) → TorusSite (C.extSide (e + d)) → ℂ),
      IsWeakGrad ν f G →
      (sqNorm ν f).toReal - (sqNorm μ (C.condExpDown e d he f)).toReal ≤
        (Real.pi ^ 2 / 4) * (sqNormField ν G).toReal := by
  intro C μ ν H hν hH hGibbs f G hf
  let K := C.condExpDown e d he
  have h_app (n : ℕ) := weakGrad_smooth_test hH hGibbs (hν ▸ hf)
    (ε := ((n : ℝ) + 1)⁻¹) (by positivity)
  have hGh (n : ℕ) : ∃ (q : TorusField (C.extSide (e + d)) → ℂ),
      ContDiff ℝ ∞ q ∧ HasCompactSupport q ∧
        ∃ (hq : MemLp q 2 ν) (hQ : ∀ i, MemLp (fun φ => partialAt q i φ) 2 ν),
          dist (hq.toLp q) (hf.1.toLp f) < ((n : ℝ) + 1)⁻¹ ∧
            ∀ i, dist ((hQ i).toLp _) ((hf.2.1 i).toLp _) < ((n : ℝ) + 1)⁻¹ := by
    obtain ⟨q, hqD, hqC, Hq, HqG, HqE, HqGE⟩ := h_app n
    exact ⟨q, hqD, hqC, hν.symm ▸ Hq, hν.symm ▸ HqG,
      (dist_cast_measure hν.symm Hq (hν ▸ hf.1)).trans_lt HqE,
      fun i => (dist_cast_measure hν.symm (HqG i) (hν ▸ hf.2.1 i)).trans_lt (HqGE i)⟩
  choose q hqD hqC hq hQ hqL hQL using hGh
  have hzero : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_mono (fun n => by linarith : ∀ n : ℕ, (n : ℝ) ≤ n + 1)
      tendsto_natCast_atTop_atTop)
  have hclose {ν' : Measure (TorusField (C.extSide (e + d)))} (P : ℕ → Lp ℂ 2 ν') (p : Lp ℂ 2 ν')
      (hp : ∀ n : ℕ, dist (P n) p ≤ ((n : ℝ) + 1)⁻¹) :
      Tendsto P atTop (𝓝 p) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ => dist_nonneg) hp hzero
  have hqt := hclose _ _ (fun n => (hqL n).le)
  have hQt (i) := hclose _ _ (fun n => (hQL n i).le)
  have hK : MemLp (K f) 2 μ := (condExpDown_memLp hD hCons b Q M mass g hg e d he f hf.1).1
  have hKq (n) : MemLp (K (q n)) 2 μ := (condExpDown_memLp hD hCons b Q M mass g hg e d he (q n) (hq n)).1
  have hLip (n : ℕ) :
      dist ((hKq n).toLp _) (hK.toLp _) ≤ dist ((hq n).toLp _) (hf.1.toLp _) := by
    obtain ⟨hm, hb⟩ := condExpDown_memLp hD hCons b Q M mass g hg e d he (q n - f) ((hq n).sub hf.1)
    have hsub := forward_sub_ae hD hCons b Q M mass g hg e d he (q n) f (hq n) hf.1
    rw [dist_eq_norm, dist_eq_norm, ← MemLp.toLp_sub (hKq n) hK, ← MemLp.toLp_sub (hq n) hf.1,
      ← hm.toLp_congr ((hKq n).sub hK) hsub, ← scalar_norm_eq hm, ← scalar_norm_eq ((hq n).sub hf.1)]
    exact Real.sqrt_le_sqrt (ENNReal.toReal_mono (scalar_sqNorm_ne_top ((hq n).sub hf.1)) hb)
  have hKt : Tendsto (fun n => (hKq n).toLp _) atTop (𝓝 (hK.toLp _)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ => dist_nonneg) (fun n => (hLip n).trans (hqL n).le) hzero
  have hgt : Tendsto (fun n => ∫ φ, ∑ i, ‖partialAt (q n) i φ‖ ^ 2 ∂ν) atTop
      (𝓝 (∫ φ, ∑ i, ‖G φ i‖ ^ 2 ∂ν)) := by
    have hi (n : ℕ) := integral_finsetSum (Finset.univ : Finset (TorusSite (C.extSide (e + d))))
      (fun i _ => OneForm.integrableNormSq (hQ n i))
    have hj := integral_finsetSum (Finset.univ : Finset (TorusSite (C.extSide (e + d))))
      (fun i _ => OneForm.integrableNormSq (hf.2.1 i))
    simp_rw [hi, hj]
    exact tendsto_finsetSum _ (fun i _ => OneForm.tendstoIntegralNormSq (fun n => hQ n i)
      (hf.2.1 i) (hQt i))
  have hs (n : ℕ) := forward_variance_le_smooth hD hCons b Q M hb hb₂ mass g hg e d he (q n) (hqD n) (hqC n)
  have hs' (n : ℕ) : ‖(hq n).toLp (q n)‖ ^ 2 - ‖(hKq n).toLp _‖ ^ 2 ≤
      (Real.pi ^ 2 / 4) * ∫ ψ, ∑ i, ‖partialAt (q n) i ψ‖ ^ 2 ∂ν := by
    rw [← scalar_sqNorm_eq (hq n), ← scalar_sqNorm_eq (hKq n)]
    exact hs n
  have hlim := le_of_tendsto_of_tendsto' ((hqt.norm.pow 2).sub (hKt.norm.pow 2))
    (tendsto_const_nhds.mul hgt) hs'
  rw [scalar_sqNorm_eq hf.1, scalar_sqNorm_eq hK, ← integral_normsq_field hf.2.1]
  exact hlim

end Phi44.Proofs.TwoGrad
