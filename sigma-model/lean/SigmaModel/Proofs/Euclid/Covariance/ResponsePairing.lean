module

public import SigmaModel.Proofs.Euclid.Covariance.GibbsPairing
public import SigmaModel.Proofs.Euclid.Covariance.TimeIntegral
public import SigmaModel.Statements.Euclid.Covariance

/-!
# Absolute integrability of the response paired with a gradient
P2:L2584, L2616–2624. Stationarity preserves the two second moments
and the propagator contributes exponential time decay.
-/

public section

open MeasureTheory Finset Set Filter
open scoped ENNReal NNReal

namespace SigmaModel.EuclidCovariance

noncomputable section

private theorem stationary_pair_bound {E Ω I : Type*} [MeasurableSpace E]
    [MeasurableSpace Ω] [Fintype I] (μ : Measure E) (ν : Measure Ω)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (F H : I → E → ℝ) (hf : ∀ e, MemLp (F e) 2 μ) (hh : ∀ c, MemLp (H c) 2 μ)
    (X : E × Ω → E) (hX : MeasurePreserving X (μ.prod ν) μ)
    (G : I → I → E × Ω → ℝ) (hGm : ∀ e c, Measurable (G e c))
    (a : ℝ) (ha : 0 ≤ a) (hG : ∀ e c p, |G e c p| ≤ a) :
    let K := fun p => ∑ c, ∑ e, G e c p * F e (X p) * H c p.1
    Integrable K (μ.prod ν) ∧
      (∫ p, ‖K p‖ ∂μ.prod ν) ≤ a * ∑ c, ∑ e,
        ((∫ z, (F e z)^2 ∂μ) + ∫ z, (H c z)^2 ∂μ) := by
  intro K
  let S := fun p : E × Ω => ∑ c, ∑ e, ((F e (X p))^2 + (H c p.1)^2)
  have hF (e : I) : Integrable (fun z => (F e z)^2) μ := by
    exact ((hf e).integrable_mul (hf e)).congr (ae_of_all _ fun z => by simp [pow_two])
  have hH (c : I) : Integrable (fun z => (H c z)^2) μ := by
    exact ((hh c).integrable_mul (hh c)).congr (ae_of_all _ fun z => by simp [pow_two])
  have hF' (e : I) : Integrable (fun p => (F e (X p))^2) (μ.prod ν) :=
    (hX.integrable_comp (hF e).aestronglyMeasurable).mpr (hF e)
  have hH' (c : I) : Integrable (fun p => (H c p.1)^2) (μ.prod ν) :=
    (hH c).comp_fst ν
  have hS : Integrable S (μ.prod ν) :=
    integrable_finsetSum _ fun c _ => integrable_finsetSum _ fun e _ =>
      (hF' e).add (hH' c)
  have hB (p : E × Ω) : ‖K p‖ ≤ a * S p := by
    dsimp only [K,S]
    refine (norm_sum_le _ _).trans ?_
    rw [mul_sum]
    apply sum_le_sum
    intro c _
    refine (norm_sum_le _ _).trans ?_
    rw [mul_sum]
    apply sum_le_sum
    intro e _
    simp only [norm_mul, Real.norm_eq_abs]
    have h : |F e (X p)| * |H c p.1| ≤ (F e (X p))^2 + (H c p.1)^2 := by
      nlinarith [sq_nonneg (|F e (X p)| - |H c p.1|),
        sq_abs (F e (X p)), sq_abs (H c p.1)]
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_right (hG e c p) (by positivity)).trans
      (mul_le_mul_of_nonneg_left h ha)
  have hKm : AEStronglyMeasurable K (μ.prod ν) := by
    have hterm (e c : I) : AEStronglyMeasurable
        (fun p => G e c p * F e (X p) * H c p.1) (μ.prod ν) :=
      ((hGm e c).aestronglyMeasurable.mul
        ((hf e).comp_measurePreserving hX).aestronglyMeasurable).mul
          ((hh c).comp_measurePreserving measurePreserving_fst).aestronglyMeasurable
    have hs (c : I) : AEStronglyMeasurable
        (fun p => ∑ e, G e c p * F e (X p) * H c p.1) (μ.prod ν) := by
      exact (Finset.aestronglyMeasurable_sum univ fun e _ => hterm e c).congr
        (ae_of_all _ fun p => by simp only [Finset.sum_apply])
    exact (Finset.aestronglyMeasurable_sum univ fun c _ => hs c).congr
      (ae_of_all _ fun p => by simp only [K, Finset.sum_apply])
  have hI := (hS.const_mul a).mono' hKm (ae_of_all _ hB)
  refine ⟨hI, (integral_mono hI.norm (hS.const_mul a) hB).trans_eq ?_⟩
  rw [integral_const_mul]
  congr 1
  dsimp only [S]
  rw [integral_finsetSum _ (f := fun c p => ∑ e, ((F e (X p))^2 + (H c p.1)^2))
    (fun c _ => integrable_finsetSum _ fun e _ => (hF' e).add (hH' c))]
  apply sum_congr rfl
  intro c _
  rw [integral_finsetSum _ (f := fun e p => (F e (X p))^2 + (H c p.1)^2)
    (fun e _ => (hF' e).add (hH' c))]
  apply sum_congr rfl
  intro e _
  rw [integral_add (hF' e) (hH' c)]
  have hfst := integral_fun_fst (μ := μ) (ν := ν) (fun z => (H c z)^2)
  rw [probReal_univ, one_smul] at hfst
  rw [hfst]
  have hmap := integral_map (μ := μ.prod ν) (f := fun z => (F e z)^2)
      hX.measurable.aemeasurable
      (by rw [hX.map_eq]; exact (hF e).aestronglyMeasurable)
  rw [hX.map_eq] at hmap
  rw [← hmap]

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}

theorem response_pair_integrable (b γ : ℝ) (W f h : EuclidCoords ι d → ℝ)
    (hb : 0 < b) (hW : EuclidPotential W γ)
    (hf : Bg.HasPolynomialJets f) (hh : Bg.HasPolynomialJets h)
    (N : EuclidNoise ι d) (X : EuclidFlow N) (hN : N.IsBrownian b)
    (hX : X.IsSolution N W)
    (hi : letI := N.space
      ∀ t, 0 ≤ t → ((euclidLaw b W).prod N.law).map (fun p => X p.2 p.1 t) =
        euclidLaw b W)
    (G : EuclidPropagator (N.Ω × EuclidCoords ι d) ι d)
    (hG : letI := N.space; G.IsSolution W (fun p => X p.1 p.2))
    (hentry : ∀ ξ t c e, 0 ≤ t → |G ξ t 0 c e| ≤ Real.exp (-γ*t/2))
    (hnoise : letI := N.space
      ∀ z c t, 0 ≤ t → Integrable
        (fun ξ => ∑ e, G (ξ,z) t 0 e c * euclidGrad f (X ξ z t) e) N.law) :
    let μ := euclidLaw b W
    let q := fun t z => ∑ c, euclidVectorHeat N X G (euclidGrad f) t z c * euclidGrad h z c
    Integrable (Function.uncurry q) ((volume.restrict (Ioi 0)).prod μ) ∧
      ∀ t, 0 ≤ t → Integrable (q t) μ := by
  let _ := N.space
  have : IsProbabilityMeasure N.law := hN.1
  intro μ q
  have : IsProbabilityMeasure μ := (EuclidNormalize.proof d γ b W hb hW).2.2.1
  let F := fun e z => euclidGrad f z e
  let H := fun c z => euclidGrad h z c
  have hF (e : EuclidCoord ι d) : MemLp (F e) 2 μ :=
    (EuclidNormalize.proof d γ b W hb hW).2.2.2 _ (polynomial_grad f hf e) 2
  have hH (c : EuclidCoord ι d) : MemLp (H c) 2 μ :=
    (EuclidNormalize.proof d γ b W hb hW).2.2.2 _ (polynomial_grad h hh c) 2
  let K := fun t (p : EuclidCoords ι d × N.Ω) =>
    ∑ c, ∑ e, G (p.2,p.1) t 0 e c * F e (X p.2 p.1 t) * H c p.1
  have hqK (t : ℝ) (ht : 0 ≤ t) (z : EuclidCoords ι d) :
      q t z = ∫ ξ, K t (z,ξ) ∂N.law := by
    dsimp only [q, K, F, H, euclidVectorHeat]
    have he (ξ : N.Ω) : (∑ c, ∑ e, G (ξ,z) t 0 e c *
        euclidGrad f (X ξ z t) e * euclidGrad h z c) =
        ∑ c, (∑ e, G (ξ,z) t 0 e c * euclidGrad f (X ξ z t) e) * euclidGrad h z c := by
      exact sum_congr rfl fun c _ => (sum_mul _ _ _).symm
    simp_rw [he]
    rw [integral_finsetSum _ (fun c _ => (hnoise z c t ht).mul_const _)]
    simp_rw [integral_mul_const]
  have hqm : Measurable (Function.uncurry q) := by
    have hXm : Measurable (fun p : (ℝ × EuclidCoords ι d) × N.Ω =>
        X p.2 p.1.2 p.1.1) := hX.1.comp
      (measurable_snd.prodMk ((measurable_snd.comp measurable_fst).prodMk
        (measurable_fst.comp measurable_fst)))
    have hGm : Measurable (fun p : (ℝ × EuclidCoords ι d) × N.Ω =>
        G (p.2,p.1.2) p.1.1 0) := hG.1.comp
      ((measurable_snd.prodMk (measurable_snd.comp measurable_fst)).prodMk
        ((measurable_fst.comp measurable_fst).prodMk measurable_const))
    have hR (c : EuclidCoord ι d) :
        Measurable (fun p : ℝ × EuclidCoords ι d =>
          euclidVectorHeat N X G (euclidGrad f) p.1 p.2 c) := by
      have hRm : Measurable (fun p : (ℝ × EuclidCoords ι d) × N.Ω =>
          ∑ e, G (p.2,p.1.2) p.1.1 0 e c * F e (X p.2 p.1.2 p.1.1)) := by
        apply Finset.measurable_sum
        intro e _
        exact ((measurable_pi_apply c).comp ((measurable_pi_apply e).comp hGm)).mul
          ((polynomial_grad f hf e).1.continuous.measurable.comp hXm)
      exact hRm.stronglyMeasurable.integral_prod_right.measurable
    apply Finset.measurable_sum
    intro c _
    exact (hR c).mul ((polynomial_grad h hh c).1.continuous.measurable.comp measurable_snd)
  let C := ∑ c : EuclidCoord ι d, ∑ e : EuclidCoord ι d,
    ((∫ z, (F e z)^2 ∂μ) + ∫ z, (H c z)^2 ∂μ)
  have hbnd (t : ℝ) (ht : 0 ≤ t) :
      Integrable (q t) μ ∧ (∫ z, ‖q t z‖ ∂μ) ≤ C * Real.exp (-(γ/2)*t) := by
    have hXm : Measurable (fun p : EuclidCoords ι d × N.Ω => X p.2 p.1 t) :=
      hX.1.comp (measurable_snd.prodMk (measurable_fst.prodMk measurable_const))
    have hGm : Measurable (fun p : EuclidCoords ι d × N.Ω => G (p.2,p.1) t 0) :=
      hG.1.comp ((measurable_snd.prodMk measurable_fst).prodMk
        (measurable_const.prodMk measurable_const))
    have h := stationary_pair_bound μ N.law F H hF hH _
      ⟨hXm,hi t ht⟩ (fun e c p => G (p.2,p.1) t 0 e c)
      (fun e c => (measurable_pi_apply c).comp ((measurable_pi_apply e).comp hGm))
      (Real.exp (-γ*t/2)) (Real.exp_nonneg _) (fun e c p => hentry (p.2,p.1) t e c ht)
    have h' := integrated_noise_norm μ N.law (K t) h.1
    rw [show q t = (fun z => ∫ ξ, K t (z,ξ) ∂N.law) from funext (hqK t ht)]
    refine ⟨h'.1,h'.2.trans (h.2.trans_eq ?_)⟩
    dsimp only [C]
    rw [show -γ*t/2 = -(γ/2)*t by ring, mul_comm]
  exact ⟨time_integrable_of_decay μ q hqm (-(γ/2)) C (by have := hW.1; linarith)
    (fun t ht => hbnd t ht.le), fun t ht => (hbnd t ht).1⟩

end

end SigmaModel.EuclidCovariance
