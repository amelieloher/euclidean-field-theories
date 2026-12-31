module

public import Phi44Eps.Defs.S9.Chain
import Phi44Eps.Proofs.S15.Fluctuations.Size
import Phi44Eps.Proofs.S16.Laws.Joint
import Phi44Eps.Proofs.S9.Chain.Coarse
import Phi44Eps.Proofs.S9.Chain.Disintegration
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.MeasurableLIntegral

/-!
# The next observation given the coarser ones

Paper `paper/phi44eps.tex`, lines 8544–8546: "given these observations the law of the next one depends only on `h_{R_j}`" (Lemma 9.7(i)). For `s < t` and a function `W` of the observations at the lengths `≥ t`, the mean of `Φ(W, h_t, h_s)`
is the mean of `∫ Φ(W, h_t, k) μ(dk)`, where `μ` is the law of `h_s` given `h_t` (`integral_next`).
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.BlockTower

variable {N : ℕ} [NeZero N] {ε : ℝ} {g : ℝ≥0∞} {lam : ℝ} {R : ℝ≥0∞} {h : TorusField N} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {φ : Ω → TorusField N} {H : ℝ → Ω → TorusField N}

/-- The kernel `k ↦` law of `h_s` given `h_t = k`. -/
private theorem exists_obsKernel (hg : 0 < g) (s : ℝ) {t : ℝ} (ht : 0 < t) :
    ∃ κ : Kernel (TorusField N) (TorusField N), IsMarkovKernel κ ∧ ∀ k, κ k = torusObsLaw N ε g lam s (.ofReal t) k := by
  obtain ⟨κ, hκ, h1⟩ := ObsLaws.exists_pairKernel (N := N) (ε := ε) (lam := lam) hg s ht
  refine ⟨κ.map Prod.snd, Kernel.IsMarkovKernel.map _ measurable_snd, fun k => ?_⟩
  rw [Kernel.map_apply _ measurable_snd, h1, torusObsLaw]

/-- The law of `(h_t, h_s)`. -/
private theorem map_pair (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 5) (hg : IsFerroParam g (-lam)) (hb : IsChainBase R h) (hch : IsTorusChain N ε g lam R h φ H P) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t)
    (htR : ENNReal.ofReal t ≤ R) {κ : Kernel (TorusField N) (TorusField N)} [IsMarkovKernel κ] (hκ : ∀ k, κ k = torusObsLaw N ε g lam s (.ofReal t) k) :
    P.map (fun ω => (H t ω, H s ω)) = P.map (H t) ⊗ₘ κ := by
  have hP := hch.isProbabilityMeasure
  have ht := hs.trans_le hst
  have hHt := hch.measurable_obs t ⟨ht, htR⟩
  have hHs := hch.measurable_obs s ⟨hs, (ENNReal.ofReal_le_ofReal hst).trans htR⟩
  have h1 := ObsLaws.joint_law hε hε1 hg hb hch hs hst htR
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have hf2 : Measurable fun p : TorusField N × TorusField N × TorusField N => f (p.1, p.2.2) := hf.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  rw [Measure.lintegral_compProd hf, lintegral_map hf (hHt.prodMk hHs), ← lintegral_map hf2 (hHt.prodMk (hch.measurable_field.prodMk hHs)), h1,
    Measure.lintegral_bind (ObsLaws.measurable_pairLaw_mk hg.1 s ht).aemeasurable hf2.aemeasurable, Fluctuations.chain_map_obs hε hε1 hg hb hch ⟨ht, htR⟩]
  refine lintegral_congr fun k => ?_
  have hfk : Measurable fun b : TorusField N => f (k, b) := hf.comp measurable_prodMk_left
  rw [lintegral_map hf2 measurable_prodMk_left, hκ, torusObsLaw, lintegral_map hfk measurable_snd]

/-- The law of the observation `h_s` together with all observations at the lengths `≥ t`. -/
private theorem map_path (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 5) (hg : IsFerroParam g (-lam)) (hb : IsChainBase R h) (hch : IsTorusChain N ε g lam R h φ H P) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t)
    (htR : ENNReal.ofReal t < R) {κ : Kernel (TorusField N) (TorusField N)} [IsMarkovKernel κ] (hκ : ∀ k, κ k = torusObsLaw N ε g lam s (.ofReal t) k) :
    P.map (fun ω => (obsPath H (coarseLengths t R) ω, H s ω)) =
      P.map (obsPath H (coarseLengths t R)) ⊗ₘ κ.comap (fun w : coarseLengths t R → TorusField N => w ⟨t, le_rfl, htR.le⟩) (measurable_pi_apply _) := by
  have hP := hch.isProbabilityMeasure
  have ht := hs.trans_le hst
  have hHt := hch.measurable_obs t ⟨ht, htR.le⟩
  have hHs := hch.measurable_obs s ⟨hs, (ENNReal.ofReal_le_ofReal hst).trans htR.le⟩
  let M (u : ℝ) := torusWindowMatrix N ε u R * (torusWindowMatrix N ε t R)⁻¹
  let Ψ : TorusField N × (coarseLengths t R → TorusField N) → coarseLengths t R → TorusField N := fun p u => h + M u *ᵥ (p.1 - h) + p.2 u
  have hΨ : Measurable Ψ := Measurable.of_eval fun u =>
    (((Chain.measurable_mulVec (M u)).comp (measurable_fst.sub_const h)).const_add h).add ((measurable_pi_apply u).comp measurable_snd)
  let Z := obsPath (coarseNoise N ε t R h H) (coarseLengths t R)
  have hZ : Measurable Z := Measurable.of_eval fun u =>
    ((hch.measurable_obs u (Chain.coarse_subset ht u.2)).sub_const h).sub ((Chain.measurable_mulVec (M u)).comp (hHt.sub_const h))
  have hW (ω : Ω) : Ψ (H t ω, Z ω) = obsPath H (coarseLengths t R) ω := by
    funext u
    change h + M u *ᵥ (H t ω - h) + (H u ω - h - M u *ᵥ (H t ω - h)) = H u ω
    abel
  have hind : IndepFun (fun ω => (H s ω, H t ω)) Z P := by
    have hev : Measurable fun p : TorusField N × (Ioc 0 t → TorusField N) => (p.2 ⟨s, hs, hst⟩, p.2 ⟨t, ht, le_rfl⟩) :=
      ((measurable_pi_apply _).comp measurable_snd).prodMk ((measurable_pi_apply _).comp measurable_snd)
    exact (Chain.indepFun_coarse hε hε1 hch ht htR).comp hev measurable_id
  have h1 := Chain.map_prod_coarse hHt hHs hZ (map_pair hε hε1 hg hb hch hs hst htR.le hκ) hind hΨ (measurable_pi_apply (⟨t, le_rfl, htR.le⟩ : coarseLengths t R)) fun ω => by rw [hW]; rfl
  simp only [hW] at h1
  exact h1

/-- **The next observation** (lines 8544–8546). Let `W` be a function of the observations at the lengths `≥ t`, and `Φ ≥ 0`. If the integrals of `Φ(W, h_t, ·)` over the law of `h_s` given `h_t` have an integrable bound, then
`E[Φ(W, h_t, h_s)]` is the mean of these integrals. -/
theorem integral_next (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 5) (hg : IsFerroParam g (-lam)) (hb : IsChainBase R h) (hch : IsTorusChain N ε g lam R h φ H P) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t)
    (htR : ENNReal.ofReal t < R) {W : Ω → TorusField N} (hW : Measurable[obsSigma H (coarseLengths t R)] W) {Φ : TorusField N → TorusField N → TorusField N → ℝ}
    (hΦ : Measurable fun p : TorusField N × TorusField N × TorusField N => Φ p.1 p.2.1 p.2.2) (h0 : ∀ v h k, 0 ≤ Φ v h k)
    (hi : ∀ v h, Integrable (Φ v h) (torusObsLaw N ε g lam s (.ofReal t) h)) {b : Ω → ℝ} (hbi : Integrable b P) (hle : ∀ ω, ∫ k, Φ (W ω) (H t ω) k ∂torusObsLaw N ε g lam s (.ofReal t) (H t ω) ≤ b ω) :
    Integrable (fun ω => Φ (W ω) (H t ω) (H s ω)) P ∧ Integrable (fun ω => ∫ k, Φ (W ω) (H t ω) k ∂torusObsLaw N ε g lam s (.ofReal t) (H t ω)) P ∧
      ∫ ω, Φ (W ω) (H t ω) (H s ω) ∂P = ∫ ω, ∫ k, Φ (W ω) (H t ω) k ∂torusObsLaw N ε g lam s (.ofReal t) (H t ω) ∂P := by
  have hP := hch.isProbabilityMeasure
  have ht := hs.trans_le hst
  have hHs := hch.measurable_obs s ⟨hs, (ENNReal.ofReal_le_ofReal hst).trans htR.le⟩
  obtain ⟨κ, hκm, hκ⟩ := exists_obsKernel (N := N) (ε := ε) (lam := lam) hg.1 s ht
  have key := map_path hε hε1 hg hb hch hs hst htR hκ
  set e : (coarseLengths t R → TorusField N) → TorusField N := fun w => w ⟨t, le_rfl, htR.le⟩ with he
  have hem : Measurable e := measurable_pi_apply _
  set X := obsPath H (coarseLengths t R) with hX
  have hXm : Measurable X := Measurable.of_eval fun u => hch.measurable_obs u (Chain.coarse_subset ht u.2)
  obtain ⟨w, hw, rfl⟩ := hW.exists_eq_measurable_comp
  let F : (coarseLengths t R → TorusField N) × TorusField N → ℝ := fun p => Φ (w p.1) (e p.1) p.2
  have hF : Measurable F := hΦ.comp ((hw.comp measurable_fst).prodMk ((hem.comp measurable_fst).prodMk measurable_snd))
  let I : (coarseLengths t R → TorusField N) → ℝ := fun p => ∫ k, F (p, k) ∂κ.comap e hem p
  have hI : StronglyMeasurable I := hF.stronglyMeasurable.integral_kernel_prod_right' (κ := κ.comap e hem)
  have hIe (ω : Ω) : I (X ω) = ∫ k, Φ (w (X ω)) (H t ω) k ∂torusObsLaw N ε g lam s (.ofReal t) (H t ω) := by
    simp only [I, Kernel.comap_apply, hκ]
    rfl
  have hI0 (p : coarseLengths t R → TorusField N) : 0 ≤ I p := integral_nonneg fun k => h0 _ _ _
  have i1 : Integrable (fun ω => I (X ω)) P := hbi.mono' (hI.comp_measurable hXm).aestronglyMeasurable (ae_of_all _ fun ω => by
    rw [Real.norm_of_nonneg (hI0 _), hIe]
    exact hle ω)
  have i2 : Integrable F (P.map X ⊗ₘ κ.comap e hem) := by
    refine (Measure.integrable_compProd_iff hF.aestronglyMeasurable).2 ⟨ae_of_all _ fun p => ?_, ?_⟩
    · rw [Kernel.comap_apply, hκ]
      exact hi (w p) (e p)
    · have e1 : (fun p => ∫ k, ‖F (p, k)‖ ∂κ.comap e hem p) = I := funext fun p => integral_congr_ae (ae_of_all _ fun k => Real.norm_of_nonneg (h0 _ _ _))
      rw [e1]
      exact (integrable_map_measure hI.aestronglyMeasurable hXm.aemeasurable).2 i1
  have hpm : Measurable fun ω => (X ω, H s ω) := hXm.prodMk hHs
  refine ⟨?_, i1.congr (ae_of_all _ hIe), ?_⟩
  · rw [← key] at i2
    exact i2.comp_aemeasurable (g := F) hpm.aemeasurable
  · have h1 := Measure.integral_compProd i2
    rw [← key, integral_map hpm.aemeasurable hF.aestronglyMeasurable] at h1
    refine h1.trans ((integral_map hXm.aemeasurable hI.aestronglyMeasurable).trans ?_)
    exact integral_congr_ae (ae_of_all _ hIe)

end Phi44Eps.Proofs.BlockTower
