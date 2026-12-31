module

public import Phi44Eps.Statements.S16.Noise
public import Phi44Eps.Proofs.S16.Noise.Kernels
import Phi44Eps.Proofs.Foundations.GaussianParts.ByParts
import Phi44Eps.Proofs.Foundations.GaussianParts.Standard
import Phi44Eps.Proofs.S16.Identity.Joint
import Phi44Eps.Proofs.S16.Response.Tower

/-!
# Integration by parts in `h_s`

Paper `paper/phi44eps.tex`, proof of Lemma 16.6, Step 1 (lines 6413–6420). The paper integrates by parts in `h_s` at fixed `η`, `h_{s'}` and `h_ρ`. Given `h_{s'} = k'` the pair `(η, h_s)` does not depend on `h_ρ`, and by
e.obs.backward for the base `(s',k')` the observation `h_s` is an affine function of `η` plus an independent Gaussian noise. So the step is a Gaussian integration by parts in this noise (`gaussian_layer`), and the
result is an identity for the means over `h_s` (`layer_identity`).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.NoiseLayer

/-- Gaussian integration by parts in `z` for a function `g(T(η) + z)` times `⟨Lz, V(η)⟩`. -/
private theorem gaussian_layer {X : Type} [Fintype X] [DecidableEq X] {μ : Measure (X → ℝ)} [IsProbabilityMeasure μ] {C : Matrix X X ℝ} (hC : C.PosSemidef) {T : (X → ℝ) → X → ℝ}
    {g : (X → ℝ) → ℝ} (hg : ContDiff ℝ 1 g) (L : Matrix X X ℝ) {V : (X → ℝ) → X → ℝ} (hV₂ : ∀ x, MemLp (fun η => V η x) 2 μ)
    (hg₂ : MemLp (fun p : (X → ℝ) × (X → ℝ) => g (T p.1 + p.2)) 2 (μ.prod (centredGaussian C)))
    (hd : ∀ x, MemLp (fun p : (X → ℝ) × (X → ℝ) => spinGradient g (T p.1 + p.2) x) 2 (μ.prod (centredGaussian C))) :
    Integrable (fun p : (X → ℝ) × (X → ℝ) => g (T p.1 + p.2) * ((L *ᵥ p.2) ⬝ᵥ V p.1)) (μ.prod (centredGaussian C)) ∧
      Integrable (fun p : (X → ℝ) × (X → ℝ) => ((C * Lᵀ) *ᵥ V p.1) ⬝ᵥ spinGradient g (T p.1 + p.2)) (μ.prod (centredGaussian C)) ∧
      ∫ p, g (T p.1 + p.2) * ((L *ᵥ p.2) ⬝ᵥ V p.1) ∂μ.prod (centredGaussian C) = ∫ p, ((C * Lᵀ) *ᵥ V p.1) ⬝ᵥ spinGradient g (T p.1 + p.2) ∂μ.prod (centredGaussian C) := by
  have hz : MemLp (fun p : (X → ℝ) × (X → ℝ) => (L *ᵥ p.2) ⬝ᵥ V p.1) 2 (μ.prod (centredGaussian C)) := by
    refine memLp_finsetSum _ fun x _ => ?_
    refine (TwoScale.memLp_mul_prod (hV₂ x) (GaussianParts.memLp_dotProduct C (L x))).ae_eq (.of_forall fun p => ?_)
    exact mul_comm _ _
  have hW (x : X) : MemLp (fun p : (X → ℝ) × (X → ℝ) => ((C * Lᵀ) *ᵥ V p.1) x) 2 (μ.prod (centredGaussian C)) := by
    refine memLp_finsetSum _ fun y _ => ?_
    exact ((hV₂ y).comp_fst (centredGaussian C)).const_mul _
  have i1 : Integrable (fun p : (X → ℝ) × (X → ℝ) => g (T p.1 + p.2) * ((L *ᵥ p.2) ⬝ᵥ V p.1)) (μ.prod (centredGaussian C)) := hg₂.integrable_mul hz
  have i2 : Integrable (fun p : (X → ℝ) × (X → ℝ) => ((C * Lᵀ) *ᵥ V p.1) ⬝ᵥ spinGradient g (T p.1 + p.2)) (μ.prod (centredGaussian C)) :=
    integrable_finsetSum _ fun x _ => (hW x).integrable_mul (hd x)
  refine ⟨i1, i2, ?_⟩
  rw [integral_prod _ i1, integral_prod _ i2]
  have hgc : Continuous fun z => spinGradient g z := continuous_pi fun x => (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have s2 : ∀ᵐ η ∂μ, ∀ x, Integrable (fun z => spinGradient g (T η + z) x ^ 2) (centredGaussian C) := ae_all_iff.2 fun x => (hd x).integrable_sq.prod_right_ae
  refine integral_congr_ae ?_
  filter_upwards [hg₂.integrable_sq.prod_right_ae, s2] with η h1 h2
  have m1 : MemLp (fun z => g (T η + z)) 2 (centredGaussian C) := (memLp_two_iff_integrable_sq (by exact (hg.continuous.comp (continuous_const.add continuous_id)).aestronglyMeasurable)).2 h1
  have m2 (x : X) : MemLp (fun z => spinGradient g (T η + z) x) 2 (centredGaussian C) :=
    (memLp_two_iff_integrable_sq (((continuous_apply x).comp (hgc.comp (continuous_const.add continuous_id))).aestronglyMeasurable)).2 (h2 x)
  have e (z : X → ℝ) : spinGradient (fun z => g (T η + z)) z = spinGradient g (T η + z) := by
    funext x
    simp only [spinGradient, fderiv_comp_add_left]
  have key := (gaussianByParts X C (Lᵀ *ᵥ V η) (fun z => g (T η + z)) hC (hg.comp (contDiff_const.add contDiff_id)) m1 (by
    simp only [e]
    exact memLp_finsetSum _ fun x _ => (m2 x).const_mul _)).2
  simp only [e, Matrix.mulVec_mulVec] at key
  rw [← key]
  refine integral_congr_ae (.of_forall fun z => ?_)
  change g (T η + z) * ((L *ᵥ z) ⬝ᵥ V η) = ((Lᵀ *ᵥ V η) ⬝ᵥ z) * g (T η + z)
  rw [mul_comm, dotProduct_comm (L *ᵥ z), Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]

variable {M : ObsModel}

/-- **Step 1 of the proof of Lemma 16.6** for fixed `h_{s'} = k'` (line 6413). `Z` is the factor `⟨ζ̂,∇ψ⟩` for fixed `h_ρ`; its part with the noise of `h_s` is `⟨Lζ,V⟩`, and the rest `G` depends on `h_s`. -/
theorem layer_identity (hM : M.IsAdmissible) {s s' : ℝ} (hs : M.s₀ < s) (hss : s < s') {k' : M.Fld} {Y : M.Fld → ℝ} (hY : MemLp Y 2 (M.etaLaw (.ofReal s') k'))
    (hg : ContDiff ℝ 1 fun q => ∫ η, Y η ∂M.etaLaw (.ofReal s) q)
    (hgrad : ∀ x, MemLp (fun q => M.meanGrad (.ofReal s) Y q x) 2 (M.obsLaw s (.ofReal s') k')) {V : M.Fld → M.Fld} (hV₂ : ∀ x, MemLp (fun η => V η x) 2 (M.etaLaw (.ofReal s') k'))
    (L : M.Mat) {G : M.Fld → M.Fld} {Z : M.Fld → ℝ} (hZ : MemLp Z 2 (M.etaLaw (.ofReal s') k'))
    (hsplit : ∀ q η, Z η = G q ⬝ᵥ V η + (L *ᵥ noiseAt M M.s₀ s (.ofReal s') k' q η) ⬝ᵥ V η) (c : ℝ) :
    ∫ q, (∫ η, Y η ∂M.etaLaw (.ofReal s) q - c) * ∫ η, Z η ∂M.etaLaw (.ofReal s) q ∂M.obsLaw s (.ofReal s') k' =
      ∫ q, ((∫ η, Y η ∂M.etaLaw (.ofReal s) q - c) * (G q ⬝ᵥ M.condGrad s V q) + ((backCov M M.s₀ s (.ofReal s') * Lᵀ) *ᵥ M.condGrad s V q) ⬝ᵥ M.meanGrad (.ofReal s) Y q)
        ∂M.obsLaw s (.ofReal s') k' := by
  have h0 := hM.s₀_pos
  have hs0 := h0.trans hs
  have hs0' := hs0.trans hss
  have hb : IsChainBase (.ofReal s') k' := ⟨ENNReal.ofReal_pos.2 hs0', fun h1 => absurd h1 ENNReal.ofReal_ne_top⟩
  have hle : ENNReal.ofReal s ≤ .ofReal s' := ENNReal.ofReal_le_ofReal hss.le
  set μ := M.obsLaw s (.ofReal s') k' with hμ
  set ν := obsKernel M M.s₀ s with hν
  have hP : IsProbabilityMeasure μ := isProbabilityMeasure_obsLaw hM _ _ _
  have hK : IsMarkovKernel ν := isMarkovKernel_obsKernel hM _ hs0
  have hP' : IsProbabilityMeasure (M.etaLaw (.ofReal s') k') := isProbabilityMeasure_obsLaw hM _ _ _
  have eν (q : M.Fld) : M.etaLaw (.ofReal s) q = ν q := (obsKernel_apply hM M.s₀ hs0 q).symm
  have hmix : M.etaLaw (.ofReal s') k' = ν ∘ₘ μ := obsLaw_eq_comp hM hb h0 hs.le hle
  have hback := compProd_backward hM hb h0 hs hle
  set C := backCov M M.s₀ s (.ofReal s') with hC
  have hCp : C.PosSemidef := backCov_posSemidef hM hb h0 hs hle
  let W : M.Mat := M.window s (.ofReal s') * (M.window M.s₀ (.ofReal s'))⁻¹
  let T : M.Fld → M.Fld := fun η => k' + W *ᵥ (η - k')
  let Ψ : M.Fld × M.Fld → M.Fld × M.Fld := fun p => (T p.1 + p.2, p.1)
  have hT : Measurable T := by fun_prop
  have hΨ : Measurable Ψ := by fun_prop
  replace hback : μ ⊗ₘ ν = ((M.etaLaw (.ofReal s') k').prod (centredGaussian C)).map Ψ := hback
  set g : M.Fld → ℝ := fun q => ∫ η, Y η ∂M.etaLaw (.ofReal s) q with hgdef
  have hg' : ContDiff ℝ 1 fun q => g q - c := hg.sub contDiff_const
  have eg (q : M.Fld) : spinGradient (fun q => g q - c) q = M.meanGrad (.ofReal s) Y q := by
    funext x
    simp only [spinGradient, fderiv_sub_const]
    rfl
  have g2 : MemLp (fun q => g q - c) 2 μ := by
    refine MemLp.sub ?_ (memLp_const c)
    simp only [hgdef, eν]
    exact ObsResponse.memLp_mean (hmix ▸ hY)
  have hgc : Continuous fun q => M.meanGrad (.ofReal s) Y q := continuous_pi fun x => (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hnoise (η z : M.Fld) : noiseAt M M.s₀ s (.ofReal s') k' (T η + z) η = z := by
    simp only [noiseAt, T, W]
    abel
  -- the integrals for the law of the pair `(h_s, η)`
  have a1 : MemLp (fun p : M.Fld × M.Fld => g p.1 - c) 2 (μ ⊗ₘ ν) := TwoScale.memLp_fst g2
  have a2 (x : TorusSite M.N) : MemLp (fun p : M.Fld × M.Fld => M.meanGrad (.ofReal s) Y p.1 x) 2 (μ ⊗ₘ ν) := TwoScale.memLp_fst (hgrad x)
  have a3 : MemLp (fun p : M.Fld × M.Fld => Z p.2) 2 (μ ⊗ₘ ν) := TwoScale.memLp_snd (hmix ▸ hZ)
  have a4 (x : TorusSite M.N) : MemLp (fun p : M.Fld × M.Fld => V p.2 x) 2 (μ ⊗ₘ ν) := TwoScale.memLp_snd (f := fun η => V η x) (hmix ▸ hV₂ x)
  have i0 : Integrable (fun p : M.Fld × M.Fld => (g p.1 - c) * Z p.2) (μ ⊗ₘ ν) := a1.integrable_mul a3
  have b1 : MemLp (fun p : M.Fld × M.Fld => g (T p.1 + p.2) - c) 2 ((M.etaLaw (.ofReal s') k').prod (centredGaussian C)) := by
    have h1 := a1
    rw [hback] at h1
    exact h1.comp_of_map hΨ.aemeasurable
  have b2 (x : TorusSite M.N) : MemLp (fun p : M.Fld × M.Fld => spinGradient (fun q => g q - c) (T p.1 + p.2) x) 2 ((M.etaLaw (.ofReal s') k').prod (centredGaussian C)) := by
    have h1 := a2 x
    rw [hback] at h1
    simp only [eg]
    exact h1.comp_of_map hΨ.aemeasurable
  obtain ⟨c1, c2, c3⟩ := gaussian_layer hCp hg' L hV₂ b1 b2
  simp only [eg] at c2 c3
  have hZm : AEStronglyMeasurable (fun p : M.Fld × M.Fld => (g p.1 - c) * ((L *ᵥ noiseAt M M.s₀ s (.ofReal s') k' p.1 p.2) ⬝ᵥ V p.2)) (μ ⊗ₘ ν) := by
    refine a1.aestronglyMeasurable.mul (Finset.aestronglyMeasurable_fun_sum _ fun x _ => AEStronglyMeasurable.mul ?_ (a4 x).aestronglyMeasurable)
    exact ((measurable_pi_apply x).comp ((GaussianParts.measurable_mulVec L).comp (measurable_noiseAt M _ _ _ _))).aestronglyMeasurable
  have i1 : Integrable (fun p : M.Fld × M.Fld => (g p.1 - c) * ((L *ᵥ noiseAt M M.s₀ s (.ofReal s') k' p.1 p.2) ⬝ᵥ V p.2)) (μ ⊗ₘ ν) := by
    rw [hback] at hZm ⊢
    refine (integrable_map_measure hZm hΨ.aemeasurable).2 (c1.congr (.of_forall fun p => ?_))
    simp only [Function.comp_apply, Ψ, hnoise]
  have i3 : Integrable (fun p : M.Fld × M.Fld => ((C * Lᵀ) *ᵥ V p.2) ⬝ᵥ M.meanGrad (.ofReal s) Y p.1) (μ ⊗ₘ ν) :=
    integrable_finsetSum _ fun x _ => MemLp.integrable_mul (memLp_finsetSum _ fun y _ => (a4 y).const_mul _) (a2 x)
  have e1 : ∫ p, (g p.1 - c) * ((L *ᵥ noiseAt M M.s₀ s (.ofReal s') k' p.1 p.2) ⬝ᵥ V p.2) ∂(μ ⊗ₘ ν) = ∫ p, ((C * Lᵀ) *ᵥ V p.2) ⬝ᵥ M.meanGrad (.ofReal s) Y p.1 ∂(μ ⊗ₘ ν) := by
    have h1 := i3.aestronglyMeasurable
    rw [hback] at hZm h1 ⊢
    rw [integral_map hΨ.aemeasurable hZm, integral_map hΨ.aemeasurable h1]
    simp only [Ψ, hnoise]
    exact c3
  have i2 : Integrable (fun p : M.Fld × M.Fld => (g p.1 - c) * (G p.1 ⬝ᵥ V p.2)) (μ ⊗ₘ ν) := by
    refine (i0.sub i1).congr (.of_forall fun p => ?_)
    simp only [Pi.sub_apply]
    rw [hsplit p.1 p.2]
    ring
  obtain ⟨-, -, t0⟩ := TwoScale.tower i0
  obtain ⟨-, t2, t2'⟩ := TwoScale.tower i2
  obtain ⟨-, t3, t3'⟩ := TwoScale.tower i3
  have hVae : ∀ᵐ q ∂μ, ∀ x, Integrable (fun η => V η x) (ν q) := ae_all_iff.2 fun x => (ObsResponse.ae_memLp (hmix ▸ hV₂ x)).mono fun q hq => hq.integrable one_le_two
  have hlin (a : M.Fld) {q : M.Fld} (hq : ∀ x, Integrable (fun η => V η x) (ν q)) : ∫ η, a ⬝ᵥ V η ∂ν q = a ⬝ᵥ M.condGrad s V q := by
    simp only [dotProduct]
    rw [integral_finsetSum _ fun x _ => (hq x).const_mul _]
    simp only [integral_const_mul, ObsModel.condGrad, eν]
  have total : ∫ p, (g p.1 - c) * Z p.2 ∂(μ ⊗ₘ ν) = ∫ p, (g p.1 - c) * (G p.1 ⬝ᵥ V p.2) ∂(μ ⊗ₘ ν) + ∫ p, ((C * Lᵀ) *ᵥ V p.2) ⬝ᵥ M.meanGrad (.ofReal s) Y p.1 ∂(μ ⊗ₘ ν) := by
    rw [← e1, ← integral_add i2 i1]
    refine integral_congr_ae (.of_forall fun p => ?_)
    simp only
    rw [hsplit p.1 p.2]
    ring
  rw [← t0, ← t2', ← t3', ← integral_add t2 t3] at total
  simp only [integral_const_mul, ← eν] at total
  refine total.trans (integral_congr_ae ?_)
  filter_upwards [hVae] with q hq
  have e2 : ∫ η, G q ⬝ᵥ V η ∂M.etaLaw (.ofReal s) q = G q ⬝ᵥ M.condGrad s V q := by rw [eν, hlin _ hq]
  have e3 : ∫ η, ((C * Lᵀ) *ᵥ V η) ⬝ᵥ M.meanGrad (.ofReal s) Y q ∂M.etaLaw (.ofReal s) q = ((C * Lᵀ) *ᵥ M.condGrad s V q) ⬝ᵥ M.meanGrad (.ofReal s) Y q := by
    have h1 (w : M.Fld) : ((C * Lᵀ) *ᵥ w) ⬝ᵥ M.meanGrad (.ofReal s) Y q = ((C * Lᵀ)ᵀ *ᵥ M.meanGrad (.ofReal s) Y q) ⬝ᵥ w := by
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    simp only [h1]
    rw [eν, hlin _ hq]
  rw [e2, e3]

end Phi44Eps.Proofs.NoiseLayer
