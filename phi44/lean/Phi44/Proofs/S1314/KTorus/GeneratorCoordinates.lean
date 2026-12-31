module

public import Phi44.Proofs.S1314.TorusRev.Potential
public import Phi44.Proofs.S12.Bochner.CompactGraph
public import Phi44.Proofs.S1314.TorusRev.Infra.HelfferSjostrand.Calculus
import Phi44.Proofs.S12.OneForm.Smooth
import Phi44.Proofs.S12.Exist.GibbsData

/-! Transporting the scalar generator from the coordinate field to its
Euclidean realization. -/

public section

open scoped ContDiff

namespace Phi44.Proofs.KTorus

open TorusRev TorusRev.Infra

variable {L : ℕ} [NeZero L]

private theorem dd_ofLp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : TorusField L → F} (hf : Differentiable ℝ f) (i : TorusSite L) (a : TorusE L) :
    HelfferSjostrand.dd (EuclideanSpace.single i 1) (f ∘ WithLp.ofLp) a =
      partialAt f i (WithLp.ofLp a) := by
  let e : TorusE L ≃L[ℝ] TorusField L := PiLp.continuousLinearEquiv 2 ℝ _
  have h := (hf (e a)).hasFDerivAt.comp a e.hasFDerivAt
  change HelfferSjostrand.dd (EuclideanSpace.single i 1) (f ∘ e) a = _
  rw [HelfferSjostrand.dd, h.fderiv, ContinuousLinearMap.comp_apply]
  rfl

theorem generator_ofLp (m g : ℝ) {f : TorusField L → ℂ}
    (hf : ContDiff ℝ ∞ f) (a : TorusE L) :
    HelfferSjostrand.generator (torusPot L m g) (f ∘ WithLp.ofLp) a =
      Bochner.generator (gibbsEnergy L m g) f (WithLp.ofLp a) := by
  let e : TorusE L ≃L[ℝ] TorusField L := PiLp.continuousLinearEquiv 2 ℝ _
  let b := EuclideanSpace.basisFun (TorusSite L) ℝ
  have hfe : ContDiff ℝ 2 (f ∘ WithLp.ofLp (p := 2)) :=
    (hf.of_le (by simp)).comp e.contDiff
  rw [HelfferSjostrand.generator_eq_sum b (torusPot L m g) hfe]
  have hd (i : TorusSite L) :
      HelfferSjostrand.dd (b i) (f ∘ WithLp.ofLp) = partialAt f i ∘ WithLp.ofLp :=
    funext fun a => by
      rw [show b i = EuclideanSpace.single i 1 from EuclideanSpace.basisFun_apply (TorusSite L) ℝ i]
      exact dd_ofLp (hf.differentiable (by simp)) i a
  have hPot (i : TorusSite L) : HelfferSjostrand.dd (b i) (torusPot L m g) a =
      sitePartial i (gibbsEnergy L m g) (WithLp.ofLp a) := by
    rw [show b i = EuclideanSpace.single i 1 from EuclideanSpace.basisFun_apply (TorusSite L) ℝ i]
    exact dd_ofLp ((S12Exist.smoothEnergy (L := L) m g).differentiable (by simp)) i a
  simp only [Bochner.generator, Bochner.drift, classicalGrad, Finset.sum_sub_distrib]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    rw [hd i, show b i = EuclideanSpace.single i 1 from EuclideanSpace.basisFun_apply (TorusSite L) ℝ i]
    exact dd_ofLp ((OneForm.smoothPartial hf i).differentiable (by simp)) i a
  · exact Finset.sum_congr rfl fun i _ => by rw [hPot, hd]; rfl

private theorem dd_compCLM {F F' : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F'] [NormedSpace ℝ F']
    (D : F →L[ℝ] F') {f : TorusE L → F} (hf : Differentiable ℝ f) (v a : TorusE L) :
    HelfferSjostrand.dd v (D ∘ f) a = D (HelfferSjostrand.dd v f a) := by
  unfold HelfferSjostrand.dd
  rw [(D.hasFDerivAt.comp a (hf a).hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply]

theorem generator_compCLM {F F' : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F'] [NormedSpace ℝ F']
    (D : F →L[ℝ] F') (Ψ : TorusE L → ℝ) {f : TorusE L → F}
    (hf : ContDiff ℝ 2 f) (a : TorusE L) :
    HelfferSjostrand.generator Ψ (D ∘ f) a = D (HelfferSjostrand.generator Ψ f a) := by
  let b := EuclideanSpace.basisFun (TorusSite L) ℝ
  rw [HelfferSjostrand.generator_eq_sum b Ψ (D.contDiff.comp hf),
    HelfferSjostrand.generator_eq_sum b Ψ hf, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hd := hf.differentiable (by norm_num)
  rw [map_sub, map_smul, dd_compCLM D hd]
  rw [show HelfferSjostrand.dd (b i) (D ∘ f) = D ∘ HelfferSjostrand.dd (b i) f from
    funext (dd_compCLM D hd (b i))]
  have hh : ContDiff ℝ 1 (HelfferSjostrand.dd (b i) f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  rw [dd_compCLM D (hh.differentiable one_ne_zero)]

end Phi44.Proofs.KTorus
