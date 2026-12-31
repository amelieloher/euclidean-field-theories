module

public import SigmaModel.Proofs.Prob.Prescribed.Basic
public import SigmaModel.Proofs.Prob.Kernels.NormalizeKernel
public import Mathlib.Probability.Kernel.Composition.Prod

/-! Proof of ProbPrescribedKernel, P2:L5778. -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

namespace SigmaModel

theorem ProbPrescribedKernel.proof : ProbPrescribedKernel.Stmt := by
  intro I _ _ X _ μ _ w lo hi hlo hhi hw hb
  have he (s : Finset I) : ∃ K : Kernel (∀ i, X i) (∀ i, X i),
      IsMarkovKernel K ∧ ∀ x, K x = probPrescribedLaw μ w s x := by
    let v (x y : ∀ i, X i) := w (probPatch s x y)
    obtain ⟨κ, hκ, hκe⟩ := ProbNormalizeKernel.proof (∀ i, X i) (∀ i, X i)
      (Measure.pi μ) v (hw.comp (Prescribed.measurable_patch s))
      (fun x => (Prescribed.weight_mass μ w lo hi hlo hhi hb s x).1)
      (fun x => (Prescribed.weight_mass μ w lo hi hlo hhi hb s x).2)
    let f (p : (∀ i, X i) × (∀ i, X i)) := probPatch s p.1 p.2
    have hf : Measurable f := Prescribed.measurable_patch s
    let K := (Kernel.id ×ₖ κ).map f
    have hK : IsMarkovKernel K := Kernel.IsMarkovKernel.map _ hf
    refine ⟨K, hK, fun x => ?_⟩
    ext A hA
    dsimp only [K]
    rw [Kernel.map_apply _ hf, Measure.map_apply hf hA,
      Kernel.id_prod_apply' κ x (hf hA), hκe,
      probPrescribedLaw, Measure.map_apply (Prescribed.measurable_patch_right s x) hA]
    rfl
  choose K hK hKe using he
  exact ⟨K, hK, hKe⟩

end SigmaModel
