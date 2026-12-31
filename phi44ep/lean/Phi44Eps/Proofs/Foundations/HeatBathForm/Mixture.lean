module

public import Phi44Eps.Statements.Foundations.FndB.HeatBathIsing
import Phi44Eps.Proofs.Foundations.HeatBathForm.Energy
import Mathlib.Probability.Kernel.Disintegration.Integral

/-!
# The Dirichlet form of a mixture

`HeatBathFormOfMixture.Stmt` (paper `paper/phi44eps.tex`, line 9374). Let `μ = ∫ κ(k) ν(dk)`. The function `G = μ[F | φ_{≠x}]` depends on `φ_{≠x}` only, so for almost every `k` the mean of the conditional
variance under `κ(k)` is at most `∫ (F - G)² dκ(k)`; the mean over `k` of the right-hand side is `∫ (F - G)² dμ`. The left-hand side is measurable in `k`, because the conditional means under `κ(k)`
have a version that is measurable in `k` and `φ` together: the disintegration of the kernel (`exists_joint_condExp`).
-/

open MeasureTheory ProbabilityTheory Filter

namespace Phi44Eps.Proofs

open HeatBathForm

/-- The conditional means given the other spins under the laws `κ(k)` have a jointly measurable version. -/
private theorem exists_joint_condExp {X K : Type*} [MeasurableSpace K] [Countable X] (κ : Kernel K (X → ℝ)) [IsMarkovKernel κ] (x : X) {F : (X → ℝ) → ℝ} (hF : Measurable F) :
    ∃ G : K × (X → ℝ) → ℝ, StronglyMeasurable G ∧ ∀ k, Integrable F (κ k) → (fun φ => G (k, φ)) =ᵐ[κ k] (κ k)[F | othersSigma x] := by
  classical
  let r : (X → ℝ) → {y // y ≠ x} → ℝ := fun φ y => φ y
  let e : (X → ℝ) → ({y // y ≠ x} → ℝ) × ℝ := fun φ => (r φ, φ x)
  let q : ({y // y ≠ x} → ℝ) × ℝ → X → ℝ := fun p y => if hy : y ≠ x then p.1 ⟨y, hy⟩ else p.2
  have hr : Measurable r := by fun_prop
  have he : Measurable e := hr.prodMk (measurable_pi_apply x)
  have hq : Measurable q := by
    refine measurable_pi_iff.2 fun y => ?_
    by_cases hy : y ≠ x
    · simp only [q, hy, ne_eq, not_false_eq_true, dite_true]
      fun_prop
    · simpa only [q, hy, dite_false] using measurable_snd
  have hqe (φ : X → ℝ) : q (e φ) = φ := by
    funext y
    by_cases hy : y = x
    · subst hy; simp [q, e]
    · simp [q, e, r, hy]
  let ρ : Kernel K (({y // y ≠ x} → ℝ) × ℝ) := κ.map e
  have hρm : IsMarkovKernel ρ := Kernel.IsMarkovKernel.map κ he
  let g : K × ({y // y ≠ x} → ℝ) → ℝ := fun p => ∫ t, F (q (p.2, t)) ∂ρ.condKernel p
  have hg : StronglyMeasurable g := by
    refine StronglyMeasurable.integral_kernel_prod_right' (κ := ρ.condKernel) (f := fun p : (K × ({y // y ≠ x} → ℝ)) × ℝ => F (q (p.1.2, p.2))) ?_
    exact (hF.comp (hq.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).stronglyMeasurable
  refine ⟨fun p => g (p.1, r p.2), hg.comp_measurable (measurable_fst.prodMk (hr.comp measurable_snd)), fun k hk => ?_⟩
  have hfst : Kernel.fst ρ k = (κ k).map r := by
    rw [Kernel.fst_apply, Kernel.map_apply _ he, Measure.map_map measurable_fst he]
    rfl
  have hint : Integrable (fun p => F (q p)) (ρ k) := by
    rw [Kernel.map_apply _ he]
    refine (integrable_map_measure (hF.comp hq).aestronglyMeasurable he.aemeasurable).2 ?_
    simpa only [Function.comp_def, hqe] using hk
  have hgk : Measurable fun ψ => g (k, ψ) := hg.measurable.comp measurable_prodMk_left
  have hgi : Integrable (fun φ => g (k, r φ)) (κ k) := by
    have h : Integrable (fun p => F (q p)) ((Kernel.fst ρ ⊗ₖ ρ.condKernel) k) := by rwa [ρ.disintegrate ρ.condKernel]
    have h2 : Integrable (fun ψ => g (k, ψ)) (Kernel.fst ρ k) := h.integral_compProd
    rw [hfst] at h2
    exact (integrable_map_measure hgk.aestronglyMeasurable hr.aemeasurable).1 h2
  refine ae_eq_condExp_of_forall_setIntegral_eq (othersSigma_le x) hk (fun s _ _ => hgi.integrableOn) (fun s hs _ => ?_)
    (hgk.comp (comap_measurable r)).stronglyMeasurable.aestronglyMeasurable
  obtain ⟨t, ht, rfl⟩ := hs
  have h1 := ProbabilityTheory.setIntegral_condKernel_univ_right (κ := ρ) k ht hint.integrableOn
  rw [hfst, setIntegral_map ht hgk.aestronglyMeasurable hr.aemeasurable, Kernel.map_apply _ he,
    setIntegral_map (f := fun p => F (q p)) (ht.prod MeasurableSet.univ) (hF.comp hq).aestronglyMeasurable he.aemeasurable] at h1
  simp only [hqe] at h1
  have h2 : e ⁻¹' (t ×ˢ Set.univ) = r ⁻¹' t := by
    ext φ
    simp [e]
  rwa [h2] at h1

/-- One site. -/
private theorem condVar_mixture {X K : Type*} [Finite X] [MeasurableSpace K] (ν : Measure K) [IsProbabilityMeasure ν] (κ : Kernel K (X → ℝ)) [IsMarkovKernel κ] {F : (X → ℝ) → ℝ}
    (hF : Measurable F) (hF₂ : MemLp F 2 (ν.bind κ)) (x : X) :
    Integrable (fun k => ∫ φ, condVar (othersSigma x) F (κ k) φ ∂κ k) ν ∧
      ∫ k, ∫ φ, condVar (othersSigma x) F (κ k) φ ∂κ k ∂ν ≤ ∫ φ, condVar (othersSigma x) F (ν.bind κ) φ ∂ν.bind κ := by
  have hμ : IsProbabilityMeasure (ν.bind κ) := inferInstance
  -- the square integrability passes to almost every law of the mixture
  have hfib {f : (X → ℝ) → ℝ} (hf : Measurable f) (hf₂ : MemLp f 2 (ν.bind κ)) :
      (∀ᵐ k ∂ν, MemLp f 2 (κ k)) ∧ Integrable (fun k => ∫ φ, f φ ^ 2 ∂κ k) ν ∧ ∫ k, ∫ φ, f φ ^ 2 ∂κ k ∂ν = ∫ φ, f φ ^ 2 ∂ν.bind κ := by
    have h := hf₂.integrable_sq
    have h' := (Measure.integrable_comp_iff h.1).1 h
    have h'' := h
    rw [Measure.comp_eq_comp_const_apply] at h''
    refine ⟨h'.1.mono fun k hk => (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).2 hk, by simpa using h'.2, ?_⟩
    rw [Measure.comp_eq_comp_const_apply, Kernel.integral_comp h'']
    rfl
  obtain ⟨hF₃, hFi, -⟩ := hfib hF hF₂
  obtain ⟨G, hG, hGe⟩ := exists_joint_condExp κ x hF
  have hnn (k : K) : 0 ≤ ∫ φ, condVar (othersSigma x) F (κ k) φ ∂κ k := by
    rw [condVar, integral_condExp (othersSigma_le x)]
    exact integral_nonneg fun φ => sq_nonneg _
  have hm : AEStronglyMeasurable (fun k => ∫ φ, condVar (othersSigma x) F (κ k) φ ∂κ k) ν := by
    have h : StronglyMeasurable fun k => ∫ φ, (F φ - G (k, φ)) ^ 2 ∂κ k :=
      StronglyMeasurable.integral_kernel_prod_right' (κ := κ) (f := fun p : K × (X → ℝ) => (F p.2 - G p) ^ 2) (((hF.comp measurable_snd).sub hG.measurable).pow_const 2).stronglyMeasurable
    refine h.aestronglyMeasurable.congr (hF₃.mono fun k hk => ?_)
    change ∫ φ, (F φ - G (k, φ)) ^ 2 ∂κ k = ∫ φ, condVar (othersSigma x) F (κ k) φ ∂κ k
    rw [condVar, integral_condExp (othersSigma_le x)]
    refine integral_congr_ae ((hGe k (hk.integrable one_le_two)).mono fun φ hφ => ?_)
    simp only [Pi.pow_apply, Pi.sub_apply, ← hφ]
  have hi : Integrable (fun k => ∫ φ, condVar (othersSigma x) F (κ k) φ ∂κ k) ν := by
    refine hFi.mono' hm (hF₃.mono fun k hk => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hnn k)]
    simpa using integral_condVar_le x hk (G := fun _ => 0) (memLp_const 0) aestronglyMeasurable_const
  refine ⟨hi, ?_⟩
  -- the conditional mean under the mixture is a competitor for almost every law
  let G₀ : (X → ℝ) → ℝ := (ν.bind κ)[F | othersSigma x]
  have hG₀ : StronglyMeasurable[othersSigma x] G₀ := stronglyMeasurable_condExp
  have hG₁ : Measurable G₀ := (hG₀.mono (othersSigma_le x)).measurable
  have hG₂ : MemLp G₀ 2 (ν.bind κ) := hF₂.condExp one_le_two
  obtain ⟨-, hDi, hDe⟩ := hfib (hF.sub hG₁) (hF₂.sub hG₂)
  have hR : ∫ φ, condVar (othersSigma x) F (ν.bind κ) φ ∂ν.bind κ = ∫ φ, (F - G₀) φ ^ 2 ∂ν.bind κ := by
    rw [condVar, integral_condExp (othersSigma_le x)]
    rfl
  rw [hR, ← hDe]
  refine integral_mono_ae hi hDi ?_
  filter_upwards [hF₃, (hfib hG₁ hG₂).1] with k h1 h2
  exact integral_condVar_le x h1 h2 hG₀.aestronglyMeasurable

/-- **The form decreases if we condition on more.** -/
public theorem heatBathFormOfMixture : HeatBathFormOfMixture.Stmt := by
  intro X K _ _ ν κ μ _ _ hμ F hF hF₂
  subst hμ
  have h := condVar_mixture ν κ hF hF₂
  refine ⟨integrable_finsetSum _ fun x _ => (h x).1, ?_⟩
  simp only [heatBathForm]
  rw [integral_finsetSum _ fun x _ => (h x).1]
  exact Finset.sum_le_sum fun x _ => (h x).2

end Phi44Eps.Proofs
