module

public import Phi44Eps.Proofs.S18A.Frozen.Coupling
import Phi44Eps.Proofs.Foundations.ObservationEnergy.Gaussian
import Phi44Eps.Proofs.Foundations.Reversible.Main
import Phi44Eps.Proofs.Foundations.Semigroup.Main
import Phi44Eps.Proofs.S18A.Frozen.SquareMeans
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The semigroup of the diffusion and the powers of the step of the recursion

Paper `paper/phi44eps.tex`, lines 7750–7768. With `T` the step of the recursion: `|⟨g, e^{σ𝓛} F⟩ - ⟨g, T F⟩| ≤ ‖g‖ ∑ w (8 S₀ σ³)^{1/2}` for `g ∈ L²` and `F` with the weight `w`
(`abs_semigroup_sub_step_le`). The semigroup consists of symmetric contractions, and `T` multiplies the sum of the weights by at most `1+σ`. So the differences of `⟨f, e^{jσ𝓛} F⟩` and `⟨f, T^j F⟩` add up as in the
recursion for `u_j` in the paper (`abs_semigroup_sub_iterate_le`), and no joint law of more than one step is needed.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Matrix InnerProductSpace

namespace Phi44Eps.Proofs.FrozenDrift.IsFrozenData

open Reversible Reversible.Wiener

variable {X : Type} [Fintype X] [DecidableEq X] {B : Matrix X X ℝ} {U : (X → ℝ) → ℝ} {M : (X → ℝ) → X → ℝ} {A : Matrix X X ℝ} {S₀ : ℝ}

/-- There is a process. -/
private theorem exists_process (H : IsFrozenData B U M A S₀) : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (W : X → ℝ≥0 → Ω → ℝ) (k : ℝ≥0 → Ω → X → ℝ),
    IsProbabilityMeasure P ∧ IsDiffusionFrom B U (gibbsMeasure U) W k P := by
  obtain ⟨Q, ⟨Ω, mΩ, P, W, k, hP, h, -⟩, -⟩ := (diffusionReversible X B U H.det H.energy).2
  exact ⟨Ω, mΩ, P, W, k, hP, h⟩

/-- The semigroup at two times. -/
theorem abs_semigroup_sub_le (H : IsFrozenData B U M A S₀) (g : Lp ℝ 2 (gibbsMeasure U)) {w : X → ℝ} {F : (X → ℝ) → ℝ} (hF : HasWeight w F) (s t : ℝ≥0) :
    |⟪g, diffusionSemigroup B (gibbsMeasure U) t (H.memLp hF).toLp⟫_ℝ - ⟪g, diffusionSemigroup B (gibbsMeasure U) s (H.memLp hF).toLp⟫_ℝ| ≤
      ‖g‖ * ((∑ x, w x) * √(2 * |(t : ℝ) - s| * S₀)) := by
  obtain ⟨Ω, _, P, W, k, _, hk⟩ := H.exists_process
  exact H.abs_semigroup_sub_le_of_process hk g hF s t

section Process

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {W : X → ℝ≥0 → Ω → ℝ} {k : ℝ≥0 → Ω → X → ℝ}

/-- The initial field and the noise of the first step are independent. -/
private theorem map_pair (hk : IsDiffusionFrom B U (gibbsMeasure U) W k P) {σ : ℝ} (hσ : 0 ≤ σ) :
    AEMeasurable (fun ω => (k 0 ω, frozenNoise B σ (noiseDriver W ω))) P ∧
      P.map (fun ω => (k 0 ω, frozenNoise B σ (noiseDriver W ω))) = (gibbsMeasure U).prod ((centredGaussian (Bᵀ * B)).map fun z => √(1 - Real.exp (-2 * σ)) • z) := by
  have hS : Measurable (WithLp.toLp 2 : (X → ℝ) → EuclideanSpace ℝ X) := WithLp.measurable_toLp 2 _
  have hS' : Measurable (WithLp.ofLp : EuclideanSpace ℝ X → X → ℝ) := WithLp.measurable_ofLp 2 _
  obtain ⟨h1, h2⟩ := map_initial_noiseDriver hk.data hS
  have hμ : IsProbabilityMeasure (gibbsMeasure U) := hk.data.initial_law.map_eq ▸ (Measure.isProbabilityMeasure_map_iff hk.data.initial_law.aemeasurable).2 inferInstance
  have hμ' : IsProbabilityMeasure ((gibbsMeasure U).map (WithLp.toLp 2)) := (Measure.isProbabilityMeasure_map_iff hS.aemeasurable).2 inferInstance
  have hq : Measurable (Prod.map (WithLp.ofLp : EuclideanSpace ℝ X → X → ℝ) (frozenNoise B σ)) := hS'.prodMap (measurable_frozenNoise B σ)
  refine ⟨hq.comp_aemeasurable h1, ?_⟩
  have h3 := congrArg (Measure.map (Prod.map (WithLp.ofLp : EuclideanSpace ℝ X → X → ℝ) (frozenNoise B σ))) h2
  rw [AEMeasurable.map_map_of_aemeasurable hq.aemeasurable h1, ← Measure.map_prod_map _ _ hS' (measurable_frozenNoise B σ), map_frozenNoise B hσ, Measure.map_map hS' hS] at h3
  refine h3.trans ?_
  congr 1
  exact Measure.map_id

/-- `𝔼[g(k(0)) F(h^{(1)})] = ⟨g, T F⟩`. -/
private theorem integral_frozen (hk : IsDiffusionFrom B U (gibbsMeasure U) W k P) (hM : Continuous M) {σ : ℝ} (hσ : 0 ≤ σ) (g : Lp ℝ 2 (gibbsMeasure U)) {F : (X → ℝ) → ℝ} (hF : Continuous F)
    (hi : Integrable (fun ω => g (k 0 ω) * F (frozen B M σ W k ω)) P) :
    ∫ ω, g (k 0 ω) * F (frozen B M σ W k ω) ∂P = ∫ h, g h * FrozenDrift.step M (Bᵀ * B) σ F h ∂gibbsMeasure U := by
  obtain ⟨h1, h2⟩ := map_pair hk hσ
  have hc : Measurable fun z : X → ℝ => √(1 - Real.exp (-2 * σ)) • z := by fun_prop
  have hν := ObsEnergy.isGaussian_centredGaussian (Bᵀ * B)
  have hν' : IsProbabilityMeasure ((centredGaussian (Bᵀ * B)).map fun z => √(1 - Real.exp (-2 * σ)) • z) := (Measure.isProbabilityMeasure_map_iff hc.aemeasurable).2 inferInstance
  have hμ : IsProbabilityMeasure (gibbsMeasure U) := hk.data.initial_law.map_eq ▸ (Measure.isProbabilityMeasure_map_iff hk.data.initial_law.aemeasurable).2 inferInstance
  let Φ (p : (X → ℝ) × (X → ℝ)) : ℝ := g p.1 * F (Real.exp (-σ) • p.1 + (1 - Real.exp (-σ)) • M p.1 + p.2)
  have hΦ : AEStronglyMeasurable Φ ((gibbsMeasure U).prod ((centredGaussian (Bᵀ * B)).map fun z => √(1 - Real.exp (-2 * σ)) • z)) :=
    (Lp.aestronglyMeasurable g).comp_fst.mul (by fun_prop :
      Continuous fun p : (X → ℝ) × (X → ℝ) => F (Real.exp (-σ) • p.1 + (1 - Real.exp (-σ)) • M p.1 + p.2)).aestronglyMeasurable
  have hΦ' := hΦ
  rw [← h2] at hΦ'
  have h3 : ∫ ω, g (k 0 ω) * F (frozen B M σ W k ω) ∂P = ∫ p, Φ p ∂(gibbsMeasure U).prod ((centredGaussian (Bᵀ * B)).map fun z => √(1 - Real.exp (-2 * σ)) • z) := by
    rw [← h2, integral_map h1 hΦ']
    rfl
  have h4 : Integrable Φ ((gibbsMeasure U).prod ((centredGaussian (Bᵀ * B)).map fun z => √(1 - Real.exp (-2 * σ)) • z)) := by
    rw [← h2, integrable_map_measure hΦ' h1]
    exact hi
  rw [h3, integral_prod _ h4]
  refine integral_congr_ae (ae_of_all _ fun h => ?_)
  simp only [Φ, integral_const_mul, FrozenDrift.step]
  have h5 : Continuous fun z : X → ℝ => F (Real.exp (-σ) • h + (1 - Real.exp (-σ)) • M h + z) := by fun_prop
  rw [integral_map hc.aemeasurable h5.aestronglyMeasurable]

end Process

/-- **One step of the diffusion and one step of the recursion.** -/
theorem abs_semigroup_sub_step_le (H : IsFrozenData B U M A S₀) (g : Lp ℝ 2 (gibbsMeasure U)) {w : X → ℝ} {F : (X → ℝ) → ℝ} (hF : HasWeight w F) {σ : ℝ} (hσ : 0 ≤ σ) :
    |⟪g, diffusionSemigroup B (gibbsMeasure U) σ (H.memLp hF).toLp⟫_ℝ - ∫ h, g h * FrozenDrift.step M (Bᵀ * B) σ F h ∂gibbsMeasure U| ≤ ‖g‖ * ((∑ x, w x) * √(8 * S₀ * σ ^ 3)) := by
  obtain ⟨Ω, _, P, W, k, _, hk⟩ := H.exists_process
  have hd := H.step_error hk hσ
  have hY := H.memLp_comp hk (H.memLp hF) σ.toNNReal
  have hY' : MemLp (fun ω => F (frozen B M σ W k ω)) 2 P := hF.memLp fun x => by
    have h1 := (H.memLp_comp hk (H.memLp_coord x) σ.toNNReal).sub (hd x).1
    refine (memLp_congr_ae (ae_of_all _ fun ω => ?_)).1 h1
    simp only [Pi.sub_apply, sub_sub_cancel]
  have h1 := H.inner_semigroup hk g (H.memLp hF) σ.toNNReal
  rw [Real.coe_toNNReal σ hσ] at h1
  rw [h1, ← integral_frozen hk H.continuous_drift hσ g hF.continuous ((H.memLp_comp hk (Lp.memLp g) 0).integrable_mul hY')]
  refine H.abs_sub_le hk g hY hY' (Finset.sum_nonneg fun x _ => hF.nonneg x) ?_
  exact (memLp_of_weighted hF.nonneg (hY.sub hY').aestronglyMeasurable (fun x => ⟨(hd x).1.integrable_sq, (hd x).2⟩) (ae_of_all _ fun ω => hF.le _ _)).2

omit [Fintype X] [DecidableEq X] in
/-- `∫ g F dμ` as a scalar product. -/
private theorem integral_eq_inner {μ : Measure (X → ℝ)} (g : Lp ℝ 2 μ) {F : (X → ℝ) → ℝ} (hF : MemLp F 2 μ) : ∫ h, g h * F h ∂μ = ⟪g, hF.toLp⟫_ℝ := by
  rw [L2.inner_def]
  refine integral_congr_ae (hF.coeFn_toLp.mono fun h h1 => ?_)
  simp only [h1, RCLike.inner_apply, conj_trivial, mul_comm]

/-- **The diffusion and the recursion after `n` steps.** -/
theorem abs_semigroup_sub_iterate_le (H : IsFrozenData B U M A S₀) (g : Lp ℝ 2 (gibbsMeasure U)) {σ : ℝ} (hσ : 0 ≤ σ) (n : ℕ) : ∀ {w : X → ℝ} {F : (X → ℝ) → ℝ} (hF : HasWeight w F),
    |⟪g, diffusionSemigroup B (gibbsMeasure U) (n * σ) (H.memLp hF).toLp⟫_ℝ - ∫ h, g h * ((FrozenDrift.step M (Bᵀ * B) σ)^[n] F) h ∂gibbsMeasure U| ≤
      ‖g‖ * ((∑ x, w x) * √(8 * S₀ * σ ^ 3) * ∑ i ∈ Finset.range n, (1 + σ) ^ i) := by
  have hprop := (diffusionSemigroupProperties X B U H.det H.energy.contDiff (gibbsMeasure U) rfl H.energy.isProbabilityMeasure).2
  induction n with
  | zero =>
    intro w F hF
    rw [Function.iterate_zero, id, integral_eq_inner g (H.memLp hF), Nat.cast_zero, zero_mul, diffusionSemigroup, ite_eq_left rfl]
    simp
  | succ n ih =>
    intro w F hF
    obtain ⟨w', hF', hw'⟩ := H.step hF hσ
    have hn : 0 ≤ (n : ℝ) * σ := by positivity
    set E := √(8 * S₀ * σ ^ 3)
    have h1 := (hprop (H.memLp hF).toLp).2.2.1 (n * σ) σ hn hσ
    have h2 := (hprop (diffusionSemigroup B (gibbsMeasure U) σ (H.memLp hF).toLp)).2.2.2.1 (n * σ) g hn
    have h3 := (hprop (H.memLp hF').toLp).2.2.2.1 (n * σ) g hn
    have h4 := H.abs_semigroup_sub_step_le (diffusionSemigroup B (gibbsMeasure U) (n * σ) g) hF hσ
    rw [integral_eq_inner _ (H.memLp hF'), ← h3, ← h2, ← h1] at h4
    have h5 := ih hF'
    have h6 := (hprop g).2.2.2.2.1 (n * σ) hn
    have hE : 0 ≤ E := Real.sqrt_nonneg _
    have hw : 0 ≤ ∑ x, w x := Finset.sum_nonneg fun x _ => hF.nonneg x
    have hs : 0 ≤ ∑ i ∈ Finset.range n, (1 + σ) ^ i := Finset.sum_nonneg fun i _ => by positivity
    rw [Function.iterate_succ_apply, Nat.cast_succ, add_mul, one_mul]
    refine (_root_.abs_sub_le _ _ _).trans ((add_le_add (h4.trans (mul_le_mul_of_nonneg_right h6 (mul_nonneg hw hE)))
      (h5.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hw' hE) hs) (norm_nonneg g)))).trans_eq ?_)
    have h7 : ∑ i ∈ Finset.range (n + 1), (1 + σ) ^ i = (1 + σ) * ∑ i ∈ Finset.range n, (1 + σ) ^ i + 1 := by
      rw [Finset.sum_range_succ', Finset.mul_sum, pow_zero]
      simp only [pow_succ']
    rw [h7]
    ring

end Phi44Eps.Proofs.FrozenDrift.IsFrozenData
