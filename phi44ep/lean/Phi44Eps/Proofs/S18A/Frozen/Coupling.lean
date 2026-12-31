module

public import Phi44Eps.Proofs.S18A.Frozen.Weights
public import Phi44Eps.Statements.Foundations.FndB.Diffusion
import Phi44Eps.Proofs.Foundations.Association.Increment
public import Phi44Eps.Proofs.Foundations.Reversible.DriverLaw
import Phi44Eps.Proofs.Foundations.Reversible.Main
import Phi44Eps.Proofs.Foundations.SemigroupOfDynamics.Main
public import Phi44Eps.Proofs.S18A.Frozen.Noise
import Phi44Eps.Proofs.S18A.Frozen.Path
import Phi44Eps.Proofs.S18A.Frozen.SquareMeans

/-!
# One step of the diffusion and one step of the recursion

Paper `paper/phi44eps.tex`, lines 7750–7768, for a general energy `U` with the mobility `S = Bᵀ B`, whose drift is `-h + M(h)` with `|M(h) - M(h')| ≤ A |h - h'|`, `A ≥ 0` with row sums at most `2`. The diffusion
`k` and the step of the recursion that starts from `k(0)` with the same noise differ at the time `σ` by at most `(8 S(x,x) σ³)^{1/2}` in `L²` (`step_error`). For `g ∈ L²` and `F` with
the weight `w`, `|⟨g, e^{t𝓛} F⟩ - ⟨g, e^{s𝓛} F⟩| ≤ ‖g‖ ∑ w (2 |t-s| S₀)^{1/2}` (`abs_semigroup_sub_le_of_process`).
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Matrix InnerProductSpace

namespace Phi44Eps.Proofs.FrozenDrift

open Reversible Reversible.Wiener

variable {X : Type} [Fintype X] [DecidableEq X]

/-- The data of Step 1 of the proof of Proposition 18.2: the diffusion with the energy `U` and the mobility `Bᵀ B` has the drift `-h + M(h)`, `M` is Lipschitz with the matrix `A` of row sums
at most `2`, and the diagonal of the mobility is at most `S₀`. -/
structure IsFrozenData (B : Matrix X X ℝ) (U : (X → ℝ) → ℝ) (M : (X → ℝ) → X → ℝ) (A : Matrix X X ℝ) (S₀ : ℝ) : Prop where
  det : IsUnit B.det
  energy : IsGibbsEnergy U
  drift : diffusionDrift B U = fun k => -k + M k
  nonneg : ∀ x y, 0 ≤ A x y
  row : ∀ x, ∑ y, A x y ≤ 2
  lipschitz : ∀ h h' x, |M h x - M h' x| ≤ ∑ y, A x y * |h y - h' y|
  diag : ∀ x, (Bᵀ * B) x x ≤ S₀
  diag_nonneg : 0 ≤ S₀

variable {B : Matrix X X ℝ} {U : (X → ℝ) → ℝ} {M : (X → ℝ) → X → ℝ} {A : Matrix X X ℝ} {S₀ : ℝ}

namespace IsFrozenData

theorem continuous_drift (H : IsFrozenData B U M A S₀) : Continuous M :=
  continuous_pi fun x => (⟨H.nonneg x, fun h h' => H.lipschitz h h' x⟩ : HasWeight (A x) fun h => M h x).continuous

theorem memLp_coord (H : IsFrozenData B U M A S₀) (x : X) : MemLp (fun h : X → ℝ => h x) 2 (gibbsMeasure U) := by
  refine (memLp_two_iff_integrable_sq (measurable_pi_apply x).aestronglyMeasurable).2 ((H.energy.moments 2).mono' ((measurable_pi_apply x).pow_const 2).aestronglyMeasurable (ae_of_all _ fun h => ?_))
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm h x) 2

theorem memLp (H : IsFrozenData B U M A S₀) {w : X → ℝ} {F : (X → ℝ) → ℝ} (hF : HasWeight w F) : MemLp F 2 (gibbsMeasure U) := by
  have := H.energy.isProbabilityMeasure
  exact hF.memLp (φ := fun h => h) H.memLp_coord

theorem step (H : IsFrozenData B U M A S₀) {w : X → ℝ} {F : (X → ℝ) → ℝ} (hF : HasWeight w F) {σ : ℝ} (hσ : 0 ≤ σ) :
    ∃ w' : X → ℝ, HasWeight w' (FrozenDrift.step M (Bᵀ * B) σ F) ∧ ∑ x, w' x ≤ (1 + σ) * ∑ x, w x := hF.step H.nonneg H.row H.lipschitz hσ

/-! ### The process -/

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {W : X → ℝ≥0 → Ω → ℝ} {k : ℝ≥0 → Ω → X → ℝ}

theorem aemeasurable (H : IsFrozenData B U M A S₀) (hk : IsDiffusionFrom B U (gibbsMeasure U) W k P) (t : ℝ≥0) : AEMeasurable (k t) P :=
  ((diffusionReversible X B U H.det H.energy).1 Ω P W k hk).1.aemeasurable t

theorem map_law (H : IsFrozenData B U M A S₀) (hk : IsDiffusionFrom B U (gibbsMeasure U) W k P) (t : ℝ≥0) : P.map (k t) = gibbsMeasure U := by
  obtain ⟨hm, hs⟩ := ((diffusionReversible X B U H.det H.energy).1 Ω P W k hk).1
  have h := congrArg (Measure.map fun v : Fin 1 → X → ℝ => v 0) (hs t 1 fun _ => 0)
  rw [AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply _).aemeasurable (AEMeasurable.of_eval fun _ => hm _),
    AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply _).aemeasurable (AEMeasurable.of_eval fun _ => hm _)] at h
  simp only [zero_add] at h
  exact h.trans hk.data.initial_law.map_eq

theorem memLp_comp (H : IsFrozenData B U M A S₀) (hk : IsDiffusionFrom B U (gibbsMeasure U) W k P) {F : (X → ℝ) → ℝ} (hF : MemLp F 2 (gibbsMeasure U)) (t : ℝ≥0) :
    MemLp (fun ω => F (k t ω)) 2 P := (H.map_law hk t ▸ hF).comp_of_map (H.aemeasurable hk t)

private theorem ae_comp (H : IsFrozenData B U M A S₀) (hk : IsDiffusionFrom B U (gibbsMeasure U) W k P) {F G : (X → ℝ) → ℝ} (h : F =ᵐ[gibbsMeasure U] G) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, F (k t ω) = G (k t ω) := ae_of_ae_map (H.aemeasurable hk t) (by rw [H.map_law hk t]; exact h)

theorem sqrt_integral_sq (H : IsFrozenData B U M A S₀) (hk : IsDiffusionFrom B U (gibbsMeasure U) W k P) (g : Lp ℝ 2 (gibbsMeasure U)) : √(∫ ω, g (k 0 ω) ^ 2 ∂P) = ‖g‖ := by
  have h : ∫ ω, g (k 0 ω) ^ 2 ∂P = ‖g‖ ^ 2 := by
    have h1 : ∫ h, g h ^ 2 ∂P.map (k 0) = ∫ ω, g (k 0 ω) ^ 2 ∂P :=
      integral_map (H.aemeasurable hk 0) (f := fun h => g h ^ 2) (by rw [H.map_law hk 0]; exact (Lp.aestronglyMeasurable g).pow 2)
    rw [← h1, H.map_law hk 0, ← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae (ae_of_all _ fun h => by simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs])
  rw [h, Real.sqrt_sq (norm_nonneg g)]

/-- `⟨g, e^{t𝓛} F⟩ = 𝔼[g(k(0)) F(k(t))]`. -/
theorem inner_semigroup (H : IsFrozenData B U M A S₀) (hk : IsDiffusionFrom B U (gibbsMeasure U) W k P) (g : Lp ℝ 2 (gibbsMeasure U)) {F : (X → ℝ) → ℝ} (hF : MemLp F 2 (gibbsMeasure U)) (t : ℝ≥0) :
    ⟪g, diffusionSemigroup B (gibbsMeasure U) t hF.toLp⟫_ℝ = ∫ ω, g (k 0 ω) * F (k t ω) ∂P := by
  rw [← ((diffusionSemigroupOfDynamics X B U H.det H.energy Ω P W).1 k hk hF.toLp g t).2, observableCorr, Real.toNNReal_coe]
  exact integral_congr_ae ((H.ae_comp hk hF.coeFn_toLp t).mono fun ω h => by simp only [h])

/-- The difference of two means `𝔼[g(k(0)) Y]`. -/
theorem abs_sub_le (H : IsFrozenData B U M A S₀) (hk : IsDiffusionFrom B U (gibbsMeasure U) W k P) (g : Lp ℝ 2 (gibbsMeasure U)) {Y Y' : Ω → ℝ} (hY : MemLp Y 2 P) (hY' : MemLp Y' 2 P)
    {a K : ℝ} (ha : 0 ≤ a) (h : ∫ ω, (Y ω - Y' ω) ^ 2 ∂P ≤ a ^ 2 * K) : |∫ ω, g (k 0 ω) * Y ω ∂P - ∫ ω, g (k 0 ω) * Y' ω ∂P| ≤ ‖g‖ * (a * √K) := by
  have hg := H.memLp_comp hk (Lp.memLp g) 0
  have i1 : Integrable (fun ω => g (k 0 ω) * Y ω) P := hg.integrable_mul hY
  have i2 : Integrable (fun ω => g (k 0 ω) * Y' ω) P := hg.integrable_mul hY'
  rw [← integral_sub i1 i2]
  simp only [← mul_sub]
  refine (abs_integral_mul_le hg (hY.sub hY')).trans ?_
  rw [H.sqrt_integral_sq hk]
  refine mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt h).trans_eq ?_) (norm_nonneg g)
  rw [Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha]

private theorem increment (H : IsFrozenData B U M A S₀) (hk : IsDiffusionFrom B U (gibbsMeasure U) W k P) (s t : ℝ≥0) (x : X) :
    Integrable (fun ω => (k t ω x - k s ω x) ^ 2) P ∧ ∫ ω, (k t ω x - k s ω x) ^ 2 ∂P ≤ 2 * |(t : ℝ) - s| * S₀ := by
  obtain ⟨h1, h2⟩ := stationaryIncrement X B U H.det H.energy Ω P W k hk s t x
  exact ⟨h1, h2.trans (mul_le_mul_of_nonneg_left (H.diag x) (by positivity))⟩

/-- Two functions with the same weight at two times. -/
theorem abs_semigroup_sub_le_of_process (H : IsFrozenData B U M A S₀) (hk : IsDiffusionFrom B U (gibbsMeasure U) W k P) (g : Lp ℝ 2 (gibbsMeasure U)) {w : X → ℝ} {F : (X → ℝ) → ℝ} (hF : HasWeight w F)
    (s t : ℝ≥0) : |⟪g, diffusionSemigroup B (gibbsMeasure U) t (H.memLp hF).toLp⟫_ℝ - ⟪g, diffusionSemigroup B (gibbsMeasure U) s (H.memLp hF).toLp⟫_ℝ| ≤
      ‖g‖ * ((∑ x, w x) * √(2 * |(t : ℝ) - s| * S₀)) := by
  have hY (t : ℝ≥0) := H.memLp_comp hk (H.memLp hF) t
  rw [H.inner_semigroup hk, H.inner_semigroup hk]
  refine H.abs_sub_le hk g (hY t) (hY s) (Finset.sum_nonneg fun x _ => hF.nonneg x) ?_
  exact (memLp_of_weighted hF.nonneg ((hY t).sub (hY s)).aestronglyMeasurable (H.increment hk s t) (ae_of_all _ fun ω => hF.le _ _)).2

/-- The step of the recursion with the noise of the diffusion. -/
@[expose] noncomputable def frozen (B : Matrix X X ℝ) (M : (X → ℝ) → X → ℝ) (σ : ℝ) (W : X → ℝ≥0 → Ω → ℝ) (k : ℝ≥0 → Ω → X → ℝ) (ω : Ω) : X → ℝ :=
  Real.exp (-σ) • k 0 ω + (1 - Real.exp (-σ)) • M (k 0 ω) + frozenNoise B σ (noiseDriver W ω)

/-- **The error of one step** (lines 7762–7766). -/
theorem step_error (H : IsFrozenData B U M A S₀) (hk : IsDiffusionFrom B U (gibbsMeasure U) W k P) {σ : ℝ} (hσ : 0 ≤ σ) (x : X) :
    MemLp (fun ω => k σ.toNNReal ω x - frozen B M σ W k ω x) 2 P ∧ ∫ ω, (k σ.toNNReal ω x - frozen B M σ W k ω x) ^ 2 ∂P ≤ 8 * S₀ * σ ^ 3 := by
  have hMc := H.continuous_drift
  let G (s : ℝ) (ω : Ω) : ℝ := Real.exp (-(σ - s)) * (M (k s.toNNReal ω) x - M (k 0 ω) x)
  have hG : ∀ s ∈ Icc 0 σ, MemLp (G s) 2 P ∧ ∫ ω, G s ω ^ 2 ∂P ≤ 8 * S₀ * σ := by
    intro s hs
    have hm (t : ℝ≥0) : AEMeasurable (fun ω => M (k t ω) x) P := ((continuous_apply x).comp hMc).measurable.comp_aemeasurable (H.aemeasurable hk t)
    have h1 := memLp_of_weighted (P := P) (Y := G s) (Z := fun y ω => k s.toNNReal ω y - k 0 ω y) (w := A x) (K := 2 * σ * S₀) (H.nonneg x)
      (((hm _).sub (hm _)).const_mul _).aestronglyMeasurable (fun y => ?_) (ae_of_all _ fun ω => ?_)
    · refine ⟨h1.1, h1.2.trans ?_⟩
      have h2 : 0 ≤ ∑ y, A x y := Finset.sum_nonneg fun y _ => H.nonneg x y
      have h3 : (∑ y, A x y) ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ h2 (H.row x) 2
      refine (mul_le_mul_of_nonneg_right h3 (mul_nonneg (mul_nonneg zero_le_two hσ) H.diag_nonneg)).trans_eq ?_
      ring
    · obtain ⟨h2, h3⟩ := H.increment hk 0 s.toNNReal y
      refine ⟨h2, h3.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ zero_le_two) H.diag_nonneg)⟩
      rw [NNReal.coe_zero, sub_zero, Real.coe_toNNReal s hs.1, abs_of_nonneg hs.1]
      exact hs.2
    · rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      refine (mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.2 (neg_nonpos.2 (sub_nonneg.2 hs.2)))).trans (H.lipschitz _ _ x)
  have hpath : ∀ᵐ ω ∂P, Continuous (fun t => k t ω) ∧ k σ.toNNReal ω x - frozen B M σ W k ω x = ∫ s in (0 : ℝ)..σ, G s ω := by
    filter_upwards [hk.solution, ae_continuous_noise hk.data.noise] with ω h1 h2
    have h3 : IsForcedPath (fun _ k => -k + M k) (fun t => √2 • (Bᵀ *ᵥ fun y => noiseDriver W ω t y)) fun t => k t ω := by
      rw [IsDiffusionPath, H.drift] at h1
      convert h1 using 5 with t y
      rw [noiseDriver_apply h2]
      rfl
    refine ⟨h3.continuous, ?_⟩
    rw [← path_step hMc h3 hσ x]
    simp only [frozen, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  obtain ⟨h1, h2⟩ := memLp_integral hσ hG (hpath.mono fun ω hω => by
    have h1 : Continuous fun s : ℝ => M (k s.toNNReal ω) x := (continuous_apply x).comp (hMc.comp (hω.1.comp continuous_real_toNNReal))
    exact ((by fun_prop : Continuous fun s : ℝ => Real.exp (-(σ - s))).mul (h1.sub continuous_const)).continuousOn)
  have e : (fun ω => k σ.toNNReal ω x - frozen B M σ W k ω x) =ᵐ[P] fun ω => ∫ s in (0 : ℝ)..σ, G s ω := hpath.mono fun ω h => h.2
  refine ⟨(memLp_congr_ae e).2 h1, ?_⟩
  rw [integral_congr_ae (e.mono fun ω h => by simp only [h] : (fun ω => (k σ.toNNReal ω x - frozen B M σ W k ω x) ^ 2) =ᵐ[P] fun ω => (∫ s in (0 : ℝ)..σ, G s ω) ^ 2)]
  refine h2.trans_eq ?_
  ring

end IsFrozenData

end Phi44Eps.Proofs.FrozenDrift
