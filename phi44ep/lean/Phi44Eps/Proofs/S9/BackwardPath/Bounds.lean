module

public import Phi44Eps.Proofs.S9.BackwardPath.System
public import Phi44Eps.Proofs.S9.BackwardPath.Extension
public import Phi44Eps.Proofs.S9.BackwardPath.Noise
public import Phi44Eps.Proofs.S10.Calculus.Tests
import Phi44Eps.Proofs.S9.BackwardPath.Measurable
import Phi44Eps.Proofs.S9.BackwardPath.Size
import Phi44Eps.Proofs.S9.BackwardPath.Tangent
import Phi44Eps.Proofs.S9.BackwardPath.Version
import Phi44Eps.Proofs.S9.Size.Amplitude
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# The two properties of the backward path, for one system

From the properties `IsSystem` of the data and the bound of the noise follow both parts of the paper's Lemma 9.11 (`paper/phi44eps.tex`, lines 3202–3240), with constants that depend only on the constants of the hypotheses
(`IsSystem.backwardPathBounds`). In part (ii) the function `f_r` is `z ↦ r^{(3+α)/2} E(h_r)(rz)` with the extension `E`, after a change on a null set.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.BackPath

open PathPosed KernelNorm

/-- The constants in part (ii). -/
@[expose] noncomputable def sizeConst (A₁ A₂ : ℝ) (Cn : ℕ → ℝ) (p : ℕ) : ℝ := ((1 + A₁) * 2) ^ p * (1 + A₂ ^ p * (1 + |Cn (p + 4)|))

/-- From the pathwise bound to the moments. -/
private theorem lintegral_size_le {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {A₁ A₂ y : ℝ} (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) (hy : 0 ≤ y) {Cn : ℕ → ℝ} {T : Ω → ℝ≥0∞} (hT : Measurable T)
    (hTp : ∀ p, 4 ≤ p → ∫⁻ ω, T ω ^ p ∂P ≤ ENNReal.ofReal (Cn p)) {A : Ω → ℝ≥0∞} (hA : ∀ᵐ ω ∂P, A ω ≤ ENNReal.ofReal (A₁ * y) + ENNReal.ofReal A₂ * T ω) (p : ℕ) :
    ∫⁻ ω, (1 + A ω) ^ p ∂P ≤ ENNReal.ofReal (sizeConst A₁ A₂ Cn p * (1 + y) ^ p) := by
  have h1 (ω : Ω) (h : A ω ≤ ENNReal.ofReal (A₁ * y) + ENNReal.ofReal A₂ * T ω) : (1 + A ω) ^ p ≤ ENNReal.ofReal ((1 + A₁) * (1 + y) * 2) ^ p * (1 + ENNReal.ofReal A₂ ^ p * (1 + T ω ^ (p + 4))) := by
    have h2 : 1 + A ω ≤ ENNReal.ofReal ((1 + A₁) * (1 + y)) * (1 + ENNReal.ofReal A₂ * T ω) := by
      have h3 : 1 + ENNReal.ofReal (A₁ * y) ≤ ENNReal.ofReal ((1 + A₁) * (1 + y)) := by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity)]
        exact ENNReal.ofReal_le_ofReal (by nlinarith)
      have h4 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal ((1 + A₁) * (1 + y)) := le_self_add.trans h3
      calc 1 + A ω ≤ 1 + ENNReal.ofReal (A₁ * y) + ENNReal.ofReal A₂ * T ω := by rw [add_assoc]; exact add_le_add le_rfl h
        _ ≤ ENNReal.ofReal ((1 + A₁) * (1 + y)) + ENNReal.ofReal ((1 + A₁) * (1 + y)) * (ENNReal.ofReal A₂ * T ω) := add_le_add h3 (le_mul_of_one_le_left zero_le h4)
        _ = _ := by ring
    have h5 (x : ℝ≥0∞) : (1 + x) ^ p ≤ 2 ^ p * (1 + x ^ p) := by
      rcases le_total x 1 with hx | hx
      · refine (pow_le_pow_left₀ zero_le (add_le_add le_rfl hx) p).trans ?_
        rw [one_add_one_eq_two]
        exact le_mul_of_one_le_right zero_le le_self_add
      · refine (pow_le_pow_left₀ zero_le (add_le_add hx le_rfl) p).trans ?_
        rw [← two_mul, mul_pow]
        exact mul_le_mul_right le_add_self _
    have h6 : T ω ^ p ≤ 1 + T ω ^ (p + 4) := by
      rcases le_total (T ω) 1 with hx | hx
      · exact (pow_le_one₀ zero_le hx).trans le_self_add
      · exact (pow_le_pow_right₀ hx (by omega)).trans le_add_self
    refine (pow_le_pow_left₀ zero_le h2 p).trans ?_
    rw [mul_pow, ENNReal.ofReal_mul (by positivity : 0 ≤ (1 + A₁) * (1 + y)), ENNReal.ofReal_ofNat, mul_pow, mul_assoc]
    refine mul_le_mul_right ((h5 _).trans (mul_le_mul_right (add_le_add le_rfl ?_) _)) _
    rw [mul_pow]
    exact mul_le_mul_right h6 _
  have hm : Measurable fun ω => 1 + T ω ^ (p + 4) := (hT.pow_const _).const_add 1
  refine (lintegral_mono_ae (hA.mono h1)).trans ?_
  rw [lintegral_const_mul _ ((hm.const_mul _).const_add 1), lintegral_add_left measurable_const, lintegral_const_mul _ hm, lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
  have h7 : ∫⁻ ω, T ω ^ (p + 4) ∂P ≤ ENNReal.ofReal |Cn (p + 4)| := (hTp _ (by omega)).trans (ENNReal.ofReal_le_ofReal (le_abs_self _))
  refine (mul_le_mul_right (add_le_add le_rfl (mul_le_mul_right (add_le_add le_rfl h7) _)) _).trans_eq ?_
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (abs_nonneg _), ← ENNReal.ofReal_pow hA₂, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add zero_le_one (by positivity), ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_mul (by positivity), sizeConst]
  congr 1
  rw [mul_right_comm (1 + A₁), mul_pow _ (1 + y)]
  ring

section System

variable {X I : Type} [Fintype I] {B : BackwardSystem X} {ε c β C' a b C₀ : ℝ} {p : I × Site → Space} {ρ : I × Site → X} {κ : I → ℝ} {q : ℝ → X → I × Site → ℝ} {qb : X → I × Site → ℝ≥0∞} {Gb : I → Site → ℝ≥0∞}
  {m : I → ℝ → Field → Site → ℝ} {cv : I → ℝ → Field → Site → Site → ℝ} {G : ℝ → I → Site → ℝ≥0∞} {Q : ℝ → Space → I × Site → ℝ}

/-- A regular sample of the noise. -/
private theorem regular_of_isTame {M : ℝ → X → ℝ} (hM : B.IsTame a b M) : Regular (fun x => 1 + ‖B.pos x‖) a b M := by
  obtain ⟨n, h1, h2, A, h3⟩ := hM
  refine ⟨⟨A, fun r hr x => ?_⟩, fun x => ?_⟩
  · rw [(h1 r hr).2 x]
    simpa [coordDeriv] using h3 r hr 0 (by norm_num) (fun i => i.elim0) (B.pos x)
  · have h4 := (h2 0 (by norm_num) fun i => i.elim0).comp (f := fun r => (r, B.pos x)) (s := Icc a b) (by fun_prop) fun r hr => ⟨hr, mem_univ _⟩
    refine h4.congr fun r hr => ?_
    rw [(h1 r hr).2 x]
    simp [coordDeriv]

private theorem grows_pointSource {f : Space → ℝ} (hf : IsC2Source f) (hb : 0 < b) : Grows (fun x => 1 + ‖B.pos x‖) (pointSource ε b B.pos f) := by
  obtain ⟨-, A, hA⟩ := hf
  have hA0 : 0 ≤ A := by simpa using (abs_nonneg _).trans (hA 0 (by norm_num) (fun i => i.elim0) 0)
  refine ⟨b ^ (-((3 + alphaExp ε) / 2)) * (A * (1 + b⁻¹)), fun x => ?_⟩
  have h1 : |f (b⁻¹ • B.pos x)| ≤ A * (1 + ‖b⁻¹ • B.pos x‖) := by simpa [coordDeriv] using hA 0 (by norm_num) (fun i => i.elim0) (b⁻¹ • B.pos x)
  have h2 : 0 < b⁻¹ := inv_pos.2 hb
  rw [norm_smul, Real.norm_of_nonneg h2.le] at h1
  have h3 : 0 < b ^ (-((3 + alphaExp ε) / 2)) := Real.rpow_pos_of_pos hb _
  rw [pointSource, abs_mul, abs_of_pos h3, mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left ?_ hA0)) h3.le
  nlinarith [norm_nonneg (B.pos x)]

/-- **Part (ii).** -/
private theorem size_bound (H : IsSystem B ε c β C' a b C₀ p ρ κ q qb Gb m cv G Q) (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) (hC₀ : 0 ≤ C₀) (hC' : 0 < C') (hc : 0 < c) (hc1 : c ≤ 1) (hβ : β = alphaExp ε + 1 / 100) (ha : 0 < a) (hab : a ≤ b)
    {E : (X → ℝ) → Space → ℝ} {D ϱ : ℝ} (hE : IsExt B.pos E D ϱ) (hD : 0 ≤ D) (hϱ : ϱ ≤ 6 * a) {Cn : ℕ → ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {M : Ω → ℝ → X → ℝ} (hM : B.IsNoise a b M P)
    {r : ℝ} (hr : r ∈ Icc a b) (hN : ∀ b', NoiseBound B.pos E ε b Cn M P r b') {f : Space → ℝ} (hf : IsC2Source f) {U : Ω → ℝ → X → ℝ} (hU : ∀ᵐ ω ∂P, B.IsPath a b (M ω) (pointSource ε b B.pos f) (U ω)) :
    ∃ F : Ω → Space → ℝ, (∀ᵐ ω ∂P, IsC2Source (F ω) ∧ U ω r = pointSource ε r B.pos (F ω)) ∧ ∀ (n : ℕ) (a₀ b' : Space), 1 ≤ n →
      HasAmplitudeMoment P (fun ω => c2Amplitude (F ω) b') n (sizeConst (D * (63 * (C' + 1) / c)) (D * (448 * C' / c) + 1) Cn n * (1 + (r / b) ^ pathExponent ε * c2Amplitude f a₀ * (1 + ‖(r / b) • b' - a₀‖)) ^ n) := by
  have hP : IsProbabilityMeasure P := hM.gaussian.gaussian.isProbabilityMeasure
  have hr0 : 0 < r := ha.trans_le hr.1
  have hb0 : 0 < b := hr0.trans_le hr.2
  have hrs : 0 < r ^ ((3 + alphaExp ε) / 2) := Real.rpow_pos_of_pos hr0 _
  choose T hTm hTp hT using hN
  have hfin (b' : Space) : ∀ᵐ ω ∂P, T b' ω ≠ ⊤ := by
    have h1 := ae_lt_top ((hTm b').pow_const 4) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hTp b' 4 le_rfl))
    exact h1.mono fun ω h h2 => by simp [h2] at h
  have hMe : ∀ᵐ ω ∂P, ContDiff ℝ 2 (E (M ω r)) := by
    filter_upwards [hM.tame] with ω hω
    obtain ⟨n, h1, -, -⟩ := hω
    have e : M ω r = fun x => n r (B.pos x) := funext (h1 r hr).2
    rw [e]
    exact hE.contDiff _ (h1 r hr).1
  let F₀ : Ω → Space → ℝ := fun ω z => r ^ ((3 + alphaExp ε) / 2) * E (U ω r) (r • z)
  have hjets (a₀ b' : Space) : ∀ᵐ ω ∂P, ContDiff ℝ 2 (F₀ ω) ∧ T b' ω ≠ ⊤ ∧ ∀ k ≤ 2, ∀ z, ENNReal.ofReal ‖iteratedFDeriv ℝ k (F₀ ω) z‖ ≤
      (ENNReal.ofReal (D * (63 * (C' + 1) / c) * ((r / b) ^ pathExponent ε * c2Amplitude f a₀ * (1 + ‖(r / b) • b' - a₀‖))) + ENNReal.ofReal (D * (448 * C' / c) + 1) * T b' ω) * ENNReal.ofReal (1 + ‖z - b'‖) := by
    filter_upwards [hT b', hfin b', hMe, hU] with ω h1 h2 h3 h4
    have h5 := H.path_jets hε hC₀ hC' hc hc1 hβ ha hE hD hϱ hf h4 hr h3 h2 h1.1 h1.2 a₀
    exact ⟨h5.1, h2, h5.2⟩
  have hsrc : ∀ᵐ ω ∂P, IsC2Source (F₀ ω) := by
    filter_upwards [hjets 0 0] with ω h
    exact isC2Source_of_jet h.1 (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.mul_ne_top ENNReal.ofReal_ne_top h.2.1⟩) h.2.2
  -- the measurability
  have hgr := grows_pointSource (B := B) (ε := ε) hf hb0
  have hUm (x : X) : AEMeasurable (fun ω => U ω r x) P := by
    obtain ⟨K, hK⟩ := H.data.exists_isMajorant κ
    refine aemeasurable_solution hK (H.data.isLipschitz_drift κ) hab (m := fun ω v x => pointSource ε b B.pos f x + M ω v x) (fun v hv x => (hM.gaussian.gaussian.aemeasurable (⟨v, hv⟩, x)).const_add _) ?_ ?_ hr x
    · filter_upwards [hM.tame] with ω hω
      exact (Regular.const hgr a b).add (regular_of_isTame hω)
    · filter_upwards [hU] with ω hω
      refine ⟨⟨hω.growth, hω.continuousOn⟩, fun v hv x => ?_⟩
      rw [hω.eq v hv x, add_right_comm]
      congr 1
      exact intervalIntegral.integral_congr fun u _ => H.drift u (U ω u) x
  obtain ⟨F, hF1, hF2, hF3⟩ := exists_version hsrc fun z => (hE.meas P (fun ω => U ω r) hUm (r • z)).const_mul _
  refine ⟨F, hF2.mono fun ω hω => ⟨hF1 ω, ?_⟩, fun n a₀ b' _ => ?_⟩
  · funext x
    rw [hω]
    simp only [F₀, pointSource]
    rw [smul_inv_smul₀ hr0.ne', hE.site, ← mul_assoc, ← Real.rpow_add hr0, neg_add_cancel, Real.rpow_zero, one_mul]
  · have hy : 0 ≤ (r / b) ^ pathExponent ε * c2Amplitude f a₀ * (1 + ‖(r / b) • b' - a₀‖) := by
      have := c2Amplitude_nonneg f a₀
      positivity
    have hA₁ : 0 ≤ D * (63 * (C' + 1) / c) := by positivity
    have hA₂ : 0 ≤ D * (448 * C' / c) + 1 := by positivity
    refine ObsSize.hasAmplitudeMoment_of_lintegral (hF3 b') (fun ω => c2Amplitude_nonneg _ _) (A := fun ω => ENNReal.ofReal (c2Amplitude (F ω) b')) (fun ω => le_rfl) ?_ (lintegral_size_le hA₁ hA₂ hy (hTm b') (hTp b') ?_ n)
    · unfold sizeConst
      positivity
    · filter_upwards [hF2, hjets a₀ b'] with ω h1 h2
      rw [h1]
      exact c2Amplitude_le h2.2.2

/-- **Both parts, for one system.** -/
theorem IsSystem.backwardPathBounds (H : IsSystem B ε c β C' a b C₀ p ρ κ q qb Gb m cv G Q) (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) (hC₀ : 0 ≤ C₀) (hC' : 0 < C') (hc : 0 < c) (hc1 : c ≤ 1) (hβ : β = alphaExp ε + 1 / 100) (ha : 0 < a) (hab : a ≤ b)
    {E : (X → ℝ) → Space → ℝ} {D ϱ : ℝ} (hE : IsExt B.pos E D ϱ) (hD : 0 ≤ D) (hϱ : ϱ ≤ 6 * a) {Cn : ℕ → ℝ} {ψ : Space → ℝ} {Pψ : ℝ} (hψ : IsLocProfile ψ Pψ)
    (hN : ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (M : Ω → ℝ → X → ℝ), B.IsNoise a b M P → ∀ r ∈ Icc a b, ∀ b', NoiseBound B.pos E ε b Cn M P r b') :
    BackwardPathBounds B ε c (4 * ((C' + 9) * Real.exp c * Real.exp c) * Pψ) (sizeConst (D * (63 * (C' + 1) / c)) (D * (448 * C' / c) + 1) Cn) a b := by
  refine ⟨fun M _ h _ U hU a₀ t ht V hV r hr => ?_, fun Ω _ P M hM f hf U hU r hr => size_bound H hε hC₀ hC' hc hc1 hβ ha hab hE hD hϱ hM hr (hN Ω P M hM r hr) hf hU⟩
  have hr0 : 0 < r := ha.trans_le hr.1
  have hb0 : 0 < b := hr0.trans_le hr.2
  obtain ⟨g, hg1, hg2, hg3⟩ := H.exists_tangent hε hC₀ hC' hc hβ ha ⟨hU.growth, hU.continuousOn⟩ ht hV hr
  obtain ⟨u, hu1, hu2, hu3⟩ := exists_unitTests B.pos hψ ε (r := r) hc.le (by positivity : 0 < (C' + 9) * Real.exp c) (div_pos hr0 hb0).le ((div_le_one hb0).2 hr.2) (Real.rpow_pos_of_pos (div_pos hr0 hb0) (pathExponent ε)) hg1 hg3
  exact ⟨u, hu1, hu2, fun x => by rw [hg2]; exact hu3 x⟩

end System

end Phi44Eps.Proofs.BackPath
