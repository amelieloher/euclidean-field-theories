module

public import Phi44Eps.Proofs.S9.Transfer.PathBuild
import Phi44Eps.Proofs.S9.BackwardPath.Noise

/-!
# Every backward path is a path with the properties of the transfer formula

A path and its derivatives for a noise `M`, given almost surely, agree almost surely with the ones for the version of the noise (`exists_paths`). The bound of the noise is the one of the proof of Lemma 9.11 (`exists_noise_le_one`, `exists_noise_le_two`).
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.Transfer

open PathPosed

/-- The noise is dominated by one random variable with all moments. -/
@[expose] def NoiseDominated {X : Type} (B : BackwardSystem X) (a b : ℝ) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (M : Ω → ℝ → X → ℝ) : Prop :=
  ∃ (T : Ω → ℝ≥0∞) (C : ℕ → ℝ) (D : ℝ), Measurable T ∧ (∀ p, 4 ≤ p → ∫⁻ ω, T ω ^ p ∂P ≤ ENNReal.ofReal (C p)) ∧ 0 ≤ D ∧ ∀ᵐ ω ∂P, ∀ r ∈ Icc a b, ∀ x, ENNReal.ofReal |M ω r x| ≤ T ω * ENNReal.ofReal (D * (1 + ‖B.pos x‖))

private theorem noiseDominated_of_bound {X : Type} {B : BackwardSystem X} {a b : ℝ} (ha : 0 < a) {ε : ℝ} (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {M : Ω → ℝ → X → ℝ} {E : (X → ℝ) → Space → ℝ} {C : ℕ → ℝ}
    (h : BackPath.NoiseBound B.pos E ε b C M P a 0) : NoiseDominated B a b P M := by
  obtain ⟨T, hT, hTp, hb⟩ := h
  have hp : 0 ≤ (3 + alphaExp ε) / 2 - 1 / 100 := by unfold alphaExp; linarith [hε.1]
  refine ⟨T, C, 16 * a ^ (-(1 / 100) : ℝ) * (a ^ (-((3 + alphaExp ε) / 2 - 1 / 100)) * (1 + 1 / a)), hT, hTp, by positivity, hb.mono fun ω hω r hr x => (hω.1 r hr x).trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _)⟩
  have hr0 := ha.trans_le hr.1
  have h1 : r ^ (-((3 + alphaExp ε) / 2 - 1 / 100)) ≤ a ^ (-((3 + alphaExp ε) / 2 - 1 / 100)) := Real.rpow_le_rpow_of_nonpos ha hr.1 (by linarith)
  have h2 : 1 + ‖B.pos x - a • (0 : Space)‖ / r ≤ (1 + 1 / a) * (1 + ‖B.pos x‖) := by
    rw [smul_zero, sub_zero]
    have h3 : ‖B.pos x‖ / r ≤ 1 / a * ‖B.pos x‖ := by
      rw [div_eq_inv_mul, one_div]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ ha hr.1) (norm_nonneg _)
    have h4 : 0 ≤ 1 / a := by positivity
    nlinarith [norm_nonneg (B.pos x)]
  have h5 : 0 ≤ 1 + ‖B.pos x - a • (0 : Space)‖ / r := by positivity
  calc _ ≤ 16 * a ^ (-(1 / 100) : ℝ) * (a ^ (-((3 + alphaExp ε) / 2 - 1 / 100)) * ((1 + 1 / a) * (1 + ‖B.pos x‖))) := by gcongr
    _ = _ := by ring

theorem noiseDominated_one {ε : ℝ} (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) {g : ℝ≥0∞} {lam : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {M : Ω → ℝ → Field} (hM : (latticeBackwardSystem ε g lam).IsNoise a b M P) :
    NoiseDominated (latticeBackwardSystem ε g lam) a b P M := by
  obtain ⟨C, hC⟩ := BackPath.exists_noise
  exact noiseDominated_of_bound (one_pos.trans_le ha) hε ((hC hε (one_pos.trans_le ha)).2 ha g lam hM a ⟨le_rfl, hab⟩ 0)

theorem noiseDominated_two {ε : ℝ} (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {N : Fin 2 → ℝ} {g : Fin 2 → ℝ≥0∞} {lam : Fin 2 → ℝ} {O : Fin 2 → Space ≃ₗᵢ[ℝ] Space} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {M : Ω → ℝ → Space → ℝ} (hM : (twoLawBackwardSystem ε N g lam O).IsNoise a b M P) : NoiseDominated (twoLawBackwardSystem ε N g lam O) a b P M := by
  obtain ⟨C, hC⟩ := BackPath.exists_noise
  exact noiseDominated_of_bound (B := twoLawBackwardSystem ε N g lam O) ha hε ((hC hε ha).1 N g lam O hM a ⟨le_rfl, hab⟩ 0)

variable {X I : Type} [Fintype I] {B : BackwardSystem X} {a b : ℝ} {D : LawData X I}

private theorem isPath_congr {M M' U : ℝ → X → ℝ} {h : X → ℝ} (hM : ∀ r ∈ Icc a b, ∀ x, M' r x = M r x) (hU : B.IsPath a b M h U) : B.IsPath a b M' h U :=
  ⟨hU.growth, hU.continuousOn, fun r hr x => by rw [hU.eq r hr x, hM r hr x]⟩

private theorem isTangent_congr {U U' V : ℝ → X → ℝ} {q : X → ℝ} (hU : ∀ r ∈ Icc a b, U r = U' r) (hV : B.IsTangent a b U q V) : B.IsTangent a b U' q V := by
  refine ⟨hV.growth, hV.continuousOn, fun r hr x => ?_⟩
  rw [hV.eq r hr x]
  congr 1
  refine intervalIntegral.integral_congr fun u hu => ?_
  rw [uIcc_of_le hr.2] at hu
  rw [hU u ⟨hr.1.trans hu.1, hu.2⟩]

theorem IsLawSystem.exists_paths [Nonempty X] (H : IsLawSystem B a b D) {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {M : Ω → ℝ → X → ℝ} (hN : B.IsNoise a b M P) (hND : NoiseDominated B a b P M) {l : ℕ} {h : X → ℝ}
    (hh : Grows (posWeight B) h) {q : Fin l → X → ℝ} (hq : ∀ n, ∃ S : ℝ, 0 ≤ S ∧ ∀ j x, |q j x| ≤ S * decayWeight B n x) {U : Ω → ℝ → X → ℝ} (hU : ∀ᵐ ω ∂P, B.IsPath a b (M ω) h (U ω)) {V : Fin l → Ω → ℝ → X → ℝ}
    (hV : ∀ j, ∀ᵐ ω ∂P, B.IsTangent a b (U ω) (q j) (V j ω)) :
    ∃ (𝓕 : Filtration ℝ m) (M' U' : Ω → ℝ → X → ℝ) (V' : Fin l → Ω → ℝ → X → ℝ), (∀ᵐ ω ∂P, ∀ r ∈ Icc a b, U ω r = U' ω r ∧ ∀ j, V j ω r = V' j ω r) ∧
      ∀ i, ∃ A : ℝ → Ω → ℝ, TransferPath P a b (D.Q i) (PathPosed.lawSource D.ρ D.κ i h) (fun j => PathPosed.lawSource D.ρ D.κ i (q j)) 𝓕 (fun r ω => PathPosed.lawSource D.ρ D.κ i (M' ω r)) (fun r ω => PathPosed.lawSource D.ρ D.κ i (U' ω r))
        (fun r ω => PathPosed.lawSource D.ρ D.κ i (B.drift (clampLength a b r) (U' ω (clampLength a b r)))) (fun j r ω => PathPosed.lawSource D.ρ D.κ i (V' j ω r))
        (fun j r ω => PathPosed.lawSource D.ρ D.κ i (B.response (clampLength a b r) (U' ω (clampLength a b r)) (V' j ω (clampLength a b r)))) A := by
  obtain ⟨T, C, K, hT, hTp, hK, hb⟩ := hND
  obtain ⟨M', A, hM⟩ := exists_version H.le hN hT hTp hK hb
  have hq' (j : Fin l) : Grows (posWeight B) (q j) := by
    obtain ⟨S, -, hS⟩ := hq 0
    exact grows_of_decay (n := 0) ⟨S, hS j⟩
  obtain ⟨U', V', hP⟩ := H.exists_process hM hh hq'
  refine ⟨noiseFiltration hM, M', U', V', ?_, fun i => ?_⟩
  · filter_upwards [hM.ae_eq, hU, ae_all_iff.2 hV] with ω h1 h2 h3
    have h4 := hP.unique ω _ (isPath_congr h1 h2)
    exact fun r hr => ⟨h4 r hr, fun j => hP.unique_tangent j ω _ (isTangent_congr h4 (h3 j)) r hr⟩
  · obtain ⟨E, hE⟩ := H.exists_transferPath hN hM hh hq hP i
    exact ⟨_, hE⟩

end Phi44Eps.Proofs.Transfer
