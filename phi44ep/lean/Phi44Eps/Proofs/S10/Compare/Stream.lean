module

public import Phi44Eps.Proofs.S10.Compare.Duo
public import Phi44Eps.Proofs.S10.Compare.Jumps
public import Phi44Eps.Proofs.S10.Compare.Profile
import Mathlib.MeasureTheory.VectorMeasure.Integral
import Phi44Eps.Proofs.S10.Calculus.Signed
import Phi44Eps.Proofs.S10.Compare.Along
import Phi44Eps.Proofs.S10.Compare.Errors
import Phi44Eps.Proofs.S10.Compare.Evolve
import Phi44Eps.Proofs.S10.Compare.Lattice
import Phi44Eps.Proofs.S10.Compare.Laws
import Phi44Eps.Proofs.S10.Compare.Motion
import Phi44Eps.Proofs.S10.Compare.Ones
import Phi44Eps.Proofs.S10.Compare.Rotate
import Phi44Eps.Proofs.S10.LateLaw.Bounds
import Phi44Eps.Proofs.S10.LatticeOperations.Integrals
import Phi44Eps.Proofs.S7.Bounds.Operations
import Phi44Eps.Proofs.S7.Bounds.PairMoments
import Phi44Eps.Proofs.S7.Bounds.Profile
import Phi44Eps.Proofs.S7.Bounds.ProfileSums
import Phi44Eps.Proofs.S7.Bounds.Quartic
import Phi44Eps.Proofs.S7.Norms.Majorants
import Phi44Eps.Proofs.S7.Running.Proof
import Phi44Eps.Proofs.S7.Running.Sums

/-!
# The evolution of the differences of two laws

Paper `paper/phi44eps.tex`, lines 3716–3738. The differences of `E₄`, of `E₆` and of `P` for the two laws of `Duo` solve (e.fix.evolution) on the window, with the rates `ε + 4ρ`, `-(6 - 3α - 6ρ)` and `αy`. The gap of
Lemma 10.6 (iii) bounds their weighted norms by the initial values and the forcing.
-/

public section

open Finset MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.Compare

open LatticeOps LateFixed NormFlow KernelNorm Present

variable {C : ℝ≥0∞}

/-! ### One law at one length -/

private theorem siteLaw_norm {R : ℝ} {q : Site → ℝ} : displacementNormOne (siteLaw R q) ≤ siteSum R q := by
  rw [displacementNormOne, siteLaw, lintegral_sum_measure]
  refine ENNReal.tsum_le_tsum fun x => ?_
  rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal (le_abs_self _)) le_rfl

private theorem step_of_siteSum {R : ℝ} (hR : 0 < R) {q : Site → ℝ} (h : siteSum R q ≠ ⊤) : StepMoment q := by
  refine (summable_of_ofReal (A := ENNReal.ofReal (1 + R) * siteSum R q) (fun v => mul_nonneg (abs_nonneg _) (add_nonneg zero_le_one (siteNorm_nonneg v)))
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h) ?_).1
  rw [siteSum, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun v => ?_
  rw [mul_left_comm, siteWeight, ENNReal.ofReal_mul (abs_nonneg (q v)), ← ENNReal.ofReal_mul (show 0 ≤ 1 + R by positivity)]
  refine mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal ?_)
  have h0 := siteNorm_nonneg v
  have h1 : 1 ≤ 1 + ‖scaledSite R v‖ := le_add_of_nonneg_right (norm_nonneg _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_self_pow₀ h1 (by norm_num : 400 ≠ 0)) (by positivity))
  rw [norm_scaled hR]
  have h2 : R * (R⁻¹ * siteNorm v) = siteNorm v := mul_inv_cancel_left₀ hR.ne' _
  have h3 : 0 ≤ R⁻¹ * siteNorm v := by positivity
  nlinarith

/-- The law of the jumps as a measure. -/
private theorem law_facts {ε : ℝ} {g : ℝ≥0∞} {lam R : ℝ} (hp : IsFlowParam ε g lam) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤) :
    IsProbabilityMeasure (siteLaw R (jumpWeight ε g lam R)) ∧ signedDiff (siteLaw R (jumpWeight ε g lam R)) 0 = signedConv (lateData ε g lam R).P (lateData ε g lam R).K := by
  have h := (runningEquations ε g lam R hp hR hχ).1
  have hK0 := FlowRunning.smoothingKernel_nonneg R
  have h0 := Present.siteConv_nonneg h.profile.1 hK0
  exact ⟨siteLaw_probability h0 (Present.hasSum_siteConv h.profile.1 hK0 h.profile.2 (Present.hasSum_kernel R)),
    (siteLaw_signed h0).trans (siteMeasure_conv (R := R) h.profile.2.summable.abs (kernel_summable R)).2⟩

/-- What is needed of one law at one length. -/
private structure At1 (C : ℝ≥0∞) (ε : ℝ) (g : ℝ≥0∞) (lam R : ℝ) : Prop where
  param : IsFlowParam ε g lam
  pos : 0 < R
  finite : cutSusceptibility ε g lam R < ⊤
  jump : siteSum R (jumpWeight ε g lam R) ≤ C
  loop_nonneg : 0 ≤ massLoop ε g lam R
  loop_le : massLoop ε g lam R ≤ 1 / 100
  data : ∃ i : LateIndex C, i.data = lateData ε g lam R

private theorem at_of_index (i : LateIndex C) : At1 C i.ε i.g i.lam i.R :=
  ⟨i.param, i.pos, i.finite, i.sizes.jump, (runningEquations _ _ _ _ i.param i.pos i.finite).2.1, i.loop, i, rfl⟩

private theorem at₁ (D : Duo C) {R : ℝ} (hR : R ∈ lengthWindow D.S) : At1 C D.ε D.g₁ D.lam₁ (D.N₁ * R) := by
  obtain ⟨i, h1, h2, h3, h4⟩ := D.late₁ R hR
  have h := at_of_index i
  rwa [h1, h2, h3, h4] at h

private theorem at₂ (D : Duo C) {R : ℝ} (hR : R ∈ lengthWindow D.S) : At1 C D.ε D.g₂ D.lam₂ (D.N₂ * R) := by
  obtain ⟨i, h1, h2, h3, h4⟩ := D.late₂ R hR
  have h := at_of_index i
  rwa [h1, h2, h3, h4] at h

/-! ### The differences -/

/-- A measure that is formed from the data of a law, with its derivative. -/
private structure Part (C : ℝ≥0∞) {m : ℕ} (F Fd : LateData → SignedMeasure (Fin m → Space)) : Prop where
  bdd : BddOne fun i : LateIndex C => F i.data
  bdd' : BddOne fun i : LateIndex C => Fd i.data
  moves : ∀ {ε : ℝ} {g : ℝ≥0∞} {lam R : ℝ}, At1 C ε g lam R → Moves R fun r => F (lateData ε g lam r)
  moves' : ∀ {ε : ℝ} {g : ℝ≥0∞} {lam R : ℝ}, At1 C ε g lam R → Moves R fun r => Fd (lateData ε g lam r)
  flows : ∀ {ε : ℝ} {g : ℝ≥0∞} {lam R : ℝ}, At1 C ε g lam R → FlowsAt R (fun r => F (lateData ε g lam r)) (Fd (lateData ε g lam R))

private theorem continuous_rotate {m : ℕ} (O : Space ≃ₗᵢ[ℝ] Space) : Continuous (rotateConfig (m := m) O) := continuous_pi fun i => O.continuous.comp (continuous_apply i)

/-- The difference of the measure for the two laws. -/
private noncomputable def diff {m : ℕ} (F : LateData → SignedMeasure (Fin m → Space)) (D : Duo C) (r : ℝ) : SignedMeasure (Fin m → Space) := F (D.fst r) - (F (D.pre r)).map (rotateConfig D.O)

private theorem diff_moves {m : ℕ} {F : LateData → SignedMeasure (Fin m → Space)} (h : ∀ {ε : ℝ} {g : ℝ≥0∞} {lam R : ℝ}, At1 C ε g lam R → Moves R fun r => F (lateData ε g lam r)) (D : Duo C) {R : ℝ}
    (hR : R ∈ lengthWindow D.S) : Moves R (diff F D) :=
  (h (at₁ D hR)).scale.sub ((h (at₂ D hR)).scale.map (continuous_rotate D.O) (measurable_rotateConfig D.O))

private theorem diff_bdd {m : ℕ} {F : LateData → SignedMeasure (Fin m → Space)} (h : BddOne fun i : LateIndex C => F i.data) :
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ (D : Duo C), ∀ R ∈ lengthWindow D.S, cOne (F (D.fst R)) ≤ A ∧ cOne (F (D.pre R)) ≤ A ∧ cOne (diff F D R) ≤ A + A := by
  obtain ⟨A, hA, h⟩ := h
  refine ⟨A, hA, fun D R hR => ?_⟩
  obtain ⟨i, hi⟩ := (at₁ D hR).data
  obtain ⟨i', hi'⟩ := (at₂ D hR).data
  have h1 : cOne (F (D.fst R)) ≤ A := by rw [Duo.fst, ← hi]; exact h i
  have h2 : cOne (F (D.pre R)) ≤ A := by rw [Duo.pre, ← hi']; exact h i'
  exact ⟨h1, h2, (cOne_sub_le _ _).trans (add_le_add h1 ((cOne_rotate_le _ _).trans h2))⟩

private theorem rate_facts (D : Duo C) {R : ℝ} (hR : R ∈ lengthWindow D.S) : 0 ≤ alphaExp D.ε * (D.fst R).y ∧ alphaExp D.ε * (D.fst R).y ≤ 7 / 4 := by
  have h := abs_le.1 (D.mass₁ R hR)
  have h0 := D.ε_pos
  have h1 := D.ε_le
  have hy0 : 0 ≤ (D.fst R).y := by change 0 ≤ runningMass D.ε D.g₁ D.lam₁ (D.N₁ * R); linarith
  have hy1 : (D.fst R).y ≤ 21 / 20 := by change runningMass D.ε D.g₁ D.lam₁ (D.N₁ * R) ≤ 21 / 20; linarith
  have ha0 : 0 ≤ alphaExp D.ε := by unfold alphaExp; linarith
  have ha1 : alphaExp D.ε ≤ 31 / 20 := by unfold alphaExp; linarith
  exact ⟨mul_nonneg ha0 hy0, (mul_le_mul ha1 hy1 hy0 (by norm_num)).trans (by norm_num)⟩

private theorem flowing {m : ℕ} {F Fd : LateData → SignedMeasure (Fin m → Space)} (h : Part C F Fd) (Q : Duo C → ℝ → Measure Space) (rate : Duo C → ℝ → ℝ) {b : ℝ} {M : ℝ}
    (hQ : ∀ (D : Duo C), ∀ R ∈ lengthWindow D.S, (IsProbabilityMeasure (Q D R) ∧ displacementNormOne (Q D R) ≤ ENNReal.ofReal M) ∧ Moves R fun r => signedDiff (Q D r) 0)
    (hr : ∀ (D : Duo C), ∀ R ∈ lengthWindow D.S, (rate D R ≤ b ∧ |rate D R| ≤ 2) ∧ ContinuousAt (rate D) R) :
    ∃ A : ℝ, ∀ D : Duo C, IsFlowing M A 2 b D.S (fun r => alphaExp D.ε * (D.fst r).y) (rate D) (Q D) (diff F D) (diff Fd D) := by
  obtain ⟨A, hA, h1⟩ := diff_bdd h.bdd
  obtain ⟨B, hB, h2⟩ := diff_bdd h.bdd'
  refine ⟨(A + A + (B + B)).toReal, fun D => ?_⟩
  have e : ENNReal.ofReal (A + A + (B + B)).toReal = A + A + (B + B) := ENNReal.ofReal_toReal (by finiteness)
  exact
    { jump := fun R hR => ⟨(rate_facts D hR).1, (rate_facts D hR).2.trans (by norm_num)⟩
      rate := fun R hR => (hr D R hR).1
      law := fun R hR => (hQ D R hR).1
      flow := fun R hR => by
        obtain ⟨a1, a2, -⟩ := h1 D R hR
        have f1 := (h.flows (at₁ D hR)).scale D.pos₁
        have f2 := ((h.flows (at₂ D hR)).scale D.pos₂).rotate D.O (ne_top_of_le_ne_top hA a2)
        exact f1.sub f2 (ne_top_of_le_ne_top hA a1) (ne_top_of_le_ne_top hA ((cOne_rotate_le _ _).trans a2))
      norm := fun R hR => by
        rw [e]
        exact ⟨(h1 D R hR).2.2.trans le_self_add, (h2 D R hR).2.2.trans (le_add_of_nonneg_left zero_le)⟩
      jump_cont := fun R hR => by
        obtain ⟨p, q, r, -⟩ := at₁ D hR
        exact continuousAt_const.mul (((y_cont p q r).tendsto.comp (tendsto_scale D.N₁ R)))
      rate_cont := fun R hR => (hr D R hR).2
      law_cont := fun R hR => (hQ D R hR).2.weakAt
      self_cont := fun R hR => (diff_moves h.moves D hR).weakAt
      deriv_cont := fun R hR => (diff_moves h.moves' D hR).weakAt
      conv_cont := fun R hR i => ((diff_moves h.moves D hR).conv ((hQ D R hR).2.edge {i})).weakAt }

/-! ### The jump laws -/

private theorem jumpLaw_facts (hC : C ≠ ⊤) {ε : ℝ} {g : ℝ≥0∞} {lam R : ℝ} (h : At1 C ε g lam R) :
    (IsProbabilityMeasure (siteLaw R (jumpWeight ε g lam R)) ∧ displacementNormOne (siteLaw R (jumpWeight ε g lam R)) ≤ ENNReal.ofReal C.toReal) ∧
      Moves R (fun r => signedDiff (siteLaw r (jumpWeight ε g lam r)) 0) ∧ StepMoment (jumpWeight ε g lam R) := by
  refine ⟨⟨(law_facts h.param h.pos h.finite).1, ?_⟩, ?_, step_of_siteSum h.pos (ne_top_of_le_ne_top hC h.jump)⟩
  · rw [ENNReal.ofReal_toReal hC]
    exact siteLaw_norm.trans h.jump
  · refine (law_moves h.param h.pos h.finite).congr ?_
    filter_upwards [lt_mem_nhds h.pos, eventually_finite h.param h.pos h.finite] with r hr hr'
    exact (law_facts h.param hr hr').2

private theorem first_law (hC : C ≠ ⊤) (D : Duo C) {R : ℝ} (hR : R ∈ lengthWindow D.S) :
    (IsProbabilityMeasure (siteLaw (D.N₁ * R) (jumpWeight D.ε D.g₁ D.lam₁ (D.N₁ * R))) ∧ displacementNormOne (siteLaw (D.N₁ * R) (jumpWeight D.ε D.g₁ D.lam₁ (D.N₁ * R))) ≤ ENNReal.ofReal C.toReal) ∧
      Moves R fun r => signedDiff (siteLaw (D.N₁ * r) (jumpWeight D.ε D.g₁ D.lam₁ (D.N₁ * r))) 0 := by
  obtain ⟨h1, h2, -⟩ := jumpLaw_facts hC (at₁ D hR)
  exact ⟨h1, h2.scale⟩

private theorem rho_scale (D : Duo C) {R : ℝ} (hR : R ∈ lengthWindow D.S) : ContinuousAt (fun r => (D.fst r).rho) R := by
  obtain ⟨p, q, r, -⟩ := at₁ D hR
  exact (rho_cont p q r).tendsto.comp (tendsto_scale D.N₁ R)

private theorem rho_facts (D : Duo C) {R : ℝ} (hR : R ∈ lengthWindow D.S) : 0 ≤ (D.fst R).rho ∧ (D.fst R).rho ≤ 1 / 100 := ⟨(at₁ D hR).loop_nonneg, (at₁ D hR).loop_le⟩

/-! ### The three evolutions -/

theorem mass_remainder {m : ℕ} {δ μ : SignedMeasure (Fin m → Space)} {Q : SignedMeasure Space} (hQ : Q Set.univ = 1) (h1 : δ Set.univ = 0) (h2 : μ Set.univ = 0) (j r : ℝ) : remainder δ μ Q j r Set.univ = 0 := by
  rw [remainder, _root_.sub_apply, _root_.add_apply, _root_.smul_apply, mass_jumps hQ, h1, h2, smul_zero, add_zero, sub_zero]

/-- **The difference of `E₄`.** -/
theorem exists_stream_E4 (hC : C ≠ ⊤) : ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ (D : Duo C) {θ : ℝ} {w : ℝ → ℝ}, IsComparisonWeight θ D.S w → θ ≤ 1 / 100 →
    weightedSup D.S w (fun R => configNorm ((D.fst R).E4 - (D.snd R).E4)) ≤ A * (ENNReal.ofReal (w 1) * configNorm ((D.fst 1).E4 - (D.snd 1).E4) +
      weightedSup D.S w fun r => configNorm (remainder ((D.fst r).E4dot - (D.snd r).E4dot) ((D.fst r).E4 - (D.snd r).E4) (signedConv (D.fst r).P (D.fst r).K) (alphaExp D.ε * (D.fst r).y) (D.ε + 4 * (D.fst r).rho))) := by
  obtain ⟨A, hA, hflow⟩ := exists_flow_bound (m := 4) (by norm_num) C.toReal
  obtain ⟨B, hpair⟩ := Duo.exists_isPair hC
  have hp : Part C (fun L => L.E4) (fun L => L.E4dot) :=
    ⟨LateIndex.E4_bdd hC, LateIndex.E4dot_bdd hC, fun h => E4_moves h.param h.pos h.finite, fun h => E4dot_moves h.param h.pos h.finite, fun h => E4_flows h.param h.pos h.finite (jumpLaw_facts hC h).2.2⟩
  obtain ⟨A', h⟩ := flowing hp (fun D r => siteLaw (D.N₁ * r) (jumpWeight D.ε D.g₁ D.lam₁ (D.N₁ * r))) (fun D r => D.ε + 4 * (D.fst r).rho) (b := 3 / 4) (fun D R hR => first_law hC D hR) fun D R hR => by
    obtain ⟨h1, h2⟩ := rho_facts D hR
    have h3 := D.ε_pos
    have h4 := D.ε_le
    exact ⟨⟨by linarith, by rw [abs_of_nonneg (by linarith)]; linarith⟩, continuousAt_const.add (continuousAt_const.mul (rho_scale D hR))⟩
  refine ⟨A, hA, fun D θ w hw hθ => ?_⟩
  have hl {r : ℝ} (hr : r ∈ lengthWindow D.S) : signedDiff (siteLaw (D.N₁ * r) (jumpWeight D.ε D.g₁ D.lam₁ (D.N₁ * r))) 0 = signedConv (D.fst r).P (D.fst r).K :=
    (law_facts (at₁ D hr).param (at₁ D hr).pos (at₁ D hr).finite).2
  have hz {r : ℝ} (hr : r ∈ lengthWindow D.S) : ((D.fst r).E4 - (D.snd r).E4) Set.univ = 0 ∧ ((D.fst r).E4dot - (D.snd r).E4dot) Set.univ = 0 ∧ signedConv (D.fst r).P (D.fst r).K Set.univ = 1 := by
    have h1 := hpair.fst ⟨D, r, hr⟩
    have h2 := hpair.snd ⟨D, r, hr⟩
    dsimp only at h1 h2
    refine ⟨?_, ?_, ?_⟩
    · rw [_root_.sub_apply, h1.E4_mass, h2.E4_mass, sub_zero]
    · rw [_root_.sub_apply, h1.E4dot_mass, h2.E4dot_mass, sub_zero]
    · rw [mass_conv, h1.P_mass, h1.K_mass, one_mul]
  refine (hflow hw hθ D.one_lt (h D) (Or.inr (Or.inl ⟨le_rfl, (hz (one_mem_lengthWindow D.one_lt)).1, fun r hr => ?_⟩))).trans (mul_le_mul' le_rfl (add_le_add le_rfl (weightedSup_mono fun r hr => ?_)))
  · rw [hl hr]
    exact mass_remainder (hz hr).2.2 (hz hr).2.1 (hz hr).1 _ _
  · rw [hl hr]
    exact le_rfl

/-- **The difference of `E₆`.** -/
theorem exists_stream_E6 (hC : C ≠ ⊤) : ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ (D : Duo C) {θ : ℝ} {w : ℝ → ℝ}, IsComparisonWeight θ D.S w → θ ≤ 1 / 100 →
    weightedSup D.S w (fun R => configNorm ((D.fst R).E6 - (D.snd R).E6)) ≤ A * (ENNReal.ofReal (w 1) * configNorm ((D.fst 1).E6 - (D.snd 1).E6) +
      weightedSup D.S w fun r => configNorm (remainder ((D.fst r).E6dot - (D.snd r).E6dot) ((D.fst r).E6 - (D.snd r).E6) (signedConv (D.fst r).P (D.fst r).K) (alphaExp D.ε * (D.fst r).y)
        (-(6 - 3 * alphaExp D.ε - 6 * (D.fst r).rho)))) := by
  obtain ⟨A, hA, hflow⟩ := exists_flow_bound (m := 6) (by norm_num) C.toReal
  have hp : Part C (fun L => L.E6) (fun L => L.E6dot) :=
    ⟨LateIndex.E6_bdd hC, LateIndex.E6dot_bdd hC, fun h => E6_moves h.param h.pos h.finite, fun h => E6dot_moves h.param h.pos h.finite, fun h => E6_flows h.param h.pos h.finite (jumpLaw_facts hC h).2.2⟩
  obtain ⟨A', h⟩ := flowing hp (fun D r => siteLaw (D.N₁ * r) (jumpWeight D.ε D.g₁ D.lam₁ (D.N₁ * r))) (fun D r => -(6 - 3 * alphaExp D.ε - 6 * (D.fst r).rho)) (b := -(1 / 4)) (fun D R hR => first_law hC D hR)
    fun D R hR => by
      obtain ⟨h1, h2⟩ := rho_facts D hR
      have h3 := D.ε_pos
      have h4 := D.ε_le
      have h5 : alphaExp D.ε = (3 + D.ε) / 2 := by unfold alphaExp; ring
      exact ⟨⟨by linarith, by rw [abs_neg, abs_of_nonneg (by linarith)]; linarith⟩, (continuousAt_const.sub (continuousAt_const.mul (rho_scale D hR))).neg⟩
  refine ⟨A, hA, fun D θ w hw hθ => (hflow hw hθ D.one_lt (h D) (Or.inl le_rfl)).trans (mul_le_mul' le_rfl (add_le_add le_rfl (weightedSup_mono fun r hr => ?_)))⟩
  rw [(law_facts (at₁ D hr).param (at₁ D hr).pos (at₁ D hr).finite).2]
  exact le_rfl

/-! ### The profile -/

private theorem even_swap {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : SignedMeasure X} {n : X → X} {n' : Y → Y} {φ : X → Y} (hn : Measurable n) (hn' : Measurable n') (hφ : Measurable φ)
    (h : ∀ x, φ (n x) = n' (φ x)) (hμ : μ.map n = μ) : (μ.map φ).map n' = μ.map φ := by
  conv_rhs => rw [← hμ]
  refine VectorMeasure.ext fun s hs => ?_
  rw [VectorMeasure.map_apply _ hn' hs, VectorMeasure.map_apply _ hφ (hn' hs), VectorMeasure.map_apply _ hφ hs, VectorMeasure.map_apply _ hn (hφ hs)]
  congr 1
  ext x
  simp only [Set.mem_preimage, h]

private theorem measurable_negConfig : Measurable fun z : Fin 2 → Space => -z := measurable_neg

private theorem even_remainder {δ μ : SignedMeasure (Fin 2 → Space)} {Q : SignedMeasure Space} (hQ : Q.map (fun v => -v) = Q) (h1 : δ.map (fun z => -z) = δ) (h2 : μ.map (fun z => -z) = μ) (j r : ℝ) :
    (remainder δ μ Q j r).map (fun z => -z) = remainder δ μ Q j r := by
  have hn := measurable_negConfig
  have hc (i : Fin 2) : (signedConv μ (Q.map (edgeShift {i}))).map (fun z => -z) = signedConv μ (Q.map (edgeShift {i})) := by
    rw [map_signedConv hn (fun x y => neg_add x y), h2, even_swap measurable_neg hn (measurable_edgeShift _) (fun v => ?_) hQ]
    funext k
    by_cases hk : k ∈ ({i} : Finset (Fin 2)) <;> simp [edgeShift, hk]
  have hj : (jumps Q j μ).map (fun z => -z) = jumps Q j μ := by
    rw [jumps, map_smul_signed _ _ hn, map_sum_signed _ _ hn]
    congr 1
    exact sum_congr rfl fun i _ => by rw [← map_sub_signed _ _ hn, hc, h2]
  rw [remainder, ← map_sub_signed _ _ hn, map_add_signed _ _ hn, map_smul_signed _ _ hn, h1, h2, hj]

private theorem moment_zero {μ : SignedMeasure (Fin 2 → Space)} (h : μ.map (fun z => -z) = μ) (k : Fin 3) : ∫ᵛ z, (z ⟨1, by omega⟩ - z ⟨0, by omega⟩) k ∂•μ = 0 := by
  have h1 := VectorMeasure.integral_map_equiv (μ := μ) (B := ContinuousLinearMap.lsmul ℝ ℝ) (MeasurableEquiv.neg (Fin 2 → Space)) fun z : Fin 2 → Space => (z ⟨1, by omega⟩ - z ⟨0, by omega⟩) k
  have h2 : μ.map (MeasurableEquiv.neg (Fin 2 → Space)) = μ := h
  rw [h2] at h1
  have h3 (z : Fin 2 → Space) : ((MeasurableEquiv.neg (Fin 2 → Space) z) ⟨1, by omega⟩ - (MeasurableEquiv.neg (Fin 2 → Space) z) ⟨0, by omega⟩) k = -((z ⟨1, by omega⟩ - z ⟨0, by omega⟩) k) := by
    simp
    ring
  simp only [h3] at h1
  rw [VectorMeasure.integral_fun_neg] at h1
  linarith

/-- The mean of the two laws of the jumps, as a measure. -/
private noncomputable def meanMeasure (D : Duo C) (r : ℝ) : Measure Space :=
  (2⁻¹ : ℝ≥0∞) • siteLaw (D.N₁ * r) (jumpWeight D.ε D.g₁ D.lam₁ (D.N₁ * r)) + (2⁻¹ : ℝ≥0∞) • (siteLaw (D.N₂ * r) (jumpWeight D.ε D.g₂ D.lam₂ (D.N₂ * r))).map D.O

private theorem half_signed (α β : Measure Space) [IsFiniteMeasure α] [IsFiniteMeasure β] : signedDiff ((2⁻¹ : ℝ≥0∞) • α + (2⁻¹ : ℝ≥0∞) • β) 0 = (1 / 2 : ℝ) • signedDiff α 0 + (1 / 2 : ℝ) • signedDiff β 0 := by
  have h2 : (2⁻¹ : ℝ≥0∞) ≠ ⊤ := ENNReal.inv_ne_top.2 two_ne_zero
  have i1 : IsFiniteMeasure ((2⁻¹ : ℝ≥0∞) • α) := Measure.smul_finite α h2
  have i2 : IsFiniteMeasure ((2⁻¹ : ℝ≥0∞) • β) := Measure.smul_finite β h2
  refine ext_integral fun f hf hB => ?_
  have hi (γ : Measure Space) [IsFiniteMeasure γ] : Integrable f γ := Integrable.of_bound hf.aestronglyMeasurable 1 (Eventually.of_forall hB)
  rw [integral_add_bdd _ _ hf hB, integral_smul_signed, integral_smul_signed, integral_law _ hf hB, integral_law _ hf hB, integral_law _ hf hB, integral_add_measure (hi _) (hi _), integral_smul_measure,
    integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul, smul_eq_mul, one_div]

private theorem map_signed (α : Measure Space) [IsFiniteMeasure α] (O : Space ≃ₗᵢ[ℝ] Space) : signedDiff (α.map O) 0 = (signedDiff α 0).map O := by
  have hO : Measurable (O : Space → Space) := O.continuous.measurable
  refine ext_integral fun f hf hB => ?_
  rw [integral_map_bdd _ hO hf hB, integral_law _ hf hB, integral_law _ (F := fun v => f (O v)) (hf.comp hO) fun _ => hB _, integral_map hO.aemeasurable hf.aestronglyMeasurable]

private theorem mean_facts (hC : C ≠ ⊤) (D : Duo C) {R : ℝ} (hR : R ∈ lengthWindow D.S) :
    ((IsProbabilityMeasure (meanMeasure D R) ∧ displacementNormOne (meanMeasure D R) ≤ ENNReal.ofReal C.toReal) ∧ Moves R fun r => signedDiff (meanMeasure D r) 0) ∧
      signedDiff (meanMeasure D R) 0 = meanLaw (D.fst R) (D.snd R) := by
  have hO : Measurable (D.O : Space → Space) := D.O.continuous.measurable
  have a1 := at₁ D hR
  have a2 := at₂ D hR
  obtain ⟨⟨p1, n1⟩, -⟩ := jumpLaw_facts hC a1
  obtain ⟨⟨p2, n2⟩, -⟩ := jumpLaw_facts hC a2
  have key {r : ℝ} (h1 : 0 < D.N₁ * r ∧ cutSusceptibility D.ε D.g₁ D.lam₁ (D.N₁ * r) < ⊤) (h2 : 0 < D.N₂ * r ∧ cutSusceptibility D.ε D.g₂ D.lam₂ (D.N₂ * r) < ⊤) :
      signedDiff (meanMeasure D r) 0 = meanLaw (D.fst r) (D.snd r) := by
    obtain ⟨q1, e1⟩ := law_facts a1.param h1.1 h1.2
    obtain ⟨q2, e2⟩ := law_facts a2.param h2.1 h2.2
    rw [meanMeasure, half_signed, map_signed, e1, e2, site_conv_rotate]
    rfl
  refine ⟨⟨⟨⟨?_⟩, ?_⟩, ?_⟩, key ⟨a1.pos, a1.finite⟩ ⟨a2.pos, a2.finite⟩⟩
  · rw [meanMeasure, Measure.add_apply, Measure.smul_apply, Measure.smul_apply, Measure.map_apply hO MeasurableSet.univ, Set.preimage_univ, measure_univ, measure_univ, smul_eq_mul, mul_one, ENNReal.inv_two_add_inv_two]
  · have hw : Measurable fun v : Space => ENNReal.ofReal ((1 + ‖v‖) ^ 400) := by fun_prop
    rw [displacementNormOne, meanMeasure, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure, lintegral_map hw hO]
    simp only [LinearIsometryEquiv.norm_map, smul_eq_mul]
    refine (add_le_add (mul_le_mul' le_rfl n1) (mul_le_mul' le_rfl n2)).trans_eq ?_
    rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
  · have hm : Moves R fun r => meanLaw (D.fst r) (D.snd r) := by
      refine (((law_moves a1.param a1.pos a1.finite).scale).smul (φ := fun _ => 1 / 2) continuousAt_const).add (Moves.smul (φ := fun _ => 1 / 2) ?_ continuousAt_const)
      have h1 := (law_moves a2.param a2.pos a2.finite).scale.map D.O.continuous hO
      simp only [site_conv_rotate] at h1
      exact h1
    refine hm.congr ?_
    filter_upwards [(tendsto_scale D.N₁ R).eventually ((lt_mem_nhds a1.pos).and (eventually_finite a1.param a1.pos a1.finite)),
      (tendsto_scale D.N₂ R).eventually ((lt_mem_nhds a2.pos).and (eventually_finite a2.param a2.pos a2.finite))] with r h1 h2
    exact key h1 h2

/-- **The difference of the profiles.** -/
theorem exists_stream_P (hC : C ≠ ⊤) : ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ (D : Duo C) {θ : ℝ} {w : ℝ → ℝ}, IsComparisonWeight θ D.S w → θ ≤ 1 / 100 →
    weightedSup D.S w (fun R => displacementNorm ((D.fst R).P - (D.snd R).P)) ≤ A * (ENNReal.ofReal (w 1) * displacementNorm ((D.fst 1).P - (D.snd 1).P) +
      weightedSup D.S w fun r => configNorm (remainder (((D.fst r).Pdot - (D.snd r).Pdot).map displacementConfig) (((D.fst r).P - (D.snd r).P).map displacementConfig) (meanLaw (D.fst r) (D.snd r))
        (alphaExp D.ε * (D.fst r).y) (alphaExp D.ε * (D.fst r).y))) := by
  obtain ⟨A, hA, hflow⟩ := exists_flow_bound (m := 2) (by norm_num) C.toReal
  obtain ⟨B, hpair⟩ := Duo.exists_isPair hC
  have hd := measurable_displacementConfig
  have hdc : Continuous displacementConfig := continuous_pi fun i => by
    fin_cases i
    exacts [continuous_const, continuous_id]
  have one {η : LateIndex C → SignedMeasure Space} (h : BddLaw η) : BddOne fun i => (η i).map displacementConfig := by
    obtain ⟨A, hA, h⟩ := h
    exact ⟨A, hA, fun i => (cOne_displacement_le _).trans (h i)⟩
  have hp : Part C (fun L => L.P.map displacementConfig) (fun L => L.Pdot.map displacementConfig) :=
    ⟨one (LateIndex.P_bdd hC), one (LateIndex.Pdot_bdd hC), fun h => (P_moves h.param h.pos h.finite).map hdc hd, fun h => (Pdot_moves h.param h.pos h.finite).map hdc hd, fun h => P_flows h.param h.pos h.finite⟩
  obtain ⟨A', h⟩ := flowing hp meanMeasure (fun D r => alphaExp D.ε * (D.fst r).y) (b := 7 / 4) (fun D R hR => (mean_facts hC D hR).1) fun D R hR => by
    obtain ⟨h1, h2⟩ := rate_facts D hR
    obtain ⟨p, q, r, -⟩ := at₁ D hR
    exact ⟨⟨h2, by rw [abs_of_nonneg h1]; linarith⟩, continuousAt_const.mul ((y_cont p q r).tendsto.comp (tendsto_scale D.N₁ R))⟩
  refine ⟨A, hA, fun D θ w hw hθ => ?_⟩
  have e1 : diff (fun L => L.P.map displacementConfig) D = fun r => ((D.fst r).P - (D.snd r).P).map displacementConfig := by
    funext r
    rw [diff, ← displacement_rotate, map_sub_signed _ _ hd]
    rfl
  have e2 : diff (fun L => L.Pdot.map displacementConfig) D = fun r => ((D.fst r).Pdot - (D.snd r).Pdot).map displacementConfig := by
    funext r
    rw [diff, ← displacement_rotate, map_sub_signed _ _ hd]
    rfl
  have hfl := h D
  rw [e1, e2] at hfl
  have hz {r : ℝ} (hr : r ∈ lengthWindow D.S) : (((D.fst r).P - (D.snd r).P).map displacementConfig Set.univ = 0 ∧ ((D.fst r).Pdot - (D.snd r).Pdot).map displacementConfig Set.univ = 0) ∧
      (((D.fst r).P - (D.snd r).P).map displacementConfig).map (fun z => -z) = ((D.fst r).P - (D.snd r).P).map displacementConfig ∧
      (((D.fst r).Pdot - (D.snd r).Pdot).map displacementConfig).map (fun z => -z) = ((D.fst r).Pdot - (D.snd r).Pdot).map displacementConfig := by
    have h1 := hpair.fst ⟨D, r, hr⟩
    have h2 := hpair.snd ⟨D, r, hr⟩
    dsimp only at h1 h2
    have dm {a b s : ℝ≥0∞} {x y z : ℝ} {L : LateData} (h : IsLate a b s x y z L) : L.Pdot Set.univ = 0 ∧ L.Pdot.map (fun v => -v) = L.Pdot := by
      constructor
      · rw [h.Pdot_eq, _root_.add_apply, _root_.smul_apply, _root_.sub_apply, mass_conv, mass_conv, h.P_mass, h.K_mass, h.eta_mass]
        simp
      · rw [h.Pdot_eq, map_add_signed _ _ measurable_neg, map_smul_signed _ _ measurable_neg, ← map_sub_signed _ _ measurable_neg, even_conv (even_conv h.P_even h.K_even) h.P_even, h.P_even, h.eta_even]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · rw [map_univ_signed _ hd, _root_.sub_apply, h1.P_mass, h2.P_mass, sub_self]
    · rw [map_univ_signed _ hd, _root_.sub_apply, (dm h1).1, (dm h2).1, sub_self]
    · exact even_swap measurable_neg measurable_negConfig hd displacement_neg (by rw [← map_sub_signed _ _ measurable_neg, h1.P_even, h2.P_even])
    · exact even_swap measurable_neg measurable_negConfig hd displacement_neg (by rw [← map_sub_signed _ _ measurable_neg, (dm h1).2, (dm h2).2])
  have h1w := one_mem_lengthWindow D.one_lt
  refine (hflow hw hθ D.one_lt hfl (Or.inr (Or.inr ⟨rfl, le_rfl, ⟨(hz h1w).1.1, fun r hr => ?_⟩, fun k => moment_zero (hz h1w).2.1 k, fun r hr k => ?_⟩))).trans
    (mul_le_mul' le_rfl (add_le_add le_rfl (weightedSup_mono fun r hr => ?_)))
  · rw [(mean_facts hC D hr).2]
    exact mass_remainder (hpair.meanLaw_mass ⟨D, r, hr⟩) (hz hr).1.2 (hz hr).1.1 _ _
  · rw [(mean_facts hC D hr).2]
    exact moment_zero (even_remainder (hpair.meanLaw_even ⟨D, r, hr⟩) (hz hr).2.2 (hz hr).2.1 _ _) k
  · rw [(mean_facts hC D hr).2]

end Phi44Eps.Proofs.Compare
