module

public import Phi44Eps.Statements.S1314.ResponseSources
public import Phi44Eps.Proofs.S1314.Sources.Damped
public import Phi44Eps.Proofs.S1314.Sources.Rates
public import Phi44Eps.Proofs.S1314.Sources.Wave
import Phi44Eps.Proofs.S1314.ResponseCoefficient.Symbol
import Phi44Eps.Proofs.S1314.Sources.Insertion
import Phi44Eps.Proofs.S1314.Sources.MassResponse
import Phi44Eps.Proofs.S1314.Sources.WaveFlow
import Phi44Eps.Proofs.S1314.Sources.ZeroNorm
import Phi44Eps.Proofs.S6.Cube.Compare
import Phi44Eps.Proofs.S6.Cube.Tails
import Phi44Eps.Proofs.S8.Mass.Kernels
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Lemma 14.3 at zero source

Paper `paper/phi44eps.tex`, lines 5207–5245. `U_R = T_R/θ_{r,R} - ϑ_R F_{r,R}` (`diffJet`). The function `ϑ_R` satisfies (e.therm.vartheta), `R ∂_R ϑ_R = Ũ_R(0)/(2 χ_R)` (`hasDerivAt_memTheta`, `exists_rate_bound`). The transform of the second derivative of `U_R` at zero source
vanishes at `p = 0`, so it contracts (`exists_zero_contraction`), e.therm.second.
-/

public section

open Finset MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.SourceFlow

open Transfer

/-- `ϑ_R = θ_R[T_R]/θ_{r,R}`. -/
@[expose] noncomputable def memTheta (ε : ℝ) (g : ℝ≥0∞) (lam r : ℝ) (T : ℝ → SourceJet) (R : ℝ) : ℝ := jetResponse ε g lam R (T R) / response ε g lam R r

/-- `U_R = T_R/θ_{r,R} - ϑ_R F_{r,R}`. -/
@[expose] noncomputable def diffJet (ε : ℝ) (g : ℝ≥0∞) (lam r : ℝ) (T : ℝ → SourceJet) (R : ℝ) : SourceJet := fun l h q => T R l h q / response ε g lam R r - memTheta ε g lam r T R * responseJet ε g lam R r l h q

/-- `R ∂_R ϑ_R`. -/
@[expose] noncomputable def memRate (ε : ℝ) (g : ℝ≥0∞) (lam r : ℝ) (T : ℝ → SourceJet) (R : ℝ) : ℝ := wave (row (jetTrace (flowKernel ε R) (diffJet ε g lam r T R))) 0 / (2 * cutChi ε g lam R)

/-- The situation of Lemma 14.3, with the bounds of Lemma 14.2. -/
structure MemoryData (η c₀ C₀ CF C : ℝ) (Cl cl : ℕ → ℝ) (ε : ℝ) (g : ℝ≥0∞) (lam r R₁ : ℝ) (T : ℝ → SourceJet) : Prop where
  range : ε ∈ Set.Icc (0 : ℝ) (1 / 5)
  two_le : 2 ≤ r
  law : LawBounds ε g lam C Cl cl (Set.Ico r R₁)
  rates : ∀ R ∈ Set.Ico r R₁, RateData η c₀ C₀ ε g lam r R
  sol : IsSourceSolution ε g lam T r R₁
  resp : ∀ R ∈ Set.Ico r R₁, ∀ j, 1 ≤ j → j ≤ 4 → jetNorm ε R (responseJet ε g lam R r) j ≤ ENNReal.ofReal CF
  resp' : ∀ R ∈ Set.Ico r R₁, ∀ j, 3 ≤ j → j ≤ 4 → jetNorm ε R (responseJet ε g lam R r) j ≤ ENNReal.ofReal (CF * runningCoupling ε g lam R)

variable {η c₀ C₀ CF C : ℝ} {Cl cl : ℕ → ℝ} {ε : ℝ} {g : ℝ≥0∞} {lam r R₁ R : ℝ} {T : ℝ → SourceJet}

/-! ### The transforms -/

theorem diffJet_eq (ε : ℝ) (g : ℝ≥0∞) (lam r : ℝ) (T : ℝ → SourceJet) (R : ℝ) :
    diffJet ε g lam r T R = fun l h q => (response ε g lam R r)⁻¹ * (T R l h q - memTheta ε g lam r T R * insertionJet ε g lam R r l h q) := by
  funext l h q
  rw [diffJet, responseJet]
  ring

theorem responseJet_eq (ε : ℝ) (g : ℝ≥0∞) (lam R r : ℝ) : responseJet ε g lam R r = fun l h q => (response ε g lam R r)⁻¹ * insertionJet ε g lam R r l h q := by
  funext l h q
  rw [responseJet, inv_mul_eq_div]

private theorem wave_combo {a b : Site → ℝ} (ha : Summable a) (hb : Summable b) (x y : ℝ) (p : Space) : wave (fun z => x * (a z - y * b z)) p = x * (wave a p - y * wave b p) := by
  refine Eq.trans (tsum_congr fun z => ?_) (((hasSum_wave ha p).sub ((hasSum_wave hb p).mul_left y)).mul_left x).tsum_eq
  ring

private theorem wave_zero (b : Site → ℝ) : wave b 0 = ∑' x, b x := tsum_congr fun x => by simp [momentumDot]

theorem finite_dirs' (x : Site) (i : Fin 2) : ((![Pi.single 0 1, Pi.single x 1] : Fin 2 → Field) i).support.Finite := by
  fin_cases i <;> exact finite_single' _

namespace MemoryData

variable (H : MemoryData η c₀ C₀ CF C Cl cl ε g lam r R₁ T)
include H

theorem one_le : 1 ≤ r := by linarith [H.two_le]

theorem ins : IsSourceSolution ε g lam (fun R => insertionJet ε g lam R r) r R₁ := isSourceSolution_insertion H.range H.one_le H.law

variable (hR : R ∈ Set.Ico r R₁)
include hR

theorem pos : 0 < R := (one_pos.trans_le H.one_le).trans_le hR.1

/-- `∑_x ∂²E_{R,0}[𝓑_r](0,x) = θ_{r,R} χ_R`. -/
theorem wave_insertion : wave (row (insertionJet ε g lam R r)) 0 = response ε g lam R r * cutChi ε g lam R := by
  have h1 := jetResponse_insertionJet (H.rates R hR).param (one_pos.trans_le H.one_le) (H.pos hR) (H.rates R hR).chi
  rw [jetResponse, inv_mul_eq_iff_eq_mul₀ (H.rates R hR).chi_pos.ne'] at h1
  rw [wave_zero, mul_comm, ← h1]
  rfl

theorem memTheta_eq : memTheta ε g lam r T R = wave (row (T R)) 0 / wave (row (insertionJet ε g lam R r)) 0 := by
  rw [H.wave_insertion hR, memTheta, jetResponse, wave_zero, mul_comm (response ε g lam R r), ← div_div, inv_mul_eq_div]
  rfl

theorem summable_T : Summable (row (T R)) ∧ Summable (row (jetTrace (flowKernel ε R) (T R))) := summable_row H.range H.one_le H.law H.sol hR

theorem summable_I : Summable (row (insertionJet ε g lam R r)) ∧ Summable (row (jetTrace (flowKernel ε R) (insertionJet ε g lam R r))) := summable_row H.range H.one_le H.law H.ins hR

omit H hR in
theorem row_diffJet : row (diffJet ε g lam r T R) = fun x => (response ε g lam R r)⁻¹ * (row (T R) x - memTheta ε g lam r T R * row (insertionJet ε g lam R r) x) := by
  rw [diffJet_eq]
  rfl

theorem row_trace_diffJet : row (jetTrace (flowKernel ε R) (diffJet ε g lam r T R)) =
    fun x => (response ε g lam R r)⁻¹ * (row (jetTrace (flowKernel ε R) (T R)) x - memTheta ε g lam r T R * row (jetTrace (flowKernel ε R) (insertionJet ε g lam R r)) x) := by
  funext x
  have h1 := (summable_of_solution H.range H.one_le H.law H.sol hR one_le_two isSource_zero (finite_dirs' x)).1
  have h2 := (summable_of_solution H.range H.one_le H.law H.ins hR one_le_two isSource_zero (finite_dirs' x)).1
  rw [diffJet_eq]
  refine Eq.trans (tsum_congr fun y => ?_) (((h1.hasSum.sub (h2.hasSum.mul_left (memTheta ε g lam r T R))).mul_left (response ε g lam R r)⁻¹).tsum_eq)
  simp only [traceTerm]
  ring

theorem summable_U : Summable (row (diffJet ε g lam r T R)) ∧ Summable (row (jetTrace (flowKernel ε R) (diffJet ε g lam r T R))) := by
  rw [row_diffJet, H.row_trace_diffJet hR]
  exact ⟨((H.summable_T hR).1.sub ((H.summable_I hR).1.mul_left _)).mul_left _, ((H.summable_T hR).2.sub ((H.summable_I hR).2.mul_left _)).mul_left _⟩

theorem wave_diffJet (p : Space) : wave (row (diffJet ε g lam r T R)) p = (response ε g lam R r)⁻¹ * (wave (row (T R)) p - memTheta ε g lam r T R * wave (row (insertionJet ε g lam R r)) p) := by
  rw [row_diffJet]
  exact wave_combo (H.summable_T hR).1 (H.summable_I hR).1 _ _ p

theorem wave_trace_diffJet (p : Space) : wave (row (jetTrace (flowKernel ε R) (diffJet ε g lam r T R))) p =
    (response ε g lam R r)⁻¹ * (wave (row (jetTrace (flowKernel ε R) (T R))) p - memTheta ε g lam r T R * wave (row (jetTrace (flowKernel ε R) (insertionJet ε g lam R r))) p) := by
  rw [H.row_trace_diffJet hR]
  exact wave_combo (H.summable_T hR).2 (H.summable_I hR).2 _ _ p

theorem jet_diff : IsSourceJet (diffJet ε g lam r T R) := by
  rw [diffJet_eq]
  exact isSourceJet_combo (H.sol.jet R hR) (H.ins.jet R hR) _ _

theorem invariant_diff : IsInvariantJet (diffJet ε g lam r T R) := by
  rw [diffJet_eq]
  intro a l hl h hh q hq
  dsimp only
  rw [H.sol.invariant R hR a l hl h hh q hq]
  exact congrArg (fun t => (response ε g lam R r)⁻¹ * (T R l h q - memTheta ε g lam r T R * t)) (H.ins.invariant R hR a l hl h hh q hq)

theorem even_diff : IsEvenJet (diffJet ε g lam r T R) := by
  rw [diffJet_eq]
  intro l hl h hh q hq
  have h1 := H.ins.even R hR l hl h hh q hq
  dsimp only at h1 ⊢
  rw [H.sol.even R hR l hl h hh q hq, h1]
  ring

theorem finite_diff {n : ℕ} (hn : 1 ≤ n) : jetNorm ε R (diffJet ε g lam r T R) n < ⊤ := by
  obtain ⟨M, hM, h1⟩ := H.sol.norm_bdd n hn R hR.2
  obtain ⟨M', hM', h2⟩ := H.ins.norm_bdd n hn R hR.2
  rw [diffJet_eq]
  refine (jetNorm_combo_le (H.one_le.trans hR.1) (H.sol.jet R hR) hn _ _).trans_lt ?_
  have h1 := (h1 R ⟨hR.1, le_rfl⟩).trans_lt hM
  have h2 := (h2 R ⟨hR.1, le_rfl⟩).trans_lt hM'
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.2 ⟨h1, ENNReal.mul_lt_top ENNReal.ofReal_lt_top h2⟩)

/-- The transform of `G_R`. -/
theorem wave_logZ : wave (row (logZJet ε g lam R)) 0 = cutChi ε g lam R ∧ ∀ p, |wave (row (logZJet ε g lam R)) p| ≤ cutChi ε g lam R := by
  have hR0 := H.pos hR
  have hχ := (H.rates R hR).chi
  have e : row (logZJet ε g lam R) = twoPoint (cutLaw ε g lam R 0) := funext fun x => logJet_two H.range H.law.param hR0 hχ x
  have h1 := CubeSet.hasSum_twoPoint H.range H.law.param hR0 hχ
  rw [e]
  refine ⟨(wave_zero _).trans h1.tsum_eq, fun p => ?_⟩
  refine tsum_of_norm_bounded (f := fun x => twoPoint (cutLaw ε g lam R 0) x * Real.cos (momentumDot p x)) h1 fun x => ?_
  have h2 := CubeSet.twoPoint_cutLaw_nonneg H.range H.law.param hR0 x
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h2]
  exact mul_le_of_le_one_right h2 (Real.abs_cos_le_one _)

end MemoryData

/-! ### The equations -/

theorem drift_coeff_le {ε R χ w : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hR : 0 < R) (hw : |w| ≤ χ) (p : Space) : 2 * (kernelWave ε R p * w) - 2 * (kernelWave ε R 0 * χ) ≤ 0 := by
  have hd : 0 ≤ alphaExp ε * cutMass ε R := mul_nonneg (by unfold alphaExp; linarith [hε.1]) (InsertionMass.cutMass_nonneg hε hR)
  have h0 : ResponseWave.symbol R 0 = 1 := by simp [ResponseWave.symbol, lapSymbol]
  have h1 := (ResponseWave.symbol_pos R p).le
  have h2 := ResponseWave.symbol_le_one R p
  have h3 : ResponseWave.symbol R p * w ≤ 1 * χ := by
    calc _ ≤ ResponseWave.symbol R p * χ := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hw) h1
      _ ≤ _ := mul_le_mul_of_nonneg_right h2 ((abs_nonneg _).trans hw)
  have h4 := mul_le_mul_of_nonneg_left h3 hd
  rw [kernelWave, kernelWave, h0]
  linarith

namespace MemoryData

variable (H : MemoryData η c₀ C₀ CF C Cl cl ε g lam r R₁ T)
include H

theorem wave_insertion_pos (hR : R ∈ Set.Ico r R₁) : 0 < wave (row (insertionJet ε g lam R r)) 0 := by
  rw [H.wave_insertion hR]
  exact mul_pos (H.rates R hR).response_pos (H.rates R hR).chi_pos

theorem continuousOn_memTheta : ContinuousOn (memTheta ε g lam r T) (Set.Ico r R₁) := by
  refine ContinuousOn.congr (f := fun R => wave (row (T R)) 0 / wave (row (insertionJet ε g lam R r)) 0) ?_ fun R hR => H.memTheta_eq hR
  exact (continuousOn_wave H.range H.one_le H.law H.sol 0).div (continuousOn_wave H.range H.one_le H.law H.ins 0) fun R hR => (H.wave_insertion_pos hR).ne'

private theorem eventually_theta (hR : R ∈ Set.Ioo r R₁) : ∀ᶠ S in 𝓝 R, memTheta ε g lam r T S = wave (row (T S)) 0 / wave (row (insertionJet ε g lam S r)) 0 := by
  filter_upwards [isOpen_Ioo.mem_nhds hR] with S hS using H.memTheta_eq (Set.Ioo_subset_Ico_self hS)

private theorem rate_eq (hR : R ∈ Set.Ico r R₁) (x : ℝ) : x / (2 * wave (row (insertionJet ε g lam R r)) 0) = (response ε g lam R r)⁻¹ * x / (2 * cutChi ε g lam R) := by
  have h1 := (H.rates R hR).response_pos.ne'
  have h2 := (H.rates R hR).chi_pos.ne'
  rw [H.wave_insertion hR]
  field_simp

/-- (e.therm.vartheta). -/
theorem hasDerivAt_memTheta (hR : R ∈ Set.Ioo r R₁) : HasDerivAt (memTheta ε g lam r T) (R⁻¹ * memRate ε g lam r T R) R := by
  have hR' := Set.Ioo_subset_Ico_self hR
  refine ((hasDerivAt_quotient (H.wave_insertion_pos hR').ne' (hasDerivAt_wave H.range H.one_le H.law H.sol hR 0) (hasDerivAt_wave H.range H.one_le H.law H.ins hR 0) (hasDerivAt_wave H.range H.one_le H.law H.sol hR 0) (hasDerivAt_wave H.range H.one_le H.law H.ins hR 0)).1.congr_of_eventuallyEq (H.eventually_theta hR)).congr_deriv ?_
  rw [← H.memTheta_eq hR', H.rate_eq hR', ← H.wave_trace_diffJet hR', memRate]

/-- `Û_R(p)/χ_R` as a quotient. -/
theorem wave_div (hR : R ∈ Set.Ico r R₁) (p : Space) :
    wave (row (diffJet ε g lam r T R)) p = cutChi ε g lam R * ((wave (row (T R)) p - wave (row (T R)) 0 / wave (row (insertionJet ε g lam R r)) 0 * wave (row (insertionJet ε g lam R r)) p) / wave (row (insertionJet ε g lam R r)) 0) := by
  have h1 := (H.rates R hR).response_pos.ne'
  have h2 := (H.rates R hR).chi_pos.ne'
  rw [H.wave_diffJet hR, ← H.memTheta_eq hR, H.wave_insertion hR]
  field_simp

theorem wave_diffJet_zero (hR : R ∈ Set.Ico r R₁) : wave (row (diffJet ε g lam r T R)) 0 = 0 := by
  rw [H.wave_div hR, div_mul_cancel₀ _ (H.wave_insertion_pos hR).ne', sub_self, zero_div, mul_zero]

/-- The equation for `Û_R(p)/χ_R`. -/
theorem hasDerivAt_wave_div (hR : R ∈ Set.Ioo r R₁) (p : Space) :
    HasDerivAt (fun S => wave (row (diffJet ε g lam r T S)) p / cutChi ε g lam S)
      (R⁻¹ * ((2 * (kernelWave ε R p * wave (row (logZJet ε g lam R)) p) - 2 * (kernelWave ε R 0 * cutChi ε g lam R) - wave (row (jetTrace (flowKernel ε R) (responseJet ε g lam R r))) 0 / (2 * cutChi ε g lam R)) *
        (wave (row (diffJet ε g lam r T R)) p / cutChi ε g lam R) +
        ((wave (row (jetTrace (flowKernel ε R) (diffJet ε g lam r T R))) p - wave (row (jetTrace (flowKernel ε R) (diffJet ε g lam r T R))) 0) / (2 * cutChi ε g lam R) -
          memRate ε g lam r T R * ((wave (row (responseJet ε g lam R r)) p - wave (row (responseJet ε g lam R r)) 0) / cutChi ε g lam R)))) R := by
  have hR' := Set.Ioo_subset_Ico_self hR
  have hχ := (H.rates R hR').chi_pos
  have hθ := (H.rates R hR').response_pos
  have hev : (fun S => wave (row (diffJet ε g lam r T S)) p / cutChi ε g lam S) =ᶠ[𝓝 R]
      fun S => (wave (row (T S)) p - wave (row (T S)) 0 / wave (row (insertionJet ε g lam S r)) 0 * wave (row (insertionJet ε g lam S r)) p) / wave (row (insertionJet ε g lam S r)) 0 := by
    filter_upwards [isOpen_Ioo.mem_nhds hR] with S hS
    have hS' := Set.Ioo_subset_Ico_self hS
    rw [H.wave_div hS', mul_div_cancel_left₀ _ (H.rates S hS').chi_pos.ne']
  refine ((hasDerivAt_quotient (H.wave_insertion_pos hR').ne' (hasDerivAt_wave H.range H.one_le H.law H.sol hR p) (hasDerivAt_wave H.range H.one_le H.law H.ins hR p) (hasDerivAt_wave H.range H.one_le H.law H.sol hR 0) (hasDerivAt_wave H.range H.one_le H.law H.ins hR 0)).2.congr_of_eventuallyEq hev).congr_deriv ?_
  have e1 (p : Space) : wave (row (responseJet ε g lam R r)) p = (response ε g lam R r)⁻¹ * wave (row (insertionJet ε g lam R r)) p := by
    rw [responseJet_eq]
    refine Eq.trans (tsum_congr fun z => ?_) ((hasSum_wave (H.summable_I hR').1 p).mul_left _).tsum_eq
    exact mul_assoc _ _ _
  have e2 : wave (row (jetTrace (flowKernel ε R) (responseJet ε g lam R r))) 0 = (response ε g lam R r)⁻¹ * wave (row (jetTrace (flowKernel ε R) (insertionJet ε g lam R r))) 0 := by
    have e3 (x : Site) : row (jetTrace (flowKernel ε R) (responseJet ε g lam R r)) x = (response ε g lam R r)⁻¹ * row (jetTrace (flowKernel ε R) (insertionJet ε g lam R r)) x := by
      rw [responseJet_eq, row, row, jetTrace, jetTrace, ← tsum_mul_left]
      exact tsum_congr fun y => mul_left_comm _ _ _
    refine Eq.trans (tsum_congr fun z => ?_) ((hasSum_wave (H.summable_I hR').2 0).mul_left _).tsum_eq
    rw [e3]
    exact mul_assoc _ _ _
  rw [e1, e1, e2, (H.wave_logZ hR').1, H.wave_div hR', mul_div_cancel_left₀ _ hχ.ne', memRate, H.wave_trace_diffJet hR', H.wave_trace_diffJet hR', ← H.memTheta_eq hR', H.wave_insertion hR']
  field_simp

end MemoryData

end Phi44Eps.Proofs.SourceFlow
