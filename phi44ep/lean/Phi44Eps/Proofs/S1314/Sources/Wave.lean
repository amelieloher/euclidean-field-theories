module

public import Phi44Eps.Proofs.S1314.ResponseCoefficient.Symbol
public import Phi44Eps.Proofs.S1314.Sources.Row
public import Phi44Eps.Proofs.S9.Transfer.LogZControl
import Phi44Eps.Proofs.S1314.Sources.Damped
import Phi44Eps.Proofs.S1314.Sources.Insertion
import Phi44Eps.Proofs.S1314.Sources.Response
import Phi44Eps.Proofs.S7.Running.Sums
import Phi44Eps.Proofs.S9.Transfer.ValueBound
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The Fourier transform of the second derivative at zero source

Paper `paper/phi44eps.tex`, lines 5209–5225. For a solution `T_R` of (e.therm.linear) with finite norms the transform `T̂_R(p) = ∑_x ∂²T_R(0)[δ_0,δ_x] cos(p·x)` is continuous on `[r,R₁)` and satisfies
`R ∂_R T̂_R(p) = 2 Q̂_R(p) Ŵ_R(p) T̂_R(p) + ½ τ̂_R(p)` for `R > r`, where `Ŵ_R` is the transform of the two-point function and `τ_R(x) = ∑_{y,z} Q_R(y-z) ∂⁴T_R(0)[δ_0,δ_x,δ_y,δ_z]` (`hasDerivAt_wave`).
-/

public section

open Finset MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.SourceFlow

open Transfer PathPosed

/-- `∑_x b(x) cos(p·x)`. -/
@[expose] noncomputable def wave (b : Site → ℝ) (p : Space) : ℝ := ∑' x, b x * Real.cos (momentumDot p x)

theorem summable_decay4 : Summable decay4 := summable_weight

theorem summable_of_decay {b : Site → ℝ} {C : ℝ} (h : ∀ x, |b x| ≤ C * decay4 x) : Summable b := Summable.of_norm_bounded (summable_decay4.mul_left C) h

theorem hasSum_wave {b : Site → ℝ} (hb : Summable b) (p : Space) : HasSum (fun x => b x * Real.cos (momentumDot p x)) (wave b p) := (ResponseWave.summable_wave hb id p).hasSum

variable {ε : ℝ} {g : ℝ≥0∞} {lam r R₁ : ℝ}

/-- The transform of the kernel `Q_R`. -/
@[expose] noncomputable def kernelWave (ε R : ℝ) (p : Space) : ℝ := alphaExp ε * cutMass ε R * ResponseWave.symbol R p

theorem hasSum_kernelWave (ε R : ℝ) (p : Space) : HasSum (fun z => flowKernel ε R z * Real.cos (momentumDot p z)) (kernelWave ε R p) :=
  ((ResponseWave.hasSum_symbol R p).mul_left (alphaExp ε * cutMass ε R)).congr_fun fun z => by rw [flowKernel, mul_assoc]

/-! ### Bounds that are uniform on compact intervals -/

theorem abs_row_le {T : SourceJet} {p : ℕ} {C : ℝ} (hT : JetBound T 2 4 p C) (x : Site) : |row T x| ≤ C * decay4 x := by
  have h1 := hT.bound 1 le_rfl 0 (fun y => by simpa using (siteWeight_pos y).le) ![0, x] 0
  have h2 := inv_diam_le_decay4 ![0, x] 1 0
  have e : siteWeight 0 = 1 := by simp [siteWeight, siteNorm_eq]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero] at h1 h2
  simp only [e, one_pow, one_mul, mul_one] at h1
  rw [row, deltas_two]
  exact h1.trans (mul_le_mul_of_nonneg_left h2 hT.nonneg)

private theorem abs_drift_le {W T : SourceJet} {Q : Site → ℝ} {κ CW C : ℝ} (hW : ∀ m, m ≤ 2 → JetBound W (m + 1) 128 1 CW) (hT : ∀ m, m ≤ 2 → JetBound T (m + 1) 9 120 C) (hQ : ∀ y, |Q y| ≤ κ * (siteWeight y ^ 129)⁻¹) (x : Site) :
    (∀ I : Finset (Fin 2), Summable (driftTerm Q W T I 0 (deltas ![0, x]))) ∧ |row (jetDrift Q W T) x| ≤ 4 * (κ * CW * C * (2 * (weightSum * weightSum))) * decay4 x := by
  have h0 : GrowsBy 1 (0 : Field) := fun y => by simpa using (siteWeight_pos y).le
  have hC := (hT 0 (by norm_num)).nonneg
  have hCW := (hW 0 (by norm_num)).nonneg
  have hκ : 0 ≤ κ := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hQ 0)) (inv_pos.2 (pow_pos (siteWeight_pos _) _))
  have e : siteWeight 0 = 1 := by simp [siteWeight, siteNorm_eq]
  have h1 (I : Finset (Fin 2)) (y : Site × Site) := drift_term_le (N := 4) hW hT (by norm_num) (by norm_num) hQ le_rfl h0 I ![0, x] 0 y
  have h2 := inv_diam_le_decay4 ![0, x] 1 0
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero, e, one_pow, one_mul, mul_one] at h1 h2
  have hs (I : Finset (Fin 2)) := (hasSum_drift 0 (κ * CW * C * ((1 + siteDiam ![0, x]) ^ 4)⁻¹))
  simp only [sub_zero] at hs
  refine ⟨fun I => Summable.of_norm_bounded (hs I).summable fun y => (Real.norm_eq_abs _).trans_le (h1 I y), ?_⟩
  rw [row, deltas_two, jetDrift_eq]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h3 (I : Finset (Fin 2)) : |∑' y, driftTerm Q W T I 0 (deltas ![0, x]) y| ≤ κ * CW * C * (2 * (weightSum * weightSum)) * decay4 x := by
    refine (tsum_of_norm_bounded (f := driftTerm Q W T I 0 (deltas ![0, x])) (hs I) fun y => h1 I y).trans ?_
    have hw := weightSum_nonneg
    calc _ = κ * CW * C * (2 * (weightSum * weightSum)) * ((1 + siteDiam ![0, x]) ^ 4)⁻¹ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
  refine (sum_le_sum fun I _ => h3 I).trans_eq ?_
  rw [sum_const, show (univ : Finset (Finset (Fin 2))).card = 4 from rfl, nsmul_eq_mul]
  push_cast
  ring

/-- The bounds of a solution on `[r,b]`. -/
theorem exists_row_bounds (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hr : 1 ≤ r) {C : ℝ} {Cl cl : ℕ → ℝ} (H : LawBounds ε g lam C Cl cl (Set.Ico r R₁)) {T : ℝ → SourceJet} (hT : IsSourceSolution ε g lam T r R₁) {b : ℝ} (hb : b < R₁) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ R ∈ Set.Icc r b, ∀ x, |row (T R) x| ≤ D * decay4 x ∧ |row (jetTrace (flowKernel ε R) (T R)) x| ≤ D * decay4 x ∧
      (∀ I : Finset (Fin 2), Summable (driftTerm (flowKernel ε R) (logZJet ε g lam R) (T R) I 0 (deltas ![0, x]))) ∧ |row (jetDrift (flowKernel ε R) (logZJet ε g lam R) (T R)) x| ≤ D * decay4 x := by
  by_cases hrb : r ≤ b
  swap
  · exact ⟨0, le_rfl, fun R hR => absurd (hR.1.trans hR.2) hrb⟩
  have hb1 := hr.trans hrb
  have mem {R : ℝ} (hR : R ∈ Set.Icc r b) : R ∈ Set.Ico r R₁ := ⟨hR.1, hR.2.trans_lt hb⟩
  have key {n N : ℕ} (hn : 1 ≤ n) (hN : N + 40 * n ≤ 400) : ∃ C : ℝ, ∀ R ∈ Set.Icc r b, JetBound (T R) n N (40 * n) C := by
    obtain ⟨M, hM, h1⟩ := hT.norm_bdd n hn b hb
    obtain ⟨C, h2⟩ := exists_jetBound hε hb1 hn hN M.toReal
    exact ⟨C, fun R hR => h2 R ⟨hr.trans hR.1, hR.2⟩ (T R) (fun h hh => (hT.jet R (mem hR)).linear n hn h hh) ((h1 R hR).trans_eq (ENNReal.ofReal_toReal hM.ne).symm)⟩
  obtain ⟨C₂, h2⟩ := key (n := 2) (N := 4) (by norm_num) (by norm_num)
  obtain ⟨C₄, h4⟩ := key (n := 4) (N := 12) (by norm_num) (by norm_num)
  obtain ⟨C₁, h1⟩ := JetBound.common (n := 2) (N := 9) (p := 120) (D := Set.Icc r b) (T := T) fun m hm => by
    obtain ⟨C, h⟩ := key (n := m + 1) (N := 9) (by omega) (by omega)
    exact ⟨C, fun R hR => (h R hR).mono le_rfl (by omega) le_rfl⟩
  have hμ := lawFam_below hε hr H hb
  obtain ⟨CW, hW⟩ := JetBound.common (n := 2) (N := 128) (p := 1) (D := Set.Icc r b) (T := logZJet ε g lam) fun m hm => hμ.rapid (m + 1) (by omega) 128
  obtain ⟨κ, hκ, hQ⟩ := fastFam_flowKernel ε one_pos hb1 129
  obtain ⟨κ', hκ', hQ'⟩ := fastFam_flowKernel ε one_pos hb1 0
  have hrr : r ∈ Set.Icc r b := ⟨le_rfl, hrb⟩
  have hw := weightSum_nonneg
  have n2 := (h2 r hrr).nonneg
  have n4 := (h4 r hrr).nonneg
  have n1 := (h1 0 (by norm_num) r hrr).nonneg
  have nW := (hW 0 (by norm_num) r hrr).nonneg
  refine ⟨C₂ + κ' * C₄ * (weightSum * weightSum) + 4 * (κ * CW * C₁ * (2 * (weightSum * weightSum))), by positivity, fun R hR x => ?_⟩
  have hR1 : R ∈ Set.Icc 1 b := ⟨hr.trans hR.1, hR.2⟩
  have hd := decay4_nonneg x
  obtain ⟨d1, d2⟩ := abs_drift_le (fun m hm => hW m hm R hR) (fun m hm => h1 m hm R hR) (hQ R hR1) x
  have ht := abs_row_le (T := jetTrace (flowKernel ε R) (T R)) (jetBound_wTrace (N := 4) (n := 2) (h4 R hR) (K := fun p => flowKernel ε R (p.1 - p.2)) (κ := κ') fun p => by simpa using hQ' R hR1 (p.1 - p.2)) x
  refine ⟨(abs_row_le (h2 R hR) x).trans ?_, ht.trans ?_, d1, d2.trans ?_⟩ <;> refine mul_le_mul_of_nonneg_right ?_ hd
  · linarith [show 0 ≤ κ' * C₄ * (weightSum * weightSum) by positivity, show 0 ≤ 4 * (κ * CW * C₁ * (2 * (weightSum * weightSum))) by positivity]
  · linarith [show 0 ≤ 4 * (κ * CW * C₁ * (2 * (weightSum * weightSum))) by positivity]
  · linarith [show 0 ≤ κ' * C₄ * (weightSum * weightSum) by positivity]

/-! ### The equation -/

private theorem finite_dirs (x : Site) (i : Fin 2) : ((![Pi.single 0 1, Pi.single x 1] : Fin 2 → Field) i).support.Finite := by
  fin_cases i <;> exact finite_support_single _

variable (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hr : 1 ≤ r) {C : ℝ} {Cl cl : ℕ → ℝ} (H : LawBounds ε g lam C Cl cl (Set.Ico r R₁)) {T : ℝ → SourceJet} (hT : IsSourceSolution ε g lam T r R₁)
include hε hr H hT

theorem summable_row {R : ℝ} (hR : R ∈ Set.Ico r R₁) : Summable (row (T R)) ∧ Summable (row (jetTrace (flowKernel ε R) (T R))) := by
  obtain ⟨D, -, h⟩ := exists_row_bounds hε hr H hT hR.2
  exact ⟨summable_of_decay fun x => (h R ⟨hR.1, le_rfl⟩ x).1, summable_of_decay fun x => (h R ⟨hR.1, le_rfl⟩ x).2.1⟩

theorem continuousOn_wave (p : Space) : ContinuousOn (fun R => wave (row (T R)) p) (Set.Ico r R₁) := by
  refine continuousOn_below fun b hb => ?_
  obtain ⟨D, -, h⟩ := exists_row_bounds hε hr H hT hb
  refine continuousOn_tsum (u := fun x => D * decay4 x) (fun x => ?_) (summable_decay4.mul_left D) fun x R hR => ?_
  · exact ((hT.continuous 2 one_le_two 0 ⟨0, fun y => by simp⟩ _ (finite_dirs x)).mono fun R hR => ⟨hR.1, hR.2.trans_lt hb⟩).mul continuousOn_const
  · rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)).trans (h R hR x).1

/-- **The equation of the transform.** -/
theorem hasDerivAt_wave {R : ℝ} (hR : R ∈ Set.Ioo r R₁) (p : Space) :
    HasDerivAt (fun S => wave (row (T S)) p)
      (R⁻¹ * (wave (row (jetTrace (flowKernel ε R) (T R))) p / 2 + 2 * (kernelWave ε R p * wave (row (logZJet ε g lam R)) p) * wave (row (T R)) p)) R := by
  have hr0 := one_pos.trans_le hr
  have hR0 := hr0.trans hR.1
  obtain ⟨b, hb1, hb2⟩ := exists_between hR.2
  obtain ⟨D, hD, h⟩ := exists_row_bounds hε hr H hT hb2
  have hI {S : ℝ} (hS : S ∈ Set.Ioo r b) : S ∈ Set.Icc r b := Set.Ioo_subset_Icc_self hS
  have hRb : R ∈ Set.Ioo r b := ⟨hR.1, hb1⟩
  have hR' : R ∈ Set.Ico r R₁ := ⟨hR.1.le, hR.2⟩
  let F' (S : ℝ) (x : Site) : ℝ := S⁻¹ * (row (jetTrace (flowKernel ε S) (T S)) x / 2 + row (jetDrift (flowKernel ε S) (logZJet ε g lam S) (T S)) x)
  have h1 : HasDerivAt (fun S => wave (row (T S)) p) (∑' x, F' R x * Real.cos (momentumDot p x)) R := by
    refine hasDerivAt_tsum_of_isPreconnected (g := fun x S => row (T S) x * Real.cos (momentumDot p x)) (g' := fun x S => F' S x * Real.cos (momentumDot p x)) (u := fun x => 2 * D * decay4 x) (summable_decay4.mul_left _) isOpen_Ioo isPreconnected_Ioo
      (fun x S hS => ?_) (fun x S hS => ?_) hRb (hasSum_wave (summable_row hε hr H hT hR').1 p).summable hRb
    · exact (hT.solves S ⟨hS.1, hS.2.trans hb2⟩ 2 one_le_two 0 ⟨0, fun y => by simp⟩ _ (finite_dirs x)).mul_const _
    · obtain ⟨-, a1, -, a2⟩ := h S (hI hS) x
      have hS1 : 1 ≤ S := hr.trans hS.1.le
      have hS2 : S⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hS1
      have hd := decay4_nonneg x
      rw [norm_mul]
      refine (mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)).trans ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 (one_pos.trans_le hS1))]
      refine (mul_le_of_le_one_left (abs_nonneg _) hS2).trans ((abs_add_le _ _).trans ?_)
      rw [abs_div, abs_two]
      linarith [mul_nonneg hD hd]
  refine h1.congr_deriv ?_
  have hχ := H.chi R hR'
  have hb3 := h R (hI hRb)
  have hWj := (lawFam_below hε hr H hb2).jet R (hI hRb)
  change IsSourceJet (logZJet ε g lam R) at hWj
  have hWi := isInvariantJet_logJet hε H.param hR0 hχ
  have hWe := isEvenJet_logJet hε H.param hR0 hχ hWj
  obtain ⟨CW, hCW⟩ := (lawFam_below hε hr H hb2).rapid 2 one_le_two 4
  have hWs : Summable (row (logZJet ε g lam R)) := summable_of_decay fun x => abs_row_le (hCW R (hI hRb)) x
  have hTs := summable_row hε hr H hT hR'
  have hQs : Summable (flowKernel ε R) := by
    have := (hasSum_kernelWave ε R 0).summable
    simpa [momentumDot] using this
  have h2 := hasSum_drift_wave hQs (fun z => by rw [flowKernel, flowKernel, FlowRunning.smoothingKernel_neg]) (hasSum_kernelWave ε R p) hWs (row_neg hWj hWi) (hasSum_wave hWs p) hTs.1 (row_neg (hT.jet R hR') (hT.invariant R hR')) (hasSum_wave hTs.1 p)
    (D := row (jetDrift (flowKernel ε R) (logZJet ε g lam R) (T R))) fun x => jetDrift_two hWj hWi hWe (hT.jet R hR') (hT.invariant R hR') (hT.even R hR') x (hb3 x).2.2.1
  have h3 := (((hasSum_wave hTs.2 p).div_const 2).add h2).mul_left R⁻¹
  rw [← h3.tsum_eq]
  refine tsum_congr fun x => ?_
  simp only [F']
  ring

end Phi44Eps.Proofs.SourceFlow
