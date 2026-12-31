module

public import Phi44Eps.Proofs.S1314.Sources.Laws
import Phi44Eps.Proofs.S1314.Sources.Norms
import Phi44Eps.Proofs.S1314.Sources.Symmetries
import Phi44Eps.Proofs.S9.LogZ.Flow
import Phi44Eps.Proofs.S9.Transfer.OneLawControl
import Mathlib.Tactic.Linarith

/-!
# The mean of `𝓑_r` is a solution of the linear equation

Paper `paper/phi44eps.tex`, lines 5158–5169. The function `h ↦ E_{R,h}[𝓑_r]` satisfies the hypotheses of Lemma 14.3 (`isSourceSolution_insertion`).
-/

public section

open Finset MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.SourceFlow

open Transfer PathPosed

variable {ε : ℝ} {g : ℝ≥0∞} {lam C : ℝ} {Cl cl : ℕ → ℝ} {r R₁ : ℝ}

theorem linOp_rateKernel (ε R : ℝ) (W T : SourceJet) (n : ℕ) (h : Field) (q : Fin n → Field) : linOp (LogZ.rateKernel ε R) W T n h q = R⁻¹ * (jetTrace (flowKernel ε R) T n h q / 2 + jetDrift (flowKernel ε R) W T n h q) :=
  linOp_const_kernel (flowKernel ε R) W T R⁻¹ n h q

/-- Families with bounds of every power have norms that are bounded on compact intervals. -/
theorem norm_bdd_of_rapid (hε : 0 ≤ ε) (hr : 1 ≤ r) {T : ℝ → SourceJet} {p : ℕ} (hp : p ≤ 40) (hT : ∀ b < R₁, RapidFam (Set.Icc r b) T p) (hl : ∀ R ∈ Set.Ico r R₁, IsSourceJet (T R)) (hi : ∀ R ∈ Set.Ico r R₁, IsInvariantJet (T R)) :
    ∀ l, 1 ≤ l → ∀ R₂ < R₁, ∃ M : ℝ≥0∞, M < ⊤ ∧ ∀ R ∈ Set.Icc r R₂, jetNorm ε R (T R) l ≤ M := fun l hl1 R₂ hR₂ => by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hl1
  by_cases h1 : r ≤ R₂
  · obtain ⟨I, hI, H⟩ := exists_jetNorm_bound k (N := 400 + 4 * k) le_rfl (hp.trans (by omega)) (hr.trans h1)
    obtain ⟨C, hC⟩ := hT R₂ hR₂ (k + 1) hl1 (400 + 4 * k)
    exact ⟨_, ENNReal.ofReal_lt_top, fun R hR => H ε hε R ⟨hr.trans hR.1, hR.2⟩ (T R) C (fun h hh => (hl R ⟨hR.1, hR.2.trans_lt hR₂⟩).linear _ hl1 h hh) (hi R ⟨hR.1, hR.2.trans_lt hR₂⟩) (hC R hR)⟩
  · exact ⟨0, ENNReal.zero_lt_top, fun R hR => absurd (hR.1.trans hR.2) h1⟩

/-- The function `pairJet P μ` is continuous in the length. -/
theorem continuousOn_pairJet {a b : ℝ} {μ : ℝ → Field → Measure Field} (hμ : LawFam (Set.Icc a b) μ) {P : ℝ → Site → ℝ} (hP : FastFam (Set.Icc a b) P) (hPc : ∀ y, ContinuousOn (fun r => P r y) (Set.Icc a b))
    (hW : ∀ m, 1 ≤ m → ∀ h, IsSource h → ∀ q : Fin m → Field, (∀ i, (q i).support.Finite) → ContinuousOn (fun r => logJet (μ r) m h q) (Set.Icc a b)) {n : ℕ} (hn : 1 ≤ n) {h : Field} (hh : IsSource h) {q : Fin n → Field} (hq : ∀ i, (q i).support.Finite) :
    ContinuousOn (fun r => pairJet (P r) (μ r) n h q) (Set.Icc a b) := fun R hR => by
  obtain ⟨A, hA, hg⟩ := exists_growsBy hh
  exact tendsto_pairJet hμ hP (ρ := id) (F := 𝓝[Set.Icc a b] R) eventually_mem_nhdsWithin hA (.of_forall fun _ => hg) (hμ.moments R hR h hh) (fun y => hPc y R hR) (fun m hm q hq => hW m hm h hh q hq R hR) hn hq

theorem continuousOn_logJet (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) {I : Set ℝ} (hI : ∀ R ∈ I, 0 < R ∧ cutSusceptibility ε g lam R < ⊤) {m : ℕ} (hm : 1 ≤ m) {h : Field} (hh : IsSource h) {q : Fin m → Field} (hq : ∀ i, (q i).support.Finite) :
    ContinuousOn (fun r => logJet (cutLaw ε g lam r) m h q) I := fun R hR =>
  (logZFlow ε hε g lam R hgb (hI R hR).1 (hI R hR).2 m hm h hh q hq).2.2.continuousAt.continuousWithinAt

theorem pairJet_zero (μ : Field → Measure Field) (n : ℕ) (h : Field) (q : Fin n → Field) : pairJet (fun _ => 0) μ n h q = 0 := by simp [pairJet, pairTerm]

theorem fastFam_flowKernel_const (ε : ℝ) (hr : 0 < r) (s : Set ℝ) : FastFam s fun _ => flowKernel ε r := fun M => by
  obtain ⟨κ, hκ, h1⟩ := exists_flowKernel_decay ε hr le_rfl M
  exact ⟨κ, hκ, fun _ _ => h1 r ⟨le_rfl, le_rfl⟩⟩

/-- The laws at the lengths in `[r,b]`, `b < R₁`. -/
theorem lawFam_below (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hr : 1 ≤ r) (H : LawBounds ε g lam C Cl cl (Set.Ico r R₁)) {b : ℝ} (hb : b < R₁) : LawFam (Set.Icc r b) (cutLaw ε g lam) :=
  lawFam_length hε (H.subset fun _ hR => ⟨hR.1, hR.2.trans_lt hb⟩) (b := b) fun _ hR => ⟨hr.trans hR.1, hR.2⟩

/-- A function on `[r,R₁)` that is continuous on every compact interval `[r,b]`. -/
theorem continuousOn_below {f : ℝ → ℝ} (h : ∀ b < R₁, ContinuousOn f (Set.Icc r b)) : ContinuousOn f (Set.Ico r R₁) := fun R hR => by
  obtain ⟨b, hb1, hb2⟩ := exists_between hR.2
  refine (h b hb2 R ⟨hR.1, hb1.le⟩).mono_of_mem_nhdsWithin ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hb1)] with t ht ht'
  exact ⟨ht.1, le_of_lt ht'⟩

theorem movesWith_below (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hr : 1 ≤ r) (H : LawBounds ε g lam C Cl cl (Set.Ico r R₁)) {b : ℝ} (hb : b < R₁) : MovesWith (Set.Icc r b) (cutLaw ε g lam) (LogZ.rateKernel ε) :=
  movesWith_length hε (one_pos.trans_le hr) (lawFam_below hε hr H hb) H.param fun R hR => H.chi R ⟨hR.1, hR.2.trans_lt hb⟩

private theorem solves_insertion (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hr : 1 ≤ r) (H : LawBounds ε g lam C Cl cl (Set.Ico r R₁)) : SolvesSourceFlow ε g lam (fun R => insertionJet ε g lam R r) (Set.Ioo r R₁) := fun R hR l hl h hh q hq => by
  obtain ⟨b, hb1, hb2⟩ := exists_between hR.2
  have hr0 : 0 < r := one_pos.trans_le hr
  have h1 := hasDerivAt_pairJet (P := fun _ => flowKernel ε r) (P' := fun _ _ => 0) Set.Ioo_subset_Icc_self (lawFam_below hε hr H hb2) (movesWith_below hε hr H hb2)
    (fastFam_rateKernel ε hr0 (hR.1.le.trans hb1.le)) (fun _ _ => rateKernel_neg ε _) (fastFam_flowKernel_const ε hr0 _) (fun M => ⟨0, le_rfl, fun _ _ _ => by simp⟩) (fun _ _ z => hasDerivAt_const _ _) ⟨hR.1, hb1⟩ hl hh hq
  refine h1.congr_deriv ?_
  rw [pairJet_zero, zero_add, linOp_rateKernel]
  rfl

private theorem continuous_insertion (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hr : 1 ≤ r) (H : LawBounds ε g lam C Cl cl (Set.Ico r R₁)) {l : ℕ} (hl : 1 ≤ l) {h : Field} (hh : IsSource h) {q : Fin l → Field} (hq : ∀ i, (q i).support.Finite) :
    ContinuousOn (fun R => insertionJet ε g lam R r l h q) (Set.Ico r R₁) := by
  have hr0 : 0 < r := one_pos.trans_le hr
  refine continuousOn_below fun b hb => ?_
  exact continuousOn_pairJet (lawFam_below hε hr H hb) (fastFam_flowKernel_const ε hr0 _) (fun _ => continuousOn_const)
    (fun m hm h hh q hq => continuousOn_logJet hε H.param (fun R hR => ⟨hr0.trans_le hR.1, H.chi R ⟨hR.1, hR.2.trans_lt hb⟩⟩) hm hh hq) hl hh hq

/-- **`h ↦ E_{R,h}[𝓑_r]` satisfies the hypotheses of Lemma 14.3.** -/
theorem isSourceSolution_insertion (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hr : 1 ≤ r) (H : LawBounds ε g lam C Cl cl (Set.Ico r R₁)) : IsSourceSolution ε g lam (fun R => insertionJet ε g lam R r) r R₁ := by
  have hr0 : 0 < r := one_pos.trans_le hr
  have hpos (R : ℝ) (hR : R ∈ Set.Ico r R₁) : 0 < R ∧ cutSusceptibility ε g lam R < ⊤ := ⟨hr0.trans_le hR.1, H.chi R hR⟩
  have hjet (R : ℝ) (hR : R ∈ Set.Ico r R₁) : IsSourceJet (insertionJet ε g lam R r) := isSourceJet_pairJet (lawFam_below hε hr H hR.2) (fastFam_flowKernel_const ε hr0 _) (r := R) ⟨hR.1, le_rfl⟩
  have hinv (R : ℝ) (hR : R ∈ Set.Ico r R₁) : IsInvariantJet (insertionJet ε g lam R r) := isInvariantJet_pairJet _ fun a => cutLaw_translate hε H.param (hpos R hR).1 (hpos R hR).2 a
  exact ⟨hjet, fun R hR => isEvenJet_pairJet (lawFam_below hε hr H hR.2) (fastFam_flowKernel_const ε hr0 _) (r := R) ⟨hR.1, le_rfl⟩ (cutLaw_neg hε H.param (hpos R hR).1 (hpos R hR).2), hinv,
    fun R hR => isLocalJet_pairJet (lawFam_below hε hr H hR.2) (fastFam_flowKernel_const ε hr0 _) (r := R) ⟨hR.1, le_rfl⟩, fun l hl h hh q hq => continuous_insertion hε hr H hl hh hq, solves_insertion hε hr H,
    norm_bdd_of_rapid hε.1 hr (p := 2) (by norm_num) (fun b hb => rapid_pairJet (lawFam_below hε hr H hb) (fastFam_flowKernel_const ε hr0 _)) hjet hinv⟩

end Phi44Eps.Proofs.SourceFlow
