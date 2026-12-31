module

public import Phi44Eps.Proofs.S1314.Sources.Insertion
public import Phi44Eps.Proofs.S1314.Sources.MassRep
import Phi44Eps.Proofs.S1314.Sources.EulerFlow
import Phi44Eps.Proofs.S1314.Sources.EulerSource
import Phi44Eps.Proofs.S1314.Sources.MassFormula
import Phi44Eps.Proofs.S1314.Sources.PairSource
import Phi44Eps.Proofs.S1314.Sources.Symmetries
import Phi44Eps.Proofs.S9.LogZ.Kernel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# `∂_λ log Z_R` satisfies the hypotheses of Lemma 14.3

Paper `paper/phi44eps.tex`, lines 5158–5165: "The derivative of `log Z_R` in the bare mass solves the same equation. … So the norms are finite, and bounded for `R` in compact intervals, and the functions are local." By the formula of
`massJet` (`massJet_eq`) this follows from the properties of the means of quadratic forms (`hasDerivAt_pairJet`) and of `⟨h,φ⟩` (`hasDerivAt_eulerJet`). For the Ising model the kernel in the formula depends on `R`, and the additional
terms of the two equations cancel.
-/

public section

open Finset MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.SourceFlow

open Transfer PathPosed

variable {ε : ℝ} {g : ℝ≥0∞} {lam C : ℝ} {Cl cl : ℕ → ℝ} {r R₁ : ℝ}

private theorem tendsto_truncated {ψ : Space → ℝ} (hψ : IsCutoffProfile ψ) (h : Field) (x : Site) : Tendsto (fun L => truncatedSource ψ L h x) atTop (𝓝 (h x)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (max 1 ‖siteToSpace x‖)] with L hL
  have hL0 : 0 < L := one_pos.trans_le ((le_max_left _ _).trans hL)
  rw [truncatedSource, hψ.eq_one, one_mul]
  rw [scaledSite, norm_smul, norm_inv, Real.norm_of_nonneg hL0.le, inv_mul_le_iff₀ hL0, mul_one]
  exact (le_max_right _ _).trans hL

/-- An exponential bound gives bounds of every power. -/
theorem fastFam_of_exp {ι : Type*} {s : Set ι} {P : ι → Site → ℝ} {A : ℝ} (hA : 0 ≤ A) (h : ∀ i ∈ s, ∀ z, |P i z| ≤ A * Real.exp (-(1 * siteNorm z))) : FastFam s P := fun M => by
  refine ⟨A * (M.factorial * Real.exp 1), by positivity, fun i hi z => (h i hi z).trans ?_⟩
  have h1 := siteWeight_pos z
  have h2 := Real.pow_div_factorial_le_exp (siteWeight z) h1.le M
  rw [div_le_iff₀ (by positivity)] at h2
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hA
  rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos h1 M)]
  calc Real.exp (-(1 * siteNorm z)) * siteWeight z ^ M ≤ Real.exp (-(1 * siteNorm z)) * (Real.exp (siteWeight z) * M.factorial) := mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
    _ = _ := by
      rw [← mul_assoc, ← Real.exp_add, siteWeight]
      ring_nf

/-- The kernels in the formula of `massJet`, uniformly in the parameters. -/
theorem fastFam_massKernel {ι : Type*} {s : Set ι} {εs : ι → ℝ} {gs : ι → ℝ≥0∞} {Rs : ι → ℝ} (b : ℝ) (hε : ∀ i ∈ s, εs i ∈ Set.Icc (0 : ℝ) (1 / 5)) (hR : ∀ i ∈ s, Rs i ∈ Set.Icc 1 b) : FastFam s fun i => massKernel (εs i) (gs i) (Rs i) := by
  obtain ⟨C, hC, H⟩ := exists_interaction_le b
  refine fastFam_of_exp (A := C + 1) (by positivity) fun i hi z => ?_
  have he := Real.exp_pos (-(1 * siteNorm z))
  unfold massKernel
  split_ifs with hg
  · refine (H _ (hε i hi) _ (hR i hi) z).trans ?_
    nlinarith
  · by_cases hz : z = 0
    · subst hz
      simp only [Pi.single_eq_same, abs_one, siteNorm_eq]
      simp [hC]
    · rw [Pi.single_eq_of_ne hz, abs_zero]
      positivity

/-- The derivative of the kernel in the length is `R⁻¹ Q_R` for the Ising model and zero for `g < ∞`. -/
private noncomputable def massC (g : ℝ≥0∞) : ℝ := open Classical in if g = ⊤ then 1 else 0

private theorem hasDerivAt_massKernel (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) {R : ℝ} (hR : 0 < R) (z : Site) : HasDerivAt (fun R => massKernel ε g R z) (massC g * LogZ.rateKernel ε R z) R := by
  by_cases hg : g = ⊤
  · simp only [massKernel, massC, hg, ite_true, one_mul]
    exact LogZ.hasDerivAt_interactionKernel hε 0 hR z
  · simp only [massKernel, massC, hg, ite_false, zero_mul]
    exact hasDerivAt_const _ _

private theorem massA_mul_massC (hgb : IsFerroParam g (-lam)) : massA g lam * massC g = 2 * massB g lam := by
  by_cases hg : g = ⊤
  · have := (hgb.2 hg).ne'
    simp only [massA, massB, massC, hg, ite_true]
    field_simp
  · simp only [massA, massB, massC, hg, ite_false, mul_zero]

private theorem pairJet_const_mul (c : ℝ) (P : Site → ℝ) (μ : Field → Measure Field) {n : ℕ} (h : Field) (q : Fin n → Field) : pairJet (fun z => c * P z) μ n h q = c * pairJet P μ n h q := by
  simp only [pairJet, pairTerm, mul_assoc, tsum_mul_left]
  ring

section

variable (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hr : 1 ≤ r) (H : LawBounds ε g lam C Cl cl (Set.Ico r R₁))
include hε hr H

omit H in
private theorem kernel_below {b : ℝ} : FastFam (Set.Icc r b) (massKernel ε g) := fastFam_massKernel (εs := fun _ => ε) (gs := fun _ => g) (Rs := id) b (fun _ _ => hε) fun R (hR : R ∈ Set.Icc r b) => ⟨hr.trans hR.1, hR.2⟩

private theorem rep {R : ℝ} (hR : R ∈ Set.Ico r R₁) {l : ℕ} (hl : 1 ≤ l) {h : Field} (hh : IsSource h) {q : Fin l → Field} (hq : ∀ i, (q i).support.Finite) :
    massJet ε g lam R l h q = massA g lam * pairJet (massKernel ε g R) (cutLaw ε g lam R) l h q + massB g lam * eulerJet (logJet (cutLaw ε g lam R)) l h q := massJet_eq hε H.param (hr.trans hR.1) (H.chi R hR) hh hl hq

private theorem rapid_rep {b : ℝ} (hb : b < R₁) : RapidFam (Set.Icc r b) (massJet ε g lam) 2 := fun n hn N => by
  have hμ := lawFam_below hε hr H hb
  obtain ⟨C', hC'⟩ := (((rapid_pairJet hμ (kernel_below (g := g) hε hr)).const_mul (c := fun _ => massA g lam) fun _ _ => le_rfl).add ((rapid_eulerJet hμ.rapid).const_mul (c := fun _ => massB g lam) fun _ _ => le_rfl)) n hn N
  refine ⟨C', fun R hR => ⟨(hC' R hR).nonneg, fun A hA h hh x i => ?_⟩⟩
  rw [rep hε hr H ⟨hR.1, hR.2.trans_lt hb⟩ hn (isSource_of_growsBy hh) (finite_deltas x)]
  exact (hC' R hR).bound A hA h hh x i

private theorem linear_rep {R : ℝ} (hR : R ∈ Set.Ico r R₁) {l : ℕ} (hl : 1 ≤ l) {h : Field} (hh : IsSource h) : LinearDir fun q : Fin l → Field => massJet ε g lam R l h q := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hl
  have hμ := lawFam_below hε hr H hR.2
  have hR' : R ∈ Set.Icc r R := ⟨hR.1, le_rfl⟩
  have h1 := linear_tsum (fun y => linear_sourceTerm (isLinear_logJet hμ hR' hh (m + 1)) y) fun x => (majorized_sourceTerm hμ.rapid).summable hR' (Nat.le_add_left 1 m) hh x
  have h2 : LinearDir fun q : Fin (m + 1) → Field => eulerJet (logJet (cutLaw ε g lam R)) (m + 1) h q := linearDir_add (linearDir_const_mul (isLinear_logJet hμ hR' hh m) _) h1.2
  exact linearDir_congr (linearDir_add (linearDir_const_mul (linear_pairJet hμ (kernel_below (g := g) hε hr) hR' hl hh) (massA g lam)) (linearDir_const_mul h2 (massB g lam))) fun q hq => rep hε hr H hR hl hh hq

private theorem solves_mass : SolvesSourceFlow ε g lam (massJet ε g lam) (Set.Ioo r R₁) := fun R hR l hl h hh q hq => by
  obtain ⟨b, hb1, hb2⟩ := exists_between hR.2
  have hr0 : 0 < r := one_pos.trans_le hr
  have hRo : R ∈ Set.Ioo r b := ⟨hR.1, hb1⟩
  have hRi : R ∈ Set.Icc r b := ⟨hR.1.le, hb1.le⟩
  have hμ := lawFam_below hε hr H hb2
  have hm := movesWith_below hε hr H hb2
  have hK := fastFam_rateKernel ε hr0 (hR.1.le.trans hb1.le)
  have hP := kernel_below (g := g) hε hr (b := b)
  have hKs : ∀ R ∈ Set.Icc r b, ∀ z, LogZ.rateKernel ε R (-z) = LogZ.rateKernel ε R z := fun _ _ => rateKernel_neg ε _
  have hP' : FastFam (Set.Icc r b) fun R z => massC g * LogZ.rateKernel ε R z := fun M => by
    obtain ⟨κ, hκ, h1⟩ := hK M
    refine ⟨|massC g| * κ, by positivity, fun R hR z => ?_⟩
    rw [abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h1 R hR z) (abs_nonneg _)
  have h1 := hasDerivAt_pairJet Set.Ioo_subset_Icc_self hμ hm hK hKs hP hP' (fun R hR z => hasDerivAt_massKernel hε (hr0.trans hR.1) z) hRo hl hh hq
  have h2 := hasDerivAt_eulerJet Set.Ioo_subset_Icc_self hμ hm hK hKs hRo hl hh hq
  refine (((h1.const_mul (massA g lam)).add (h2.const_mul (massB g lam))).congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [Ioo_mem_nhds hR.1 hR.2] with t ht
    exact rep hε hr H ⟨ht.1.le, ht.2⟩ hl hh hq
  · have e : linOp (LogZ.rateKernel ε R) (logJet (cutLaw ε g lam R)) (massJet ε g lam R) l h q =
        massA g lam * linOp (LogZ.rateKernel ε R) (logJet (cutLaw ε g lam R)) (pairJet (massKernel ε g R) (cutLaw ε g lam R)) l h q +
          massB g lam * linOp (LogZ.rateKernel ε R) (logJet (cutLaw ε g lam R)) (eulerJet (logJet (cutLaw ε g lam R))) l h q := by
      rw [linOp_congr_finite (T' := fun n h q => massA g lam * pairJet (massKernel ε g R) (cutLaw ε g lam R) n h q + massB g lam * eulerJet (logJet (cutLaw ε g lam R)) n h q) _ _
        (fun m hm q hq => rep hε hr H ⟨hR.1.le, hR.2⟩ hm hh hq) hq]
      have hlE (m : ℕ) : IsLinearAt (eulerJet (logJet (cutLaw ε g lam R))) (m + 1) h :=
        linearDir_add (linearDir_const_mul (isLinear_logJet hμ hRi hh m) _) (linear_tsum (fun y => linear_sourceTerm (isLinear_logJet hμ hRi hh (m + 1)) y) fun x => (majorized_sourceTerm hμ.rapid).summable hRi (Nat.le_add_left 1 m) hh x).2
      rw [linOp_add hK hμ.rapid (T := fun R n h q => massA g lam * pairJet (massKernel ε g R) (cutLaw ε g lam R) n h q) (T' := fun R n h q => massB g lam * eulerJet (logJet (cutLaw ε g lam R)) n h q)
        ((rapid_pairJet hμ hP).const_mul (c := fun _ => massA g lam) fun _ _ => le_rfl) ((rapid_eulerJet hμ.rapid).const_mul (c := fun _ => massB g lam) fun _ _ => le_rfl) (isLinear_logJet hμ hRi hh)
        (fun m => linearDir_const_mul (isLinear_pairJet hμ hP hRi hh m) _) (fun m => linearDir_const_mul (hlE m) _) hRi hl hh hq, linOp_const_mul, linOp_const_mul]
    rw [logZJet_eq, ← linOp_rateKernel, e, pairJet_const_mul]
    linear_combination pairJet (LogZ.rateKernel ε R) (cutLaw ε g lam R) l h q * massA_mul_massC H.param

/-- **`∂_λ log Z_R` satisfies the hypotheses of Lemma 14.3.** -/
theorem isSourceSolution_mass : IsSourceSolution ε g lam (massJet ε g lam) r R₁ := by
  have hr0 : 0 < r := one_pos.trans_le hr
  have hpos (R : ℝ) (hR : R ∈ Set.Ico r R₁) : 0 < R ∧ cutSusceptibility ε g lam R < ⊤ := ⟨hr0.trans_le hR.1, H.chi R hR⟩
  have hinv (R : ℝ) (hR : R ∈ Set.Ico r R₁) : IsInvariantJet (massJet ε g lam R) := isInvariantJet_massJet hε H.param (hpos R hR).1 (hpos R hR).2
  have hjet (R : ℝ) (hR : R ∈ Set.Ico r R₁) : IsSourceJet (massJet ε g lam R) := by
    have hμ := lawFam_below hε hr H hR.2
    have hR' : R ∈ Set.Icc r R := ⟨hR.1, le_rfl⟩
    refine ⟨fun l hl h hh q hq σ => massJet_symm hε H.param (hpos R hR).1 (hpos R hR).2 hl hh hq σ, fun l hl h hh => linear_rep hε hr H hR hl hh, fun l hl h hh q hq q' hq' => ?_⟩
    obtain ⟨A, hA, hg⟩ := isSource_add_smul hh hq'
    have h1 := (isSourceJet_pairJet hμ (kernel_below (g := g) hε hr) hR').deriv l hl h hh q hq q' hq'
    have h2 := hasDerivAt_eulerJet_source hμ.rapid (hμ.jet R hR') hR' hl hh hq hq'
    rw [rep hε hr H hR (Nat.le_add_left 1 l) hh (finite_snoc' hq hq')]
    refine ((h1.const_mul (massA g lam)).add (h2.const_mul (massB g lam))).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) one_pos] with t ht
    exact rep hε hr H hR hl (isSource_of_growsBy (hg t ht)) hq
  refine ⟨hjet, fun R hR => isEvenJet_massJet hε H.param (hpos R hR).1 (hpos R hR).2, hinv, fun R hR ψ hψ l hl h hh q hq => ?_, fun l hl h hh q hq => ?_, solves_mass hε hr H,
    norm_bdd_of_rapid hε.1 hr (p := 2) (by norm_num) (fun b hb => rapid_rep hε hr H hb) hjet hinv⟩
  · obtain ⟨A, hA, hg⟩ := exists_growsBy hh
    have hμ := lawFam_below hε hr H hR.2
    have hR' : R ∈ Set.Icc r R := ⟨hR.1, le_rfl⟩
    have h1 := isLocalJet_pairJet hμ (kernel_below (g := g) hε hr) hR' ψ hψ l hl h hh q hq
    have h2 := tendsto_eulerJet hμ.rapid (fun R hR h hh m => isLinear_logJet hμ hR hh m) (F := atTop) (ρ := fun _ : ℝ => R) (.of_forall fun _ => hR') hA (.of_forall fun L => growsBy_truncated hψ hg L) (tendsto_truncated hψ h)
      (fun m hm q hq => hμ.isLocal R hR' ψ hψ m hm h hh q hq) hl hq
    rw [rep hε hr H hR hl hh hq]
    exact ((h1.const_mul (massA g lam)).add (h2.const_mul (massB g lam))).congr fun L => (rep hε hr H hR hl (isSource_of_growsBy (growsBy_truncated hψ hg L)) hq).symm
  · refine continuousOn_below fun b hb => ?_
    obtain ⟨A, hA, hg⟩ := exists_growsBy hh
    have hμ := lawFam_below hε hr H hb
    have hW : ∀ m, 1 ≤ m → ∀ h, IsSource h → ∀ q : Fin m → Field, (∀ i, (q i).support.Finite) → ContinuousOn (fun r => logJet (cutLaw ε g lam r) m h q) (Set.Icc r b) := fun m hm h hh q hq =>
      continuousOn_logJet hε H.param (fun R hR => hpos R ⟨hR.1, hR.2.trans_lt hb⟩) hm hh hq
    have h1 := continuousOn_pairJet hμ (kernel_below (g := g) hε hr) (fun y R hR => (hasDerivAt_massKernel hε (hr0.trans_le hR.1) y).continuousAt.continuousWithinAt) hW hl hh hq
    have h2 : ContinuousOn (fun R => eulerJet (logJet (cutLaw ε g lam R)) l h q) (Set.Icc r b) := fun R hR =>
      tendsto_eulerJet hμ.rapid (fun R hR h hh m => isLinear_logJet hμ hR hh m) (ρ := id) (F := 𝓝[Set.Icc r b] R) eventually_mem_nhdsWithin hA (.of_forall fun _ => hg) (fun _ => tendsto_const_nhds)
        (fun m hm q hq => hW m hm h hh q hq R hR) hl hq
    exact ((h1.const_mul (massA g lam)).add (h2.const_mul (massB g lam))).congr fun R hR => rep hε hr H ⟨hR.1, hR.2.trans_lt hb⟩ hl hh hq

end

end Phi44Eps.Proofs.SourceFlow
