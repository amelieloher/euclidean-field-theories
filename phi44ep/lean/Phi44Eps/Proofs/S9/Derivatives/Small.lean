module

public import Phi44Eps.Proofs.S9.Derivatives.Setup
import Phi44Eps.Proofs.S9.Derivatives.Finite
import Phi44Eps.Proofs.S9.Derivatives.Local
import Phi44Eps.Proofs.S9.LogZ.Jet
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Proposition 9.4, smallness of the higher derivatives

Paper `paper/phi44eps.tex`, lines 2827–2832. `exists_small_finite` is the bound for sources with finite support. For an arbitrary source it follows with (e.src.truncate), since the amplitude of `ψ_L h` is at most that of
`h`.
-/

public section

open Finset MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs

namespace Derivatives

variable {c C ε : ℝ} {Cnk : ℕ → ℕ → ℝ} {g : ℝ≥0∞} {lam R : ℝ}

/-! ### Arbitrary sources -/

/-- There is a cutoff profile as in line 3130. -/
private theorem exists_cutoffProfile : ∃ ψ, IsCutoffProfile ψ := by
  let f : ContDiffBump (0 : Space) := ⟨1, 2, one_pos, one_lt_two⟩
  exact ⟨f, f.contDiff, f.hasCompactSupport, fun z => ⟨f.nonneg, f.le_one⟩, fun z hz => f.one_of_mem_closedBall (by simpa using hz)⟩

private theorem truncated_finite {ψ : Space → ℝ} (hψ : IsCutoffProfile ψ) {L : ℝ} (hL : 1 ≤ L) (h : Field) : (truncatedSource ψ L h).support.Finite := by
  have hL0 : 0 < L := by linarith
  obtain ⟨r, hr⟩ := hψ.compact.isBounded.subset_closedBall (0 : Space)
  have hfin : ({z : Site | ‖siteToSpace z - 0‖ ≤ max 1 (r * L)}).Finite := by
    by_contra hs
    obtain ⟨F, hF, hF2⟩ := Set.Infinite.exists_subset_card_eq hs (⌈27 * (max 1 (r * L)) ^ 3⌉₊ + 1)
    have h1 : #F ≤ ⌈27 * (max 1 (r * L)) ^ 3⌉₊ := by exact_mod_cast (card_le_of_ball (le_max_left _ _) 0 F fun z hz => hF hz).trans (Nat.le_ceil _)
    omega
  refine hfin.subset fun z hz => ?_
  have h2 : scaledSite L z ∈ tsupport ψ := subset_tsupport _ fun h0 => hz (by rw [truncatedSource, h0, zero_mul])
  have h3 := mem_closedBall_zero_iff.1 (hr h2)
  rw [scaledSite, norm_smul, norm_inv, Real.norm_of_nonneg hL0.le, inv_mul_le_iff₀ hL0] at h3
  rw [Set.mem_ofPred_eq, sub_zero]
  exact (h3.trans_eq (mul_comm _ _)).trans (le_max_right _ _)

/-- **(e.src.small)** at every source. -/
theorem exists_small (hc : 0 < c) (C : ℝ) (Cnk : ℕ → ℕ → ℝ) (l N : ℕ) (hl1 : 1 ≤ l) (hl : l + 1 ≤ 9) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {ε : ℝ} {g : ℝ≥0∞} {lam R : ℝ}, WeakData c C Cnk ε g lam R → ∀ h : Field, IsSource h →
      ∀ (x : Fin (l + 1) → Space) (q : Fin (l + 1) → Field), (∀ i, IsUnitProbe ε R (x i) (q i)) →
        |logZDeriv (cutLaw ε g lam R h) q| ≤ B * runningCoupling ε g lam R ^ ((l + 1 + 1) / 2 - 1) * (1 + sourceAmplitude ε R (x 0) h) ^ 40 / (1 + configDiam x / R) ^ N := by
  obtain ⟨B, hB, key⟩ := exists_small_finite hc C Cnk l N hl1 hl
  refine ⟨B, hB, fun {ε g lam R} H h hh x q hq => ?_⟩
  have hR := H.pos
  have hG := H.coupling_pos
  have ht : 0 ≤ configDiam x / R := div_nonneg (configDiam_nonneg x) hR.le
  obtain ⟨ψ, hψ⟩ := exists_cutoffProfile
  have hlim := (logZIsLocalJet ε H.eps5 g lam R H.param hR H.chi).2.2 ψ hψ (l + 1) (by omega) h hh q fun i => probe_finite (hq i)
  refine le_of_tendsto hlim.abs ?_
  filter_upwards [eventually_ge_atTop 1] with L hL
  rw [le_div_iff₀ (by positivity), mul_assoc]
  refine (key H _ (truncated_finite hψ hL h) x q hq).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) hB)
  have ha : 0 ≤ sourceAmplitude ε R (x 0) (truncatedSource ψ L h) := amplitudeFrom_nonneg hR fun _ => norm_nonneg _
  refine pow_le_pow_left₀ (by linarith) (add_le_add_right ?_ 1) 40
  refine ciSup_mono (hh.bddAbove ε hR (x 0)) fun z => div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hR.le _)) (by positivity)
  obtain ⟨h1, h2⟩ := hψ.mem_Icc (scaledSite L z)
  rw [truncatedSource, abs_mul, abs_of_nonneg h1]
  exact mul_le_of_le_one_left (abs_nonneg _) h2

end Derivatives

open Derivatives

/-- **Proposition 9.4, Smallness of the higher derivatives** (`p.src.small`, line 2827). -/
theorem higherDerivativesSmall : Phi44Eps.HigherDerivativesSmall.Stmt := by
  filter_upwards [exists_weakData] with Cw ⟨c, hc, C, Cnk, h⟩
  have key (N k : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ (3 ≤ k + 1 → k + 1 ≤ 9 → ∀ {ε : ℝ} {g : ℝ≥0∞} {lam R : ℝ}, WeakData c C Cnk ε g lam R → ∀ h : Field, IsSource h →
      ∀ (x : Fin (k + 1) → Space) (q : Fin (k + 1) → Field), (∀ i, IsUnitProbe ε R (x i) (q i)) →
        |logZDeriv (cutLaw ε g lam R h) q| ≤
          B * runningCoupling ε g lam R ^ ((k + 1 + 1) / 2 - 1) * (1 + sourceAmplitude ε R (x 0) h) ^ 40 / (1 + configDiam x / R) ^ N) := by
    by_cases hk : 3 ≤ k + 1 ∧ k + 1 ≤ 9
    · obtain ⟨B, hB, h1⟩ := exists_small hc C Cnk k N (by omega) hk.2
      exact ⟨B, hB, fun _ _ => h1⟩
    · exact ⟨0, le_rfl, fun h1 h2 => absurd ⟨h1, h2⟩ hk⟩
  choose B hB hbound using key
  refine ⟨fun N => ∑ k ∈ range 9, B N k, h.mono fun K _ ⟨εstar, hε, h1⟩ => ⟨εstar, hε, fun ε hε0 hε1 g lam hg R hR hw h hh => ?_⟩⟩
  have H := h1 ε hε0 hε1 g lam hg R hR hw
  refine ⟨(H.toDecaying.facts hh).1, fun k N hk3 hk9 x q hq => (hbound N k hk3 hk9 H h hh x q hq).trans ?_⟩
  have hG := H.coupling_pos
  have ht : 0 ≤ configDiam x / R := div_nonneg (configDiam_nonneg x) H.pos.le
  have ha : 0 ≤ sourceAmplitude ε R (x 0) h := amplitudeFrom_nonneg H.pos fun _ => norm_nonneg _
  have h2 : B N k ≤ ∑ k ∈ range 9, B N k := single_le_sum (f := fun k => B N k) (fun k _ => hB N k) (mem_range.2 (by omega))
  gcongr

end Phi44Eps.Proofs
