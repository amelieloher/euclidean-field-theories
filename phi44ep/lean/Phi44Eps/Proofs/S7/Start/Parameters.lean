module

public import Phi44Eps.Proofs.S7.Start.Lattice
public import Phi44Eps.Proofs.S7.Start.Sums
public import Phi44Eps.Statements.S7.FlowStatements
public import Phi44Eps.Statements.S5.LimitStatements
import Phi44Eps.Proofs.Foundations.Periodisation.RowSums
import Phi44Eps.Proofs.S5.FiniteSet.Periodic
import Phi44Eps.Proofs.S7.Flow.Signs
import Phi44Eps.Proofs.S7.Mass.Proof
import Phi44Eps.Proofs.S7.Series.Decay
import Phi44Eps.Proofs.S7.Series.Kernel
import Phi44Eps.Proofs.S7.Series.Shape
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# The parameters at a fixed length

Paper `paper/phi44eps.tex`, lines 1935–1950 (Step 1 of the proof of Lemma 7.5). If `|y_{R₀} - 1| ≤ 1/10`, then `χ_{R₀}` is between positive constants that depend only on `R₀`. For small `g` the inequalities (e.flow.mass)
give the bounds of the mass `λ̄ = -J_{R₀}(0)`.
-/

@[expose] public section

open Finset MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.FixedLength

private theorem continuousOn_cutMass {R : ℝ} (hR : 0 < R) : ContinuousOn (fun ε => cutMass ε R) (Set.Icc 0 (1 / 10)) := by
  have h1 : Continuous fun ε : ℝ => R ^ (-alphaExp ε) := by
    unfold alphaExp
    exact continuous_const.rpow (by fun_prop) fun _ => Or.inl hR.ne'
  refine h1.continuousOn.div (fun ε hε => ?_) fun ε hε => ?_
  · have h2 : 0 < 1 - alphaExp ε / 2 := by unfold alphaExp; linarith [hε.2]
    have h3 : ContinuousAt Real.Gamma (1 - alphaExp ε / 2) := (Real.differentiableAt_Gamma fun k => by
      have h : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      linarith).continuousAt
    refine (ContinuousAt.comp (f := fun ε : ℝ => 1 - alphaExp ε / 2) h3 ?_).continuousWithinAt
    unfold alphaExp
    fun_prop
  · exact (Real.Gamma_pos_of_pos (by unfold alphaExp; linarith [hε.2])).ne'

private theorem cutMass_pos {ε R : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 10)) (hR : 0 < R) : 0 < cutMass ε R :=
  div_pos (Real.rpow_pos_of_pos hR _) (Real.Gamma_pos_of_pos (by unfold alphaExp; linarith [hε.2]))

/-- `χ_{R₀}` is between positive constants (line 1936). -/
theorem exists_chi_bounds {R : ℝ} (hR : 0 < R) : ∃ L : ℝ, 1 ≤ L ∧ ∀ (ε : ℝ) (g : ℝ≥0∞) (lam : ℝ), IsFlowParam ε g lam →
    |runningMass ε g lam R - 1| ≤ 1 / 10 → L⁻¹ ≤ cutChi ε g lam R ∧ cutChi ε g lam R ≤ L := by
  have h0 := continuousOn_cutMass hR
  obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn h0
  obtain ⟨D', hD'⟩ := isCompact_Icc.exists_bound_of_continuousOn (h0.inv₀ fun ε hε => (cutMass_pos hε hR).ne')
  refine ⟨max 1 (max (2 * D) (2 * D')), le_max_left _ _, fun ε g lam hp hy => ?_⟩
  set L := max 1 (max (2 * D) (2 * D'))
  have hL : 0 < L := one_pos.trans_le (le_max_left _ _)
  have hε : ε ∈ Set.Icc (0 : ℝ) (1 / 10) := ⟨hp.1, hp.2.1⟩
  have hd := cutMass_pos hε hR
  have h1 : cutMass ε R ≤ L / 2 := by
    have h := (le_abs_self _).trans (hD ε hε)
    have h' : 2 * D ≤ L := (le_max_left _ _).trans (le_max_right _ _)
    linarith
  have h2 : (cutMass ε R)⁻¹ ≤ L / 2 := by
    have h := (le_abs_self _).trans (hD' ε hε)
    have h' : 2 * D' ≤ L := (le_max_right _ _).trans (le_max_right _ _)
    simp only [Pi.inv_apply] at h
    linarith
  have h3 := abs_le.1 hy
  rw [runningMass] at h3
  have hχ : 0 < cutChi ε g lam R := (pos_iff_pos_of_mul_pos (by linarith : 0 < cutMass ε R * cutChi ε g lam R)).1 hd
  constructor
  · rw [inv_le_iff_one_le_mul₀ hL]
    have h4 := mul_le_mul_of_nonneg_right h1 hχ.le
    linarith
  · have h4 : cutChi ε g lam R = (cutMass ε R)⁻¹ * (cutMass ε R * cutChi ε g lam R) := by rw [inv_mul_cancel_left₀ hd.ne']
    rw [h4]
    calc _ ≤ L / 2 * 2 := mul_le_mul h2 (by linarith) (by linarith) (by linarith)
      _ = L := by ring

variable {ε : ℝ} {g : ℝ≥0∞} {lam R : ℝ}

/-- The two-point function is nonnegative, and `χ_R` is its sum. -/
theorem twoPoint_cut (hp : IsFlowParam ε g lam) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤) :
    (∀ z, 0 ≤ twoPoint (cutLaw ε g lam R 0) z) ∧ HasSum (twoPoint (cutLaw ε g lam R 0)) (cutChi ε g lam R) := by
  have h := shapeSeries ε g lam R hp hR hχ
  have h0 := h.chi_pos
  refine ⟨fun z => ?_, ?_⟩
  · have h1 := mul_nonneg (h.profile.1 z) h0.le
    rwa [profileWeight, div_mul_cancel₀ _ h0.ne'] at h1
  · have h1 := h.profile.2.mul_right (cutChi ε g lam R)
    simpa only [profileWeight, div_mul_cancel₀ _ h0.ne', one_mul] using h1

section Decay

variable {b : ℝ} {K : Site → ℝ} {c D : ℝ}

/-- The decay of the cumulants (Lemma 5.7(ii)) as a bound of the weighted sum. -/
theorem sumBound_of_decay (hgb : IsFerroParam g b) (hK : IsInteractionKernel K) {n : ℕ} (hn : 1 ≤ n)
    (h : cumulantDecaySum (freeState g b K 0) n c ≤ ENNReal.ofReal D) : SumBound c (fun x : Fin (2 * n) → Site => signedCumulant (freeState g b K 0) x) D := by
  refine (ENNReal.tsum_le_tsum fun x => le_of_eq ?_).trans h
  rw [abs_of_nonneg (FlowEquations.free_nonneg hgb hK (by simp) (by simp; omega) _), ENNReal.ofReal_mul' (Real.exp_pos _).le]

theorem twoPoint_of_decay (hgb : IsFerroParam g b) (hK : IsInteractionKernel K) (h : cumulantDecaySum (freeState g b K 0) 1 c ≤ ENNReal.ofReal D) :
    ∑' z, ENNReal.ofReal (twoPoint (freeState g b K 0) z * Real.exp (c * siteNorm z)) ≤ ENNReal.ofReal D := by
  refine le_trans (le_trans (le_of_eq (tsum_congr fun z => ?_)) (ENNReal.tsum_comp_le_tsum_of_injective FlowSeries.pinnedPair_injective _)) h
  have h1 : signedCumulant (freeState g b K 0) (FlowSeries.pinnedPair z).1 = twoPoint (freeState g b K 0) z := FlowEquations.free_pair hgb hK ![0, z]
  rw [h1, FlowSeries.familyNorm_pinnedPair, ENNReal.ofReal_mul' (Real.exp_pos _).le]

end Decay

/-- `λ̄ = -J_R(0)` is `λ + d_R` and the sum of the bonds (line 1940). -/
private theorem mass_eq (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hR : 0 < R) :
    -interactionKernel ε lam (cutKernel ε R) 0 = lam + cutMass ε R + ∑' x : Site, if x = 0 then 0 else interactionKernel ε lam (cutKernel ε R) x := by
  obtain ⟨h1, -, h2, -⟩ := kernelRowSums ε hε
  have h3 : HasSum (interactionKernel ε lam (cutKernel ε R)) (-(0 + lam + cutMass ε R)) := ((h1.add (hasSum_ite_eq (0 : Site) lam)).add (h2 R hR).2).neg
  have h4 := h3.summable.tsum_eq_add_tsum_ite (0 : Site)
  rw [h3.tsum_eq] at h4
  linarith

/-- **Step 1** (line 1935): the data of the interpolation for `g ≤ 1/(6L²)`. -/
theorem latticeData (hp : IsFlowParam ε g lam) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤) (hg : g < ⊤) {L KB C₁ c : ℝ} (hL : 1 ≤ L)
    (h1 : L⁻¹ ≤ cutChi ε g lam R) (h2 : cutChi ε g lam R ≤ L) (hgL : g.toReal ≤ (6 * L ^ 2)⁻¹) (hc : 0 ≤ c)
    (hs : Summable fun x : Site => if x = 0 then 0 else interactionKernel ε lam (cutKernel ε R) x * Real.exp (c * siteNorm x))
    (hKB : ∑' x : Site, (if x = 0 then 0 else interactionKernel ε lam (cutKernel ε R) x * Real.exp (c * siteNorm x)) ≤ KB)
    (h₁ : ∑' z, ENNReal.ofReal (twoPoint (cutLaw ε g lam R 0) z * Real.exp (c * siteNorm z)) ≤ ENNReal.ofReal C₁) :
    LatticeData ((2 * L)⁻¹) (L + KB) KB C₁ (interactionKernel ε lam (cutKernel ε R)) (-lam) c g.toReal := by
  have hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5) := ⟨hp.1, by linarith [hp.2.1]⟩
  have hK := FlowSeries.isInteractionKernel_cutKernel hε lam hR
  have hL0 : 0 < L := one_pos.trans_le hL
  have hg0 : 0 < g.toReal := ENNReal.toReal_pos hp.2.2.1.ne' hg.ne
  obtain ⟨-, hχ0, hm1, hm2⟩ := massComparison ε g lam R hp hg hR hχ
  obtain ⟨hG0, hG⟩ := twoPoint_cut hp hR hχ
  have hG1 : twoPoint (cutLaw ε g lam R 0) 0 ≤ L := (le_hasSum hG 0 fun z _ => hG0 z).trans h2
  set K := interactionKernel ε lam (cutKernel ε R)
  have hS0 : 0 ≤ ∑' x : Site, if x = 0 then 0 else K x := tsum_nonneg fun x => by
    split_ifs with hx
    · exact le_rfl
    · exact hK.2.1 x hx
  have hS1 : ∑' x : Site, (if x = 0 then 0 else K x) ≤ KB := by
    refine le_trans ?_ hKB
    have hle (x : Site) : (if x = 0 then 0 else K x) ≤ if x = 0 then 0 else K x * Real.exp (c * siteNorm x) := by
      split_ifs with hx
      · exact le_rfl
      · exact le_mul_of_one_le_right (hK.2.1 x hx) (Real.one_le_exp (mul_nonneg hc (FiniteSet.siteNorm_nonneg x)))
    refine Summable.tsum_le_tsum hle (Summable.of_nonneg_of_le (fun x => ?_) hle hs) hs
    split_ifs with hx
    · exact le_rfl
    · exact hK.2.1 x hx
  refine ⟨hK, hc, ⟨?_, ?_⟩, ⟨hg0, hgL.trans ?_⟩, hs, hKB, by rwa [ENNReal.ofReal_toReal hg.ne]⟩
  · rw [mass_eq hε hR]
    have h3 : L⁻¹ ≤ 1 / cutChi ε g lam R := by rw [one_div]; exact inv_anti₀ hχ0 h2
    have h4 : 3 * g.toReal * twoPoint (cutLaw ε g lam R 0) 0 ≤ 3 * (6 * L ^ 2)⁻¹ * L :=
      mul_le_mul (by linarith) hG1 (hG0 0) (by positivity)
    have h5 : 3 * (6 * L ^ 2)⁻¹ * L = (2 * L)⁻¹ := by field_simp; norm_num
    have h6 : L⁻¹ = (2 * L)⁻¹ + (2 * L)⁻¹ := by field_simp; norm_num
    linarith
  · rw [mass_eq hε hR]
    have h3 : 1 / cutChi ε g lam R ≤ L := by rw [one_div]; exact inv_le_of_inv_le₀ hL0 h1
    have h4 : 0 ≤ g.toReal * twoPoint (cutLaw ε g lam R 0) 0 := mul_nonneg hg0.le (hG0 0)
    linarith
  · exact inv_le_one_of_one_le₀ (by nlinarith)

end Phi44Eps.Proofs.FixedLength
