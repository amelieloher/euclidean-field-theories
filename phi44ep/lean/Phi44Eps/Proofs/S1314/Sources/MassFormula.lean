module

public import Phi44Eps.Proofs.S1314.Sources.MassLimit
import Phi44Eps.Proofs.S1314.Sources.BoxIsing
import Phi44Eps.Proofs.S1314.Sources.BoxPath
import Phi44Eps.Proofs.S5.Interaction.Decay
import Phi44Eps.Proofs.S5.Interaction.Monotone
import Phi44Eps.Proofs.S5.Interaction.Pointwise

/-!
# The derivative of `log Z_R` in the bare mass

Paper `paper/phi44eps.tex`, lines 5163, 5381 and 5404. For `g < ∞` it is `-½ ∑_x E_h[φ(x)²]` (`massJet_finite`). For the Ising model, `b = -λ`, the derivative of `log Z_R` in `b` is
`b⁻¹ E_h[½⟨φ,Pφ⟩] + (2b)⁻¹ E_h[⟨h,φ⟩]`, where `P = -(A + D_R)` is the interaction without the mass, which only changes the diagonal (`massJet_ising`). Both are stated for the derivatives in the source.
-/

public section

open Finset MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.SourceFlow

open LogZ

variable {ε : ℝ} {g : ℝ≥0∞} {lam R : ℝ} {n : ℕ} {q : Fin n → Field} {h : Field}

/-- `δ₀`, as a kernel. -/
@[expose] noncomputable def unitKernel : Site → ℝ := Pi.single 0 1

/-- For `g < ∞` the parameter `b` is not used. -/
private theorem boxLaw_param (hg : g ≠ ⊤) (b b' : ℝ) (J : Site → ℝ) (Λ : Finset Site) (h : Field) : boxLaw g b J Λ h = boxLaw g b' J Λ h := by
  simp only [boxLaw, finiteLaw, ferroLaw, ferroPartition, ferroMeasure, singleSpin, ite_eq_right hg]

private theorem unitKernel_le (z : Site) : |unitKernel z| ≤ 1 * Real.exp (-(1 * siteNorm z)) := by
  by_cases hz : z = 0
  · subst hz
    simp [unitKernel, siteNorm_eq]
  · rw [unitKernel, Pi.single_eq_of_ne hz, abs_zero]
    positivity

/-- **`∂_λ log Z_R` for `g < ∞`.** -/
theorem hasDerivAt_logZ_finite (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hg : g ≠ ⊤) (hgb : IsFerroParam g (-lam)) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤) (hh : IsSource h)
    (hn : 1 ≤ n) (hq : ∀ i, (q i).support.Finite) :
    HasDerivAt (fun s => logZDeriv (cutLaw ε g s R h) q) (massSide unitKernel (-1) 0 h (cutLaw ε g lam R h) q) lam := by
  refine hasDerivAt_lam_of_box (A := fun _ => -1) (B := fun _ => 0) hε hgb hR hχ hh hn hq one_pos zero_le_one unitKernel_le (fun _ _ => continuousAt_const) (fun _ _ => continuousAt_const) fun s hs Λ => ?_
  have h1 := box_hasDerivAt (g := g) (b := -s) (J := fun s => interactionKernel ε s (cutKernel ε R)) (h := fun _ => h) (K := fun z => -unitKernel z) (u := 0) (t₀ := s) hs (fun z => ?_)
    (fun _ => hasDerivAt_const _ _) Λ hn hq
  · refine (h1.congr_of_eventuallyEq (.of_forall fun t => by simp only [boxLaw_param hg (-t) (-s)])).congr_deriv ?_
    simp only [massSide, Pi.zero_apply, zero_mul, tsum_zero, add_zero, neg_mul, tsum_neg]
    ring
  · have h2 : HasDerivAt (fun s : ℝ => if z = 0 then s else 0) (unitKernel z) s := by
      by_cases hz : z = 0
      · subst hz
        simp only [unitKernel, Pi.single_eq_same, ite_true]
        exact hasDerivAt_id s
      · simpa [unitKernel, hz] using hasDerivAt_const s (0 : ℝ)
    exact ((h2.const_add _).add_const _).neg

/-- The interaction without the mass decays exponentially, uniformly in `ε` and for bounded lengths. -/
theorem exists_interaction_le (b : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ ε ∈ Set.Icc (0 : ℝ) (1 / 5), ∀ R ∈ Set.Icc 1 b, ∀ z, |interactionKernel ε 0 (cutKernel ε R) z| ≤ C * Real.exp (-(1 * siteNorm z)) := by
  obtain ⟨C, hC⟩ := interactionDecay 1 b
  obtain ⟨D, hD⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn ((Interaction.continuousOn_cutInteraction 0).mono (Set.prod_mono (subset_refl (Set.Icc (0 : ℝ) (1 / 5)))
    fun r (hr : r ∈ Set.Icc (ENNReal.ofReal 1) (ENNReal.ofReal b)) => (ENNReal.ofReal_pos.2 one_pos).trans_le hr.1))
  refine ⟨|C| + |D|, by positivity, fun ε hε R hR z => ?_⟩
  have hR0 : 0 < R := one_pos.trans_le hR.1
  have eK : cutKernelTop ε (ENNReal.ofReal R) = cutKernel ε R := by simp [cutKernelTop, ENNReal.toReal_ofReal hR0.le]
  have hz0 : 0 ≤ siteNorm z := norm_nonneg _
  by_cases hz : z = 0
  · subst hz
    have h1 := hD (ε, ENNReal.ofReal R) ⟨hε, ENNReal.ofReal_le_ofReal hR.1, ENNReal.ofReal_le_ofReal hR.2⟩
    have h2 : siteNorm 0 = 0 := by simp [siteNorm_eq]
    simp only [cutInteraction, eK, Real.norm_eq_abs] at h1
    rw [h2, mul_zero, neg_zero, Real.exp_zero, mul_one]
    exact (h1.trans (le_abs_self D)).trans (le_add_of_nonneg_left (abs_nonneg C))
  · have hpos {x : Site} (hx : x ≠ 0) : 0 < interactionKernel ε 0 (cutKernel ε R) x := by
      have h := Interaction.cutInteraction_pos hε 0 (ENNReal.ofReal_pos.2 hR0) hx
      rwa [cutInteraction, eK] at h
    obtain ⟨h1, h2⟩ := hC ε hε 0 1 R le_rfl hR0 hR.2
    have h3 := (h1.le_tsum z fun x _ => by
      split_ifs with hx
      · exact le_rfl
      · exact mul_nonneg (hpos hx).le (Real.exp_pos _).le).trans h2
    rw [ite_eq_right hz, ← le_div_iff₀ (Real.exp_pos _), div_eq_mul_inv, ← Real.exp_neg] at h3
    rw [abs_of_pos (hpos hz)]
    exact h3.trans (mul_le_mul_of_nonneg_right ((le_abs_self C).trans (le_add_of_nonneg_right (abs_nonneg D))) (Real.exp_pos _).le)

/-- **`∂_λ log Z_R` for the Ising model**, `b = -λ`. -/
theorem hasDerivAt_logZ_ising (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hlam : lam < 0) (hR : 1 ≤ R) (hχ : cutSusceptibility ε ⊤ lam R < ⊤) (hh : IsSource h)
    (hn : 1 ≤ n) (hq : ∀ i, (q i).support.Finite) :
    HasDerivAt (fun s => logZDeriv (cutLaw ε ⊤ s R h) q) (massSide (interactionKernel ε 0 (cutKernel ε R)) (-(-lam)⁻¹) (-(2 * -lam)⁻¹) h (cutLaw ε ⊤ lam R h) q) lam := by
  obtain ⟨C, hC, hK⟩ := exists_interaction_le R
  have hpos (s : ℝ) (hs : IsFerroParam ⊤ (-s)) : 0 < -s := hs.2 rfl
  refine hasDerivAt_lam_of_box (A := fun s => -(-s)⁻¹) (B := fun s => -(2 * -s)⁻¹) hε ⟨ENNReal.zero_lt_top, fun _ => neg_pos.2 hlam⟩ (one_pos.trans_le hR) hχ hh hn hq one_pos hC (hK ε hε R ⟨hR, le_rfl⟩)
    (fun s hs => (continuousAt_neg.inv₀ (hpos s hs).ne').neg) (fun s hs => ((continuousAt_neg.const_mul 2).inv₀ (mul_pos two_pos (hpos s hs)).ne').neg) fun s hs Λ => ?_
  have hd (t b : ℝ) (hb : 0 < b) : boxLaw ⊤ b (interactionKernel ε t (cutKernel ε R)) Λ h = boxLaw ⊤ b (interactionKernel ε 0 (cutKernel ε R)) Λ h :=
    boxLaw_diagonal hb (fun x hx => by simp [interactionKernel, hx]) Λ h
  have h1 := (ising_hasDerivAt (hpos s hs) (interactionKernel ε 0 (cutKernel ε R)) Λ h hn hq).comp s (hasDerivAt_neg s)
  refine (h1.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [gt_mem_nhds (neg_pos.1 (hpos s hs))] with t ht
    exact congrArg (fun μ => logZDeriv μ q) (hd t (-t) (neg_pos.2 ht))
  · rw [hd s (-s) (hpos s hs), massSide]
    ring

end Phi44Eps.Proofs.SourceFlow
