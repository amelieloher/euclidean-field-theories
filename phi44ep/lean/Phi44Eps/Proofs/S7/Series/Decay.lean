module

public import Phi44Eps.Proofs.S7.Flow.PinnedSums
public import Phi44Eps.Proofs.S7.Series.TwoPoint
public import Phi44Eps.Statements.S5.LimitStatements
import Phi44Eps.Proofs.S5.FiniteSet.Factor
import Phi44Eps.Proofs.S5.FiniteSet.Groups
import Phi44Eps.Proofs.S5.FiniteSet.Periodic
import Phi44Eps.Proofs.S5.FreeInequalities.Inequalities
import Phi44Eps.Proofs.S5.Sources.Decay
import Phi44Eps.Proofs.S5.Sources.Test
import Phi44Eps.Proofs.S7.Flow.Signs

/-!
# Exponential decay of all cumulants of a free state from that of the two-point function

Paper `paper/phi44eps.tex`, lines 1018–1022 (the last step of Lemma 5.7(ii)), here for every interaction kernel, in particular for `J_R + sQ`. So the inequality (e.flow.tree) is not needed with a weight: only the
two-point function is estimated along the flow. The proof is that of `FiniteSet.tsum_cumulant_le` (`Proofs/S5/FiniteSet/Decay.lean`), which is private there.
-/

public section

open Finset MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.FlowSeries

variable {g : ℝ≥0∞} {b : ℝ} {J : Site → ℝ}

/-- If `∑_x G(x) e^{s|x|} < ∞`, `s > 0`, then the sums of `V_n` converge with the weight `e^{c max_i |x_i|}`, `c = s/(4n)`. -/
theorem cumulantDecaySum_ne_top (hgb : IsFerroParam g b) (hJ : IsInteractionKernel J) {s : ℝ} (hs : 0 < s)
    (hdec : ∑' z, ENNReal.ofReal (twoPoint (freeState g b J 0) z) * expWeight s z ≠ ⊤) {n : ℕ} (hn : 1 ≤ n) :
    cumulantDecaySum (freeState g b J 0) n (s / (2 * (2 * n : ℕ))) ≠ ⊤ := by
  obtain ⟨-, hI⟩ := freeStateInequalities g b J hgb hJ
  set μ := freeState g b J 0
  set K := (∑' z, ENNReal.ofReal (twoPoint μ z) * expWeight s z).toReal
  have hK : 0 ≤ K := ENNReal.toReal_nonneg
  have hdec' (z : Site) : twoPoint μ z ≤ K * Real.exp (-(s * siteNorm z)) := by
    have h : ENNReal.ofReal (twoPoint μ z) * expWeight s z ≤ ENNReal.ofReal K :=
      (ENNReal.le_tsum (f := fun z => ENNReal.ofReal (twoPoint μ z) * expWeight s z) z).trans (ENNReal.ofReal_toReal hdec).ge
    rw [ofReal_mul_expWeight, ENNReal.ofReal_le_ofReal_iff hK] at h
    rwa [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  have hinv := Sources.pairMoment_freeState_eq hgb hJ
  set m := 2 * n with hmn
  have hm : 2 ≤ m := by omega
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hD := FiniteSet.cumulantConst_nonneg m hK
  have hlt : ENNReal.ofReal (FiniteSet.cumulantConst m K * K) * (∑' y : Site, ENNReal.ofReal (Real.exp (-(s / (2 * m) / m * siteNorm y)))) ^ m ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_lt_top (FiniteSet.tsum_exp_siteNorm_lt_top (by positivity))).ne
  refine ne_top_of_le_ne_top hlt ?_
  refine le_trans ?_ (mul_le_mul_right (FiniteSet.tsum_pinned_exp_le siteNorm (by omega) (by positivity : 0 ≤ s / (2 * m))) _)
  rw [cumulantDecaySum, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun x => ?_
  have hne : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  obtain ⟨i₁, hi₁⟩ := exists_eq_ciSup_of_finite (f := fun i => siteNorm (x.1 i))
  rw [familyNorm]
  set r := ⨆ i, siteNorm (x.1 i)
  obtain ⟨S, hS, hS', hgap⟩ := FiniteSet.exists_groups hm (d := fun i => siteNorm (x.1 i)) (fun i => FiniteSet.siteNorm_nonneg _)
    (i₀ := ⟨0, by omega⟩) (i₁ := i₁) (by rw [x.2 _ rfl, FiniteSet.siteNorm_zero])
  simp only [hi₁] at hgap
  have hM (y : Site) : pairMoment μ y y ≤ K := by
    have h := hdec' 0
    rwa [FiniteSet.siteNorm_zero, mul_zero, neg_zero, Real.exp_zero, mul_one, ← sub_self y, ← hinv] at h
  have hV := (le_abs_self _).trans (FiniteSet.abs_signedCumulant_le hI.expMoments hI.griffiths hI.covariance hI.gaussian hK hM x.1 hS hS'
    (δ := K * Real.exp (-(s * (r / m)))) (by positivity) fun i hi j hj => by
      rw [hinv]
      refine (hdec' _).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left ?_ hs.le))) hK)
      have h1 := Sources.siteNorm_add_le (x.1 i) (x.1 j - x.1 i)
      rw [add_sub_cancel] at h1
      linarith [hgap i hi j hj])
  rw [← ENNReal.ofReal_mul' (Real.exp_pos _).le, ← ENNReal.ofReal_mul (mul_nonneg hD hK)]
  refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right hV (Real.exp_pos _).le).trans_eq ?_)
  rw [mul_assoc, mul_assoc, mul_assoc, ← Real.exp_add]
  congr 3
  field_simp
  ring

theorem cumulantDecaySum_mono {μ : Measure Field} {n : ℕ} {c c' : ℝ} (h : c ≤ c') : cumulantDecaySum μ n c ≤ cumulantDecaySum μ n c' :=
  ENNReal.tsum_le_tsum fun _ => mul_le_mul_right (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right h
    (Real.iSup_nonneg fun _ => FiniteSet.siteNorm_nonneg _)))) _

/-- One rate for all orders up to `N`. -/
theorem exists_rate (hgb : IsFerroParam g b) (hJ : IsInteractionKernel J) {s : ℝ} (hs : 0 < s)
    (hdec : ∑' z, ENNReal.ofReal (twoPoint (freeState g b J 0) z) * expWeight s z ≠ ⊤) (N : ℕ) :
    ∃ c > 0, c ≤ s ∧ ∀ n, 1 ≤ n → n ≤ N → cumulantDecaySum (freeState g b J 0) n c ≠ ⊤ := by
  refine ⟨s / (2 * (2 * (N + 1) : ℕ)), by positivity, div_le_self hs.le ?_, fun n hn hN => ?_⟩
  · have h : (1 : ℝ) ≤ ((2 * (N + 1) : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * (N + 1))
    linarith
  · refine ne_top_of_le_ne_top (cumulantDecaySum_ne_top hgb hJ hs hdec hn) (cumulantDecaySum_mono ?_)
    have h0 : (0 : ℝ) < ((2 * n : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * n)
    have h1 : ((2 * n : ℕ) : ℝ) ≤ ((2 * (N + 1) : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 * n ≤ 2 * (N + 1))
    exact div_le_div_of_nonneg_left hs.le (by positivity) (by linarith)

/-- Without a weight the sums are finite if the norms of `Proofs/S7/Flow/PinnedSums.lean` are. -/
theorem cumulantDecaySum_zero_ne_top {μ : Measure Field} (hfin : ∀ m, Odd m → FlowEquations.cumulantNorm μ m ≠ ⊤) {n : ℕ} (hn : 1 ≤ n) :
    cumulantDecaySum μ n 0 ≠ ⊤ := by
  refine ne_top_of_le_ne_top (hfin (2 * n - 1) ⟨n - 1, by omega⟩) (le_trans (le_of_eq (tsum_congr fun x => ?_))
    (FlowEquations.tsum_comp_le (μ := μ) (F := fun x : PinnedFamily Site (2 * n) => x.1) Subtype.val_injective ⟨0, by omega⟩ (a := 0) (fun x => x.2 _ rfl)
      (by rw [Fintype.card_fin]; omega)))
  simp

/-- The pinned family `(0,z)`. -/
@[expose] def pinnedPair (z : Site) : PinnedFamily Site (2 * 1) := ⟨(![0, z] : Fin 2 → Site), fun i hi => by
  rw [show i = (0 : Fin 2) from Fin.ext hi]
  rfl⟩

theorem pinnedPair_val (z : Site) : (pinnedPair z).1 = (![0, z] : Fin 2 → Site) := rfl

theorem pinnedPair_injective : Function.Injective pinnedPair := fun z z' h => by
  have h1 : (![0, z] : Fin 2 → Site) = ![0, z'] := congrArg Subtype.val h
  simpa using congrFun h1 1

theorem familyNorm_pinnedPair (z : Site) : familyNorm (pinnedPair z).1 = siteNorm z := by
  have h : familyNorm (pinnedPair z).1 = ⨆ i : Fin 2, siteNorm ((![0, z] : Fin 2 → Site) i) := rfl
  rw [h]
  refine le_antisymm (ciSup_le fun i => ?_) (le_ciSup (Finite.bddAbove_range fun i : Fin 2 => siteNorm ((![0, z] : Fin 2 → Site) i)) 1)
  fin_cases i
  · exact FiniteSet.siteNorm_zero.trans_le (FiniteSet.siteNorm_nonneg z)
  · exact le_rfl

/-- The sum for `n = 1` contains that of the two-point function. -/
theorem tsum_twoPoint_ne_top (hgb : IsFerroParam g b) (hJ : IsInteractionKernel J) {c : ℝ} (h : cumulantDecaySum (freeState g b J 0) 1 c ≠ ⊤) :
    ∑' z, ENNReal.ofReal (twoPoint (freeState g b J 0) z) * expWeight c z ≠ ⊤ := by
  refine ne_top_of_le_ne_top h (le_trans (le_of_eq (tsum_congr fun z => ?_)) (ENNReal.tsum_comp_le_tsum_of_injective pinnedPair_injective _))
  have h1 : signedCumulant (freeState g b J 0) (pinnedPair z).1 = twoPoint (freeState g b J 0) z := FlowEquations.free_pair hgb hJ ![0, z]
  rw [h1, familyNorm_pinnedPair, expWeight_eq]

end Phi44Eps.Proofs.FlowSeries
