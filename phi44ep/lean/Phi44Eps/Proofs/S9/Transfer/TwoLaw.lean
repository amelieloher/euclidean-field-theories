module

public import Phi44Eps.Statements.S9.Transfer
import Phi44Eps.Proofs.S9.Transfer.Formula
import Phi44Eps.Proofs.S9.Transfer.LawBounds
import Phi44Eps.Proofs.S9.Transfer.PathExists
import Phi44Eps.Proofs.S9.Transfer.Situations
import Phi44Eps.Proofs.S9.Transfer.TangentDecay
import Phi44Eps.Proofs.S9.Transfer.TwoLawForcing
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# The formula e.src.transfer in situation (a)

The formula for each of the two laws, along the same path (`transfer_formula`), and the cancellations in the difference (`forcing_sub`). `paper/phi44eps.tex`, lines 3158–3208.
-/

public section

open MeasureTheory Filter Finset
open scoped ENNReal Topology

namespace Phi44Eps.Proofs

open Transfer
open PathPosed hiding lawSource

namespace Transfer

variable {ε : ℝ} {N : Fin 2 → ℝ} {g : Fin 2 → ℝ≥0∞} {lam : Fin 2 → ℝ} {O : Fin 2 → Space ≃ₗᵢ[ℝ] Space}

private theorem grows_of_c2 {h : Space → ℝ} (hh : IsC2Source h) : Grows (posWeight (twoLawBackwardSystem ε N g lam O)) h := by
  obtain ⟨-, a, ha⟩ := hh
  refine ⟨a, fun z => ?_⟩
  have := ha 0 (by norm_num) Fin.elim0 z
  rwa [coordDeriv, iteratedFDeriv_zero_apply] at this

private theorem compact_decay {l : ℕ} {q : Fin l → Space → ℝ} (hq : ∀ i, ContDiff ℝ 2 (q i) ∧ HasCompactSupport (q i)) (n : ℕ) : ∃ S : ℝ, 0 ≤ S ∧ ∀ j x, |q j x| ≤ S * decayWeight (twoLawBackwardSystem ε N g lam O) n x := by
  have h (j : Fin l) : ∃ S : ℝ, ∀ x, ‖q j x * (1 + ‖x‖) ^ n‖ ≤ S :=
    (hq j).2.mul_right.exists_bound_of_continuous ((hq j).1.continuous.mul ((continuous_const.add continuous_norm).pow n))
  choose S hS using h
  have h0 (j : Fin l) : 0 ≤ S j := (norm_nonneg _).trans (hS j 0)
  refine ⟨∑ j, S j, Finset.sum_nonneg fun j _ => h0 j, fun j x => ?_⟩
  have hw : 0 < (1 + ‖x‖) ^ n := by positivity
  have h1 := hS j x
  rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg hw.le] at h1
  change _ ≤ _ * ((1 + ‖x‖) ^ n)⁻¹
  rw [← div_eq_mul_inv, le_div_iff₀ hw]
  exact h1.trans (Finset.single_le_sum (fun j _ => h0 j) (Finset.mem_univ j))

private theorem finite_lawSource {i : Fin 2} (hN : 0 < N i) {q : Space → ℝ} (hq : HasCompactSupport q) : (Phi44Eps.lawSource ε N O i q).support.Finite :=
  finite_unitSource hN (hq.comp_homeomorph (O i).toHomeomorph)

private theorem lossFactor_zero (r R : ℝ) : lossFactor (fun _ => 0) r R = 1 := by simp [lossFactor]

end Transfer

/-- **The formula e.src.transfer in situation (a)** (`paper/phi44eps.tex`, line 3192). -/
theorem sourceTransferTwoLaws : Phi44Eps.SourceTransfer.partTwoLaws.Stmt := by
  filter_upwards [exists_lawBounds] with Cw hCw
  obtain ⟨C, Cl, cl, hK⟩ := hCw
  refine hK.mono ?_
  rintro K - ⟨hR1, εstar, hεstar, h⟩
  refine ⟨εstar, hεstar, fun ε hε0 hεs N g lam O a R₁ hS b hab hbR Ω _ P M hM h₀ hh U hU l hl hl8 q hq V hV => ?_⟩
  obtain ⟨hε, h⟩ := h ε hε0 hεs
  have hN := hS.one_le
  have hN0 (i : Fin 2) : 0 < N i := one_pos.trans_le (hN i)
  have haN (i : Fin 2) : 1 ≤ N i * a := hR1.trans (hS.start i)
  have ha : 0 < a := pos_of_mul_pos_right (one_pos.trans_le (haN 0)) (hN0 0).le
  have HL (i : Fin 2) : LawBounds ε (g i) (lam i) C Cl cl (Set.Icc (N i * a) (N i * b)) :=
    (h (g i) (lam i) (hS.param i) _ (hS.weak i) (fun r hr t ht => ⟨ht.1, (ENNReal.ofReal_le_ofReal ht.2).trans_lt hr.2⟩) fun r hr => hr.1).subset fun r hr => by
      refine ⟨(hS.start i).trans hr.1, (ENNReal.ofReal_le_ofReal hr.2).trans_lt ?_⟩
      rw [ENNReal.ofReal_mul (hN0 i).le]
      exact (ENNReal.mul_lt_mul_iff_right (ENNReal.ofReal_pos.2 (hN0 i)).ne' ENNReal.ofReal_ne_top).2 hbR
  have hP : IsProbabilityMeasure P := hM.gaussian.gaussian.isProbabilityMeasure
  obtain ⟨s, C₀, qb, G, H⟩ := exists_isLawSystem_two hε ha hab hN0 haN O HL
  have hhg : Grows (posWeight (twoLawBackwardSystem ε N g lam O)) h₀ := grows_of_c2 hh
  obtain ⟨𝓕, M', U', V', heq, hX⟩ := H.exists_paths hM (noiseDominated_two hε ha hab hM) hhg (compact_decay hq) hU hV
  choose A hX using hX
  obtain ⟨ψ, hψ⟩ := exists_cutoffProfile
  have hsrc (i : Fin 2) : IsSource (Phi44Eps.lawSource ε N O i h₀) := H.isSource i hhg
  have hfin (i : Fin 2) (j : Fin l) : (Phi44Eps.lawSource ε N O i (q j)).support.Finite := finite_lawSource (hN0 i) (hq j).2
  -- the formula for each law
  choose κ hκ using fun i => ownKernel_bounded (ε := ε) (N := N) ha hab i
  have hform (i : Fin 2) := transfer_formula (Q := ownKernel ε N i) (T := lawJet ε N g lam i) (Θ := flowRhs ε N g lam i) (hX i) ha hab hl (hsrc i) (hfin i) (isCutSeq hψ) (tame_logZ hε (HL i) (hN0 i) (haN i) (l + 3) (5 * (l + 3))) le_rfl
      (fun n h1 _ => ⟨1, control_logZ hε (HL i) (hN0 i) (haN i) hψ h1 _⟩) (flowRhs_control hε hN haN HL hab hψ i hl) le_rfl (fun r hr h hh q hq => deriv_logZ hε (HL i) (hN0 i) (haN i) (Set.Ioo_subset_Icc_self hr) hl hh hq)
      (ownKernel_neg i) (ownKernel_continuousOn ha i) (hκ i)
  -- the cancellations
  obtain ⟨S, hS0, hqS⟩ := compact_decay (ε := ε) (N := N) (g := g) (lam := lam) (O := O) hq 10
  obtain ⟨Cd, -, hCd⟩ := H.exists_decay 10 hS0
  have hpt (r : ℝ) (hr : r ∈ Set.Icc a b) : ∀ᵐ ω ∂P, Grows (posWeight (twoLawBackwardSystem ε N g lam O)) (U ω r) ∧ (∀ i j, Fast (Phi44Eps.lawSource ε N O i (V j ω r))) ∧ ∀ j, Grows (decayWeight (twoLawBackwardSystem ε N g lam O) 10) (V j ω r) := by
    filter_upwards [heq, hU, ae_all_iff.2 hV] with ω hω hU hV
    have hw (i : Fin 2) (j : Fin l) : Fast (Phi44Eps.lawSource ε N O i (V j ω r)) := fun n => by
      obtain ⟨c, hc, hd⟩ := (hX i).decay n
      refine ⟨c, hc, fun x => ?_⟩
      rw [(hω r hr).2 j]
      exact (hd r hr ω j x).1
    have hUg : Grows (posWeight (twoLawBackwardSystem ε N g lam O)) (U ω r) := by
      obtain ⟨A, hA⟩ := hU.growth
      exact ⟨A, hA r hr⟩
    exact ⟨hUg, hw, fun j => ⟨Cd, fun x => (hCd (U ω) ⟨hU.growth, hU.continuousOn⟩ (q j) (hqS j) (V j ω) (hV j) r hr x).1⟩⟩
  have hsub (r : ℝ) (hr : r ∈ Set.Icc a b) (ω : Ω) (h : Grows (posWeight (twoLawBackwardSystem ε N g lam O)) (U ω r) ∧ (∀ i j, Fast (Phi44Eps.lawSource ε N O i (V j ω r))) ∧ ∀ j, Grows (decayWeight (twoLawBackwardSystem ε N g lam O) 10) (V j ω r)) :=
    forcing_sub (v := fun j => V j ω r) hε hN haN HL hr hl (fun i => H.isSource i h.1) h.2.1 hab h.1 h.2.2
  have haa : a ∈ Set.Icc a b := ⟨le_rfl, hab⟩
  let F (i : Fin 2) (r : ℝ) (ω : Ω) : ℝ := fullForcing (ownKernel ε N i) (lawJet ε N g lam i) (flowRhs ε N g lam i) r (Phi44Eps.lawSource ε N O i (U' ω r))
    (Phi44Eps.lawSource ε N O i ((twoLawBackwardSystem ε N g lam O).drift (clampLength a b r) (U' ω (clampLength a b r)))) (fun j => Phi44Eps.lawSource ε N O i (V' j ω r))
    fun j => Phi44Eps.lawSource ε N O i ((twoLawBackwardSystem ε N g lam O).response (clampLength a b r) (U' ω (clampLength a b r)) (V' j ω (clampLength a b r)))
  let X (i : Fin 2) (ω : Ω) : ℝ := jetSeries (lawJet ε N g lam i a) (Phi44Eps.lawSource ε N O i (U' ω a)) fun j => Phi44Eps.lawSource ε N O i (V' j ω a)
  have hf (i : Fin 2) : Integrable (X i) P ∧ (∀ r ∈ Set.Icc a b, Integrable (F i r) P) ∧ IntervalIntegrable (fun r => (∫ ω, F i r ω ∂P) / r) volume a b ∧
      lawJet ε N g lam i b l (Phi44Eps.lawSource ε N O i h₀) (fun j => Phi44Eps.lawSource ε N O i (q j)) = (∫ ω, X i ω ∂P) + ∫ r in a..b, (∫ ω, F i r ω ∂P) / r := hform i
  have hY (r : ℝ) (hr : r ∈ Set.Icc a b) : ∀ᵐ ω ∂P, F 0 r ω - F 1 r ω = twoLawForcing ε N g lam O r (U ω r) (fun j => V j ω r) + twoLawErrorValue ε N g lam O r (U ω r) fun j => V j ω r := by
    filter_upwards [heq, hpt r hr] with ω hω h1
    rw [← (hsub r hr ω h1).2]
    obtain ⟨e1, e2⟩ := hω r hr
    simp only [F, clampLength_eq hr, e1, e2]
  have hstart : ∀ᵐ ω ∂P, X 0 ω - X 1 ω = twoLawValue ε N g lam O a (U ω a) fun j => V j ω a := by
    filter_upwards [heq] with ω hω
    obtain ⟨e1, e2⟩ := hω a haa
    rw [twoLawValue, e1]
    simp only [X, e2]
  have hint (r : ℝ) (hr : r ∈ Set.Icc a b) : ∫ ω, (twoLawForcing ε N g lam O r (U ω r) (fun j => V j ω r) + twoLawErrorValue ε N g lam O r (U ω r) fun j => V j ω r) ∂P = (∫ ω, F 0 r ω ∂P) - ∫ ω, F 1 r ω ∂P := by
    rw [← integral_congr_ae (hY r hr), integral_sub ((hf 0).2.1 r hr) ((hf 1).2.1 r hr)]
  have hdiv (r : ℝ) (hr : r ∈ Set.Icc a b) : lossFactor (fun _ => 0) r b * (∫ ω, (twoLawForcing ε N g lam O r (U ω r) (fun j => V j ω r) + twoLawErrorValue ε N g lam O r (U ω r) fun j => V j ω r) ∂P) / r =
      (∫ ω, F 0 r ω ∂P) / r - (∫ ω, F 1 r ω ∂P) / r := by
    rw [lossFactor_zero, one_mul, hint r hr, sub_div]
  refine ⟨fun r hr => (hpt r hr).mono fun ω h => (hsub r hr ω h).1, ⟨((hf 0).1.sub (hf 1).1).congr hstart, fun r hr => (((hf 0).2.1 r hr).sub ((hf 1).2.1 r hr)).congr (hY r hr), ?_, ?_⟩⟩
  · refine ((hf 0).2.2.1.sub (hf 1).2.2.1).congr fun r hr => ?_
    rw [Set.uIoc_of_le hab] at hr
    exact (hdiv r (Set.Ioc_subset_Icc_self hr)).symm
  · have hbb : b ∈ Set.Icc a b := ⟨hab, le_rfl⟩
    rw [twoLawValue_eq (fun i => lawJet_isSourceJet hε hN haN HL i hbb) hl hsrc hfin, (hf 0).2.2.2, (hf 1).2.2.2, lossFactor_zero, one_mul, ← integral_congr_ae hstart, integral_sub (hf 0).1 (hf 1).1]
    have e : ∫ r in a..b, lossFactor (fun _ => 0) r b * (∫ ω, (twoLawForcing ε N g lam O r (U ω r) (fun j => V j ω r) + twoLawErrorValue ε N g lam O r (U ω r) fun j => V j ω r) ∂P) / r =
        (∫ r in a..b, (∫ ω, F 0 r ω ∂P) / r) - ∫ r in a..b, (∫ ω, F 1 r ω ∂P) / r := by
      rw [← intervalIntegral.integral_sub (hf 0).2.2.1 (hf 1).2.2.1]
      refine intervalIntegral.integral_congr fun r hr => ?_
      rw [Set.uIcc_of_le hab] at hr
      exact hdiv r hr
    rw [e]
    ring

end Phi44Eps.Proofs
