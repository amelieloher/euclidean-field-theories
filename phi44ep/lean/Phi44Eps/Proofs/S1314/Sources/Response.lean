module

public import Phi44Eps.Proofs.S1314.Sources.PairJet
public import Phi44Eps.Statements.S7.FlowStatements
import Phi44Eps.Proofs.Foundations.LogLaplace.Reindex
import Phi44Eps.Proofs.S7.FiniteFlow.Entry
import Phi44Eps.Proofs.S8.Response.Derivatives
import Phi44Eps.Proofs.S8.Response.Window
import Phi44Eps.Proofs.S9.LogZ.Cumulants
import Phi44Eps.Proofs.S9.LogZ.Jet
import Phi44Eps.Proofs.S9.TaylorSeries.Pairing
import Phi44Eps.Proofs.S9.PathPosed.FreeMean
import Phi44Eps.Proofs.S5.Sources.KernelMoments
import Mathlib.Tactic.Linarith

/-!
# The second derivatives at zero source and the response

Paper `paper/phi44eps.tex`, lines 5165–5169 and 5194–5196. At zero source the second derivative of `h ↦ E_h[½⟨φ,Qφ⟩]` at `(0,x)` is the derivative `G_R'(x)` of the two-point function for the insertion of `½⟨φ,Qφ⟩` (Section 8)
(`pairJet_two_eq`). So `∑_x` of it is `χ_R'`, and `θ_R[F_{r,R}] = 1`.
-/

public section

open Finset MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.SourceFlow

open Transfer PathPosed

variable {ε : ℝ} {g : ℝ≥0∞} {lam R : ℝ}

theorem deltas_two (x : Site) : (![Pi.single 0 1, Pi.single x 1] : Fin 2 → Field) = deltas ![0, x] := by
  funext i
  fin_cases i <;> rfl

/-- The second derivatives at zero source are summable. -/
theorem summable_second {T : SourceJet} {p : ℕ} {C : ℝ} (hT : JetBound T 2 4 p C) : Summable fun x : Site => T 2 0 ![Pi.single 0 1, Pi.single x 1] := by
  refine Summable.of_norm_bounded (summable_weight.mul_left (C * (1 : ℝ) ^ p)) fun x => ?_
  have h1 := hT.bound 1 le_rfl 0 (fun y => by simpa using (siteWeight_pos y).le) ![0, x] 0
  have h2 := inv_diam_le_decay4 ![0, x] 1 0
  have e : siteWeight 0 = 1 := by simp [siteWeight, siteNorm_eq]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero] at h1 h2
  simp only [e, one_pow, one_mul, mul_one] at h1 ⊢
  rw [deltas_two]
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (by simpa using hT.nonneg))

/-- The cumulants with one product at zero source, for two points. -/
private theorem pairCum_two {μ : Measure Field} (hμ : HasExpMoments μ) (h0 : ∀ y : Site, ∫ φ, φ y ∂μ = 0) (x : Fin 2 → Site) (a b : Site) :
    pairCum μ a b (deltas x) = insertionPairs μ x a b - signedCumulant μ (attachSite (attachSite x a) b) := by
  have hx (i : Fin 2) : (deltas x i).support.Finite := finite_support_single _
  have hp (y : Site) : fieldPairing (Pi.single y 1 : Field) = fun φ => φ y := funext fun φ => LogZ.fieldPairing_single y φ
  have h1 (I : Finset (Fin 2)) (c : Site) : logZDeriv μ (subfamilySnoc (deltas x) I (Pi.single c 1)) = jointCumulant μ fun (o : Option I) φ => φ (attachSite (fun i : I => x i) c o) := by
    rw [LogZ.logZDeriv_subfamilySnoc]
    refine congrArg _ (funext fun o => ?_)
    rcases o with _ | i
    · exact hp c
    · exact hp _
  have h2 : logZDeriv μ (Fin.snoc (α := fun _ => Field) (Fin.snoc (α := fun _ => Field) (deltas x) (Pi.single a 1)) (Pi.single b 1)) = -signedCumulant μ (attachSite (attachSite x a) b) := by
    have e : Fintype.card (Option (Option (Fin 2))) / 2 - 1 = 1 := by simp
    rw [signedCumulant, e, pow_one, neg_mul, one_mul, neg_neg, LogZ.logZDeriv_snoc, ← LogLaplace.jointCumulant_equiv μ (Equiv.optionCongr (finSuccEquivLast (n := 2)).symm)]
    refine congrArg _ (funext fun o => ?_)
    rcases o with _ | _ | i
    · exact hp b
    · change fieldPairing ((Fin.snoc (α := fun _ => Field) (deltas x) (Pi.single a 1) : Fin (2 + 1) → Field) (finSuccEquivLast.symm none)) = fun φ => φ a
      rw [finSuccEquivLast_symm_none, Fin.snoc_last, hp a]
    · change fieldPairing ((Fin.snoc (α := fun _ => Field) (deltas x) (Pi.single a 1) : Fin (2 + 1) → Field) (finSuccEquivLast.symm (some i))) = fun φ => φ (x i)
      rw [finSuccEquivLast_symm_some, Fin.snoc_castSucc]
      exact hp (x i)
  have h3 (c : Site) : logZDeriv μ (subfamilySnoc (deltas x) ∅ (Pi.single c 1)) = 0 := by
    have hodd : Odd (Fintype.card (Option (∅ : Finset (Fin 2)))) := by simp
    rw [h1]
    refine FiniteFlow.jointCumulant_eq_zero_of_odd μ _ (fun B hB => ?_) hodd
    have hB' : B = {none} := by
      refine eq_singleton_iff_unique_mem.2 ⟨?_, fun o _ => ?_⟩
      · obtain ⟨o, ho⟩ := card_pos.1 hB.pos
        rcases o with _ | i
        · exact ho
        · exact absurd i.2 (notMem_empty _)
      · rcases o with _ | i
        · rfl
        · exact absurd i.2 (notMem_empty _)
    rw [hB']
    simpa [attachSite] using h0 c
  rw [pairCum_eq hμ hx, h2, insertionPairs, sum_filter, sub_eq_neg_add]
  refine congrArg _ (sum_congr rfl fun I _ => ?_)
  split_ifs with hI
  · have hc : #I = 1 := by
      have := card_le_univ I
      rw [Fintype.card_fin] at this
      obtain ⟨k, hk⟩ := hI
      omega
    have hc' : #Iᶜ = 1 := by rw [card_compl, Fintype.card_fin, hc]
    have s1 (J : Finset (Fin 2)) (hJ : #J = 1) (c : Site) : signedCumulant μ (attachSite (fun i : J => x i) c) = jointCumulant μ fun (o : Option J) φ => φ (attachSite (fun i : J => x i) c o) := by
      have e : Fintype.card (Option J) / 2 - 1 = 0 := by rw [Fintype.card_option, Fintype.card_coe, hJ]
      rw [signedCumulant, e, pow_zero, one_mul]
    rw [h1, h1, s1 I hc, s1 Iᶜ hc']
  · by_cases h4 : I = ∅
    · rw [h4, h3, zero_mul]
    · have h5 : Iᶜ = ∅ := by
        have := card_le_univ I
        have h6 := card_pos.2 (nonempty_iff_ne_empty.2 h4)
        rw [Fintype.card_fin] at this
        rw [Nat.not_odd_iff_even] at hI
        obtain ⟨k, hk⟩ := hI
        rw [← card_eq_zero, card_compl, Fintype.card_fin]
        omega
      have h6 (J : Finset (Fin 2)) (hJ : J = ∅) (c : Site) : logZDeriv μ (subfamilySnoc (deltas x) J (Pi.single c 1)) = 0 := by
        subst hJ
        exact h3 c
      rw [h6 _ h5, mul_zero]

theorem integral_spin_eq_zero (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) (hR : 0 < R) (y : Site) : ∫ φ, φ y ∂cutLaw ε g lam R 0 = 0 := by
  have hJ := Sources.isInteractionKernel_cut hε lam (ENNReal.ofReal_pos.2 hR)
  have eK : cutKernelTop ε (ENNReal.ofReal R) = cutKernel ε R := by simp [cutKernelTop, ENNReal.toReal_ofReal hR.le]
  rw [eK] at hJ
  exact fieldMean_zero hgb hJ y

/-- **The second derivative at zero source is the derivative of the two-point function** for the insertion of `½⟨φ,Qφ⟩`. -/
theorem pairJet_two_eq (hp : IsFlowParam ε g lam) {Q : Site → ℝ} (hQ : IsInsertion Q) (hd : DecaysExponentially Q) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤) (x : Site) :
    pairJet Q (cutLaw ε g lam R) 2 0 ![Pi.single 0 1, Pi.single x 1] = insertedCumulant ε g lam R Q (![0, x] : Fin 2 → Site) := by
  have hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5) := ⟨hp.1, hp.2.1.trans (by norm_num)⟩
  have h1 := (InsertionResponse.dSum_eq (n := 1) (W := fun _ => 1) hp hQ hd hR hχ le_rfl).1 ![0, x]
  refine Eq.trans ?_ h1.symm
  have hz : IsSource 0 := ⟨0, fun y => by simp⟩
  rw [deltas_two, pairJet, insertionDeriv]
  refine congrArg _ (tsum_congr fun p => ?_)
  rw [pairTerm, pairCum_two (LogZ.cutLaw_exists hε hp.2.2 hR hχ hz).2 (integral_spin_eq_zero hε hp.2.2 hR)]

end Phi44Eps.Proofs.SourceFlow
