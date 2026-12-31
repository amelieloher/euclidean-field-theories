module

public import YMFlow.M2.Proofs.PertStep.Step
import YMFlow.Lib.Laplace.Laplace06
import YMFlow.Lib.Misc.Misc14
import YMFlow.Lib.OneStep.OneStep02
import YMFlow.Lib.Resolvent.Resolvent03
import YMFlow.Lib.Taylor.Taylor32

/-!
# x.pertstep, helper: the end of Step 2

The local actions `W'_h` with the derivatives `F_h` (`StepF`) at a common rate `min(c_K, c'_h)` and common
constants (`lowerLA`) satisfy (e.change) by construction, hence (iii) by Step 1, and (ii) at the level `m+1`:
`D²W'_0(1) = G'_{0,2} = K_{m+1} ⊗ ⟨,⟩`, `π(W'_0) = π(K_{m+1}) = 1`, `π(W'_h) = π(F_{h,2}) = 0`, and the
bounds of `SecondDerivBounds` from l.km.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.PertStep

open YMFlow

variable {N : ℕ} {ε : ℝ}

/-- A common rate and common constants. -/
theorem exists_common {q : ℕ} (cK : ℝ) (hcK : 0 < cK) (ws : Fin (q + 1) → LA N) :
    ∃ (c' : ℝ) (Cj' : ℕ → ℝ) (W' : Fin (q + 1) → LocalAction N c' Cj'),
      c' ≤ cK ∧ ∀ h, (W' h).a = (ws h).2.2.a := by
  have hc' : 0 < min cK (Finset.univ.inf' Finset.univ_nonempty fun h => (ws h).1) :=
    lt_min hcK ((Finset.lt_inf'_iff _).2 fun h _ => (ws h).2.2.c_pos)
  exact ⟨_, fun j => ∑ h, max ((ws h).2.1 j) 0, fun h => Lib.Misc.lowerLA (ws h).2.2 _ hc'
    ((min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ h))) fun j =>
      (le_max_left _ _).trans (Finset.single_le_sum (f := fun h => max ((ws h).2.1 j) 0)
        (fun _ _ => le_max_right _ _) (Finset.mem_univ h)), min_le_left _ _, fun _ => rfl⟩

/-- (ii) at the level `m+1` and (iii). -/
theorem assemble {K : Construction N ε} (hO : Output.Stmt N ε K) (hJ : JetForm.Stmt N)
    (hGB : GraphsBound.Stmt N ε K) (hD : DerivNorm.Stmt N) {q m : ℕ} {c : ℝ} {Cj : ℕ → ℝ}
    {W : Fin (q + 1) → LocalAction N c Cj} (hL : PertLevel K q m W) (H : HaarChart N) {a : ℕ → ℝ}
    {Gp : ℕ → (l : ℕ) → Form N l}
    (hGp : ∀ h l, GprimeZ K H q (Kseq K.params m) (actionForms W) h l = Gp h l) {cK νK : ℝ}
    (hcl1 : InClass cK νK (Kseq K.params (m + 1))) (hM1 : (Kseq K.params (m + 1)).HasMaxwell 1)
    (hmax : ∀ h ≤ q, (M2.QuadForm.formKern (recF Gp (coupCoeff q a) h 2)).HasMaxwell
      (if h = 0 then 1 else 0))
    {c' : ℝ} {Cj' : ℕ → ℝ} (W' : Fin (q + 1) → LocalAction N c' Cj') (hc' : c' ≤ cK)
    (hcov : ∀ (h : Fin (q + 1)) (l : ℕ) (hl : 1 ≤ l), 2 ≤ l → l + 2 * (h : ℕ) ≤ 2 * q + 3 →
      coverForm (W' h).a l hl = recF Gp (coupCoeff q a) h l) :
    PertLevel K q (m + 1) W' ∧ Reproduces K q W a W' := by
  have hF02 : recF Gp (coupCoeff q a) 0 2 = CKern.toForm (primeCoord (Kseq K.params (m + 1)) 2) := by
    rw [recF_eq, Finset.sum_range_zero, sub_zero, ← hGp, gprime_zero_two]
    rfl
  have hess : ∀ e e' X Y, (W' 0).hessian e e' X Y = Kseq K.params (m + 1) e e' * inner ℝ X Y := by
    intro e e' X Y
    rw [Lib.Taylor.hessian_eq_coverForm, hcov 0 2 one_le_two le_rfl (by rw [Fin.val_zero]; omega), Fin.val_zero,
      hF02, Lib.OneStep.toForm_prime_apply]
    rfl
  have hk' : (W' 0).kernel = Kseq K.params (m + 1) := Lib.Resolvent.kernel_eq_of_hessian K.two_le_N _ _ hess
  refine ⟨⟨hess, ?_, fun h hh => ?_, secondDerivBounds_of (W' 0).toLocalTerms hk' hcl1 hc' hM1⟩, ?_⟩
  · show (W' 0).kernel.HasMaxwell 1
    rw [hk']
    exact hM1
  · show (W' h).kernel.HasMaxwell 0
    rw [Lib.Laplace.kernel_eq_formKern, hcov h 2 one_le_two le_rfl (by have := h.isLt; omega)]
    have := hmax h (by have := h.isLt; omega)
    rwa [if_neg hh] at this
  · refine (partChange hO hJ hGB hD q c Cj W (Kseq K.params m) hL.1 hL.2.2.2 (actionForms W)
      (fun _ _ _ _ => rfl) a c' Cj' W' H).2 fun h l hl hw => ?_
    rw [hGp]
    refine (recF_change Gp (coupCoeff q a) (hJ.2.2.1 q a) h l).trans
      (Finset.sum_congr rfl fun i hi => ?_)
    rw [Finset.mem_range] at hi
    rw [Lib.Misc.actionForms_eq W' (show h - i < q + 1 by omega) (by omega),
      hcov ⟨h - i, by omega⟩ l _ hl (by simp only; omega)]

/-- **Step 2** (`PartStep`). -/
theorem partStep {K : Construction N ε} (hLap : Laplace.Stmt N ε K) (hGB : GraphsBound.Stmt N ε K)
    (hO : Output.Stmt N ε K) (hA : Actions.Stmt N) (hQ : M2.QuadForm.Stmt N)
    (hGD : GaugeDiff.Stmt N) (hJ : JetForm.Stmt N) (hKm : KmAll.Stmt N ε K)
    (hD : DerivNorm.Stmt N) : _root_.YMFlow.M2.PertStep.PartStep N ε K := by
  intro q m _ c Cj W hL
  obtain ⟨H⟩ := exists_chart hLap
  obtain ⟨cK, νK, CK, hcK, hcK1, hνK, -, hbody, -⟩ := hKm.2.2
  have hk : (W 0).kernel = Kseq K.params m := Lib.Resolvent.kernel_eq_of_hessian K.two_le_N _ _ hL.1
  obtain ⟨η, ν₀, hη, hη1, hν₀, hcl, hin⟩ := inputs hD hGD.1 hcK hcK1 hνK (hbody m 0).1.2.1 W
  obtain ⟨ν₁, hν₁, hgood⟩ :=
    gp_good hO hGB H W hL.2.2.2 hk hη hη1 hν₀ hcl hin hνK (hbody (m + 1) 0).1.2.1
  have hII := fun h n hn => hO.2.2 q c Cj W hL.2.2.2 H h n hn
  have hG1 := (hO.2.1 q c Cj W hL.2.2.2 H).2
  rw [hk] at hII hG1
  obtain ⟨a, ha⟩ := gp_maxwell (Gp := fun h l => GprimeZ K H q (Kseq K.params m) (actionForms W) h l)
    hQ hν₁ hgood fun h => (hII h 1 le_rfl).2
  have h0 : (M2.QuadForm.formKern (GprimeZ K H q (Kseq K.params m) (actionForms W) 0 2)).HasMaxwell 1 := by
    rw [gprime_zero_two, formKern_prime K.two_le_N]
    exact (hbody (m + 1) 0).1.2.2.2.2.2.2.1
  have hmax := maxwell_recF (Gp := fun h l => GprimeZ K H q (Kseq K.params m) (actionForms W) h l)
    hJ.2.2 h0 ha
  have hex := exists_recF_actions hD hA hGD.1 hν₁ (coupCoeff q a) hgood
    (fun h n hn => (hII h n hn).1) hG1
  have hex' : ∀ h : Fin (q + 1), ∃ w : LA N, CoverGood q
      (recF (fun h l => GprimeZ K H q (Kseq K.params m) (actionForms W) h l) (coupCoeff q a)) h w :=
    fun h => hex h (by have := h.isLt; omega)
  choose ws hws using hex'
  obtain ⟨c', Cj', W', hc'K, hWa⟩ := exists_common cK hcK ws
  exact ⟨a, c', Cj', W', assemble hO hJ hGB hD hL H (fun _ _ => rfl) (hbody (m + 1) 0).1.2.1
    (hbody (m + 1) 0).1.2.2.2.2.2.2.1 hmax W' hc'K fun h l hl h2 hw => by
      rw [hWa h]
      exact hws h l hl h2 hw⟩

end YMFlow.M2.Proofs.PertStep
