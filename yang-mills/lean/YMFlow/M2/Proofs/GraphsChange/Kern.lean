module

public import YMFlow.M2.Statements.Common
public import YMFlow.M2.Proofs.GraphsChange.Dep
import YMFlow.Lib.Gaussian.Gaussian02

/-!
# GraphsChange: `Sym` and `S_J` on the seed term of an input form

`heatU` at time `0` is `Sym` of the seed; `Sym` and `S_J` are linear (the latter under absolute convergence); `Sym`
fixes the fine kernel of a symmetric form; `S_J` of the fine kernel of a form `F` is `J^*F` at basis vectors.
-/

public section

noncomputable section

namespace YMFlow.M2.Proofs.GraphsChange

open YMFlow YMFlow.M2 Function

variable {N : ℕ} {ε : ℝ} {Fi Co : Type}

theorem heatU_zero (Γ : Fi → Fi → ℝ) (Y : ℕ → (d : ℕ) → MKern Fi Co N d) (j d : ℕ) (hd : d ≠ 0) :
    heatU Γ Y j 0 d = (Y j d).sym := by
  rw [Lib.Gaussian.heatU_eq]
  simp only [heatStep, if_neg hd]

theorem sym_congr_add {d : ℕ} {F A B : MKern Fi Co N d} (c : ℝ) (h : ∀ t, F t = A t + c * B t)
    (s : Fin d → MSlot Fi Co N) : F.sym s = A.sym s + c * B.sym s := by
  unfold MKern.sym
  simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

theorem sym_fineSlots [DecidableEq Co] {b l : ℕ} {F : Form N l} (hF : F.IsSymm) :
    (fineSlots (Co := Co) (F.fineCoordZ b)).sym = fineSlots (Co := Co) (F.fineCoordZ b) := by
  funext s
  have hσ : ∀ σ : Equiv.Perm (Fin l),
      fineSlots (Co := Co) (F.fineCoordZ b) (s ∘ σ) = fineSlots (Co := Co) (F.fineCoordZ b) s := by
    intro σ
    unfold fineSlots
    by_cases h : ∀ i, (s i).1.isLeft = true
    · have h' : ∀ i, ((s ∘ σ) i).1.isLeft = true := fun i => h (σ i)
      rw [dif_pos h, dif_pos h']
      unfold Form.fineCoordZ
      exact hF σ (fun i => ((s i).1.getLeft (h i)).1) (fun i => lieBasis N (s i).2)
    · have h' : ¬ ∀ i, ((s ∘ σ) i).1.isLeft = true := fun h' => h fun i => by
        simpa using h' (σ.symm i)
      rw [dif_neg h, dif_neg h']
  unfold MKern.sym
  simp only [hσ, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  have : (l.factorial : ℝ) ≠ 0 := by positivity
  field_simp

variable [DecidableEq Co]

theorem substJ_congr_add (J : Fi → Co → ℝ) {d : ℕ} {F A B : MKern Fi Co N d} (c : ℝ)
    (h : ∀ t, F t = A t + c * B t) (s : Fin d → Co × LieIdx N) (hA : A.SubstSummable J s)
    (hB : B.SubstSummable J s) : F.substJ J s = A.substJ J s + c * B.substJ J s := by
  unfold MKern.substJ
  have he : ∀ e, substTerm J F s e = substTerm J A s e + c * substTerm J B s e := by
    intro e
    unfold substTerm
    rw [h]
    ring
  rw [tsum_congr he, Summable.tsum_add hA.of_abs (hB.of_abs.mul_left c), tsum_mul_left]

theorem substSummable_of_add (J : Fi → Co → ℝ) {d : ℕ} {F A B : MKern Fi Co N d} {c : ℝ} (hc : c ≠ 0)
    (h : ∀ t, F t = A t + c * B t) (s : Fin d → Co × LieIdx N) (hF : F.SubstSummable J s)
    (hA : A.SubstSummable J s) : B.SubstSummable J s := by
  have key : ∀ P a b' : ℝ, |P * b'| = |c|⁻¹ * |P * (a + c * b') - P * a| := fun P a b' => by
    rw [show P * (a + c * b') - P * a = c * (P * b') by ring, abs_mul c, ← mul_assoc,
      inv_mul_cancel₀ (abs_pos.2 hc).ne', one_mul]
  have he : ∀ e, |substTerm J B s e| = |c|⁻¹ * |substTerm J F s e - substTerm J A s e| := by
    intro e
    unfold substTerm
    rw [h]
    exact key _ _ _
  unfold MKern.SubstSummable
  simp only [he]
  refine Summable.mul_left _ (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun e => abs_sub _ _)
    (hF.add hA))

end YMFlow.M2.Proofs.GraphsChange
