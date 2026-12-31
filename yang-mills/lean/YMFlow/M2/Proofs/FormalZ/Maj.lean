module

public import YMFlow.M2.Proofs.FormalZ.Alg
public import YMFlow.Lib.Majorant.Majorant01

/-!
# x.formalz, helper: majorants

The operations of `formalAvgZ` on nonnegative kernels with values in `[0, ∞]` (the sums are always defined and
monotone), and the domination `‖op F‖ₑ ≤ op̄ ‖F‖ₑ`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace YMFlow.M2.Proofs.FormalZ

open YMFlow YMFlow.M2

variable {N : ℕ} {Fi Co : Type}

/-- `𝓜_Y f` majorised. -/
def eMG (G : Fi → Fi → ℝ≥0∞) (S : Fi ⊕ Co → Fi ⊕ Co → ℝ≥0∞) (Y P : Lib.Majorant.EF Fi Co N) : Lib.Majorant.EF Fi Co N := fun d =>
  Lib.Majorant.esym fun s => ∑ a : Fin (d + 1), ∑' t : Fi × Fi × LieIdx N,
    G t.1 t.2.1 * Lib.Majorant.ebracket G S P t.1 t.2.2 a (splitL (p := a) (p' := d - a) (by omega) s) *
      Lib.Majorant.edfine Y t.2.1 t.2.2 (d - a) (splitR (p := a) (p' := d - a) (by omega) s)

/-- The formal average majorised. -/
def eavg (G : Fi → Fi → ℝ≥0∞) (S : Fi ⊕ Co → Fi ⊕ Co → ℝ≥0∞) (SJ : Fi ⊕ Co → Co → ℝ≥0∞) (Y : ℕ → Lib.Majorant.EF Fi Co N) :
    ℕ → Lib.Majorant.EF Fi Co N → (d : ℕ) → Lib.Majorant.EK Co N d
  | 0 => fun P d => Lib.Majorant.esubst SJ (Lib.Majorant.eheat G P d)
  | j + 1 => fun P d s => ∑ i : Fin (j + 1), eavg G S SJ Y (j - i) (eMG G S (Y (i + 1)) P) d s
termination_by j => j

theorem eavg_zero (G : Fi → Fi → ℝ≥0∞) (S : Fi ⊕ Co → Fi ⊕ Co → ℝ≥0∞) (SJ : Fi ⊕ Co → Co → ℝ≥0∞)
    (Y : ℕ → Lib.Majorant.EF Fi Co N) (P : Lib.Majorant.EF Fi Co N) : eavg G S SJ Y 0 P = fun d => Lib.Majorant.esubst SJ (Lib.Majorant.eheat G P d) := by
  rw [eavg]

theorem eavg_succ (G : Fi → Fi → ℝ≥0∞) (S : Fi ⊕ Co → Fi ⊕ Co → ℝ≥0∞) (SJ : Fi ⊕ Co → Co → ℝ≥0∞)
    (Y : ℕ → Lib.Majorant.EF Fi Co N) (j : ℕ) (P : Lib.Majorant.EF Fi Co N) (d : ℕ) (s : Fin d → Co × LieIdx N) :
    eavg G S SJ Y (j + 1) P d s = ∑ i : Fin (j + 1), eavg G S SJ Y (j - i) (eMG G S (Y (i + 1)) P) d s := by
  rw [eavg]

/-! ## Degrees of the majorants -/

theorem eMG_deg (G : Fi → Fi → ℝ≥0∞) (S : Fi ⊕ Co → Fi ⊕ Co → ℝ≥0∞) (Y P : Lib.Majorant.EF Fi Co N) (D i : ℕ)
    (hP : P.DegLE D) (hY : Y.DegLE (i + 3)) : (eMG G S Y P).DegLE (D + i + 1) := by
  intro d hd
  have h0 : (fun s : Fin d → MSlot Fi Co N => ∑ a : Fin (d + 1), ∑' t : Fi × Fi × LieIdx N,
      G t.1 t.2.1 * Lib.Majorant.ebracket G S P t.1 t.2.2 a (splitL (p := a) (p' := d - a) (by omega) s) *
        Lib.Majorant.edfine Y t.2.1 t.2.2 (d - a) (splitR (p := a) (p' := d - a) (by omega) s)) = 0 := by
    funext s
    refine Finset.sum_eq_zero fun a _ => ENNReal.tsum_eq_zero.2 fun t => ?_
    by_cases ha : D ≤ (a : ℕ)
    · have h1 : Lib.Majorant.ebracket G S P t.1 t.2.2 a = 0 := by
        show Lib.Majorant.esubst S (Lib.Majorant.eheat G (Lib.Majorant.edfine P t.1 t.2.2) a) = 0
        rw [Lib.Majorant.eheat_zero_of G _ a (fun e he => Lib.Majorant.edfine_zero_of P _ _ e (hP _ (by omega))),
          Lib.Majorant.esubst_zero]
      simp [h1]
    · have h1 : Lib.Majorant.edfine Y t.2.1 t.2.2 (d - a) = 0 := Lib.Majorant.edfine_zero_of Y _ _ _ (hY _ (by omega))
      simp [h1]
  show Lib.Majorant.esym _ = 0
  rw [h0, Lib.Majorant.esym_zero]

/-! ## Domination -/

variable [DecidableEq Fi] [DecidableEq Co]

theorem MG_le (Γ : Fi → Fi → ℝ) (G : Fi → Fi → ℝ≥0∞) (hG : ∀ x y, ‖Γ x y‖ₑ ≤ G x y) (J : Fi → Co → ℝ)
    (S : Fi ⊕ Co → Fi ⊕ Co → ℝ≥0∞) (hS : Lib.Majorant.SlotDom J S) (Q P : MFam Fi Co N) (Ψ Φ : Lib.Majorant.EF Fi Co N)
    (hQ : ∀ d s, ‖Q d s‖ₑ ≤ Ψ d s) (h : ∀ d s, ‖P d s‖ₑ ≤ Φ d s) (d : ℕ) (s : Fin d → MSlot Fi Co N) :
    ‖MFam.MG Γ J Q P d s‖ₑ ≤ eMG G S Ψ Φ d s := by
  refine Lib.Majorant.msym_le _ _ (fun s => ?_) s
  refine Lib.Majorant.enorm_sum_le_of _ fun a => Lib.Majorant.enorm_tsum_le_of fun t => ?_
  exact Lib.Majorant.enorm_mul_le_of (Lib.Majorant.enorm_mul_le_of (hG _ _) (Lib.Majorant.bracket_le Γ G hG J S hS P Φ h _ _ _ _))
    (Lib.Majorant.dfine_le Q Ψ hQ _ _ _ _)

theorem avg_le (Γ : Fi → Fi → ℝ) (G : Fi → Fi → ℝ≥0∞) (hG : ∀ x y, ‖Γ x y‖ₑ ≤ G x y) (J : Fi → Co → ℝ)
    (S : Fi ⊕ Co → Fi ⊕ Co → ℝ≥0∞) (hS : Lib.Majorant.SlotDom J S) (SJ : Fi ⊕ Co → Co → ℝ≥0∞)
    (hSJ : ∀ u c, ‖slotS J u c‖ₑ ≤ SJ u c) (Y : ℕ → MFam Fi Co N) (Ψ : ℕ → Lib.Majorant.EF Fi Co N)
    (hY : ∀ i d s, ‖Y i d s‖ₑ ≤ Ψ i d s) :
    ∀ j (P : MFam Fi Co N) (Φ : Lib.Majorant.EF Fi Co N), (∀ d s, ‖P d s‖ₑ ≤ Φ d s) →
      ∀ d s, ‖formalAvgZ Γ J Y j P d s‖ₑ ≤ eavg G S SJ Ψ j Φ d s := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro P Φ h d s
  rcases j with _ | j
  · rw [formalAvgZ_zero, eavg_zero]
    exact Lib.Majorant.gaussAvg_le Γ G hG J SJ hSJ P Φ h d s
  · rw [formalAvgZ_succ, eavg_succ, enorm_neg]
    refine Lib.Majorant.enorm_sum_le_of _ fun i => ?_
    exact ih (j - i) (by omega) _ _ (MG_le Γ G hG J S hS _ _ _ _ (hY _) h) d s

end YMFlow.M2.Proofs.FormalZ
