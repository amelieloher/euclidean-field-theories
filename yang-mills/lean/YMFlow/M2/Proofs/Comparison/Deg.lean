module

public import YMFlow.Paper.Defs.S8
import YMFlow.Lib.Ward.Ward01

/-!
# p.comparison: the degrees of the heat recursion

The seeds `heatSeed` vanish off the degrees `d ≤ j + 2` with `d ≡ j mod 2`; so do the kernels `U_{j,k,d}` of
the heat recursion and the outputs `heatOut j d`. Used for the clause `PolyDerivSummable` of p.comparison at
every degree `d` (the degrees outside the range give the zero kernel).
-/

public section

noncomputable section

namespace YMFlow.M2.Proofs.Comparison

variable {N : ℕ} {Fi Co : Type}

/-- A degree off the range of the weight `j`. -/
def BadDeg (j d : ℕ) : Prop := j + 2 < d ∨ (j + 2 - d) % 2 ≠ 0

theorem badDeg_iff {j d : ℕ} : BadDeg j d ↔ j + 2 < d ∨ (j + 2 - d) % 2 ≠ 0 := Iff.rfl

theorem badDeg_add_two {j d : ℕ} (h : BadDeg j d) : BadDeg j (d + 2) := by
  unfold BadDeg at *
  omega

theorem heatSeed_deg [DecidableEq Fi] [DecidableEq Co] (q : ℕ) (g : Co → (Fi ⊕ Co → Lie N) → ℝ)
    (lu : Lie N → ℝ) (G : ℕ → (l : ℕ) → (Fin l → Fi × LieIdx N) → ℝ) {j d : ℕ} (h : BadDeg j d) :
    heatSeed q g lu G j d = 0 := by
  unfold BadDeg at h
  funext s
  simp only [heatSeed, Pi.zero_apply]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  simp

theorem bilin_zero_left (Γ : Fi → Fi → ℝ) {p p' d : ℕ} (h : p + p' = d) (G : MKern Fi Co N (p' + 1)) :
    MKern.bilin Γ h (0 : MKern Fi Co N (p + 1)) G = 0 := by
  funext s
  simp [MKern.bilin, MKern.sym, MKern.join, joinTerm]

theorem bilin_zero_right (Γ : Fi → Fi → ℝ) {p p' d : ℕ} (h : p + p' = d) (F : MKern Fi Co N (p + 1)) :
    MKern.bilin Γ h F (0 : MKern Fi Co N (p' + 1)) = 0 := by
  funext s
  simp [MKern.bilin, MKern.sym, MKern.join, joinTerm]

/-- The kernels of the heat recursion vanish off the degrees of their weight. -/
theorem heatU_deg (Γ : Fi → Fi → ℝ) (Y : ℕ → (d : ℕ) → MKern Fi Co N d)
    (hY : ∀ j, 1 ≤ j → ∀ d, BadDeg j d → Y j d = 0) :
    ∀ j, 1 ≤ j → ∀ k d, BadDeg j d → heatU Γ Y j k d = 0 := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ihj =>
  intro hj k
  induction k with
  | zero =>
    intro d hd
    rw [heatU]
    simp only [heatStep]
    split_ifs
    · rfl
    · rw [hY j hj d hd]
      funext s
      simp [MKern.sym]
  | succ k ihk =>
    intro d hd
    rw [heatU]
    funext s
    simp only [heatStep]
    split_ifs
    · rfl
    · have h1 : heatStep Γ Y j (fun i _ => heatU Γ Y i) k (d + 2) = 0 := by
        have := ihk (d + 2) (badDeg_add_two hd)
        rwa [heatU] at this
      have h2 : heatQuad Γ j (fun i _ => heatU Γ Y i) k d s = 0 := by
        unfold heatQuad
        refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun a _ =>
          Finset.sum_eq_zero fun p _ => ?_
        split_ifs with hi
        · have hp := p.isLt
          by_cases hbad : BadDeg i (p + 1)
          · beta_reduce
            rw [ihj i i.isLt hi a (p + 1) hbad, bilin_zero_left]
            rfl
          · have hbad' : BadDeg (j - i) (d - p + 1) := by
              unfold BadDeg at hbad hd ⊢
              have := i.isLt
              omega
            beta_reduce
            rw [ihj (j - i) (by omega) (by omega) (k - a) (d - p + 1) hbad', bilin_zero_right]
            rfl
        · rfl
      rw [h1, Lib.Ward.lap_zero, h2]
      simp

/-- The outputs of the heat recursion vanish off the degrees of their weight. -/
theorem heatOut_deg [DecidableEq Co] (Γ : Fi → Fi → ℝ) (J : Fi → Co → ℝ)
    (Y : ℕ → (d : ℕ) → MKern Fi Co N d)
    (hY : ∀ j, 1 ≤ j → ∀ d, BadDeg j d → Y j d = 0) {j d : ℕ} (hj : 1 ≤ j) (hd : BadDeg j d) :
    heatOut Γ J Y j d = 0 := by
  funext s
  simp only [heatOut, Pi.zero_apply]
  rw [Finset.sum_eq_zero fun k _ => by
    rw [heatU_deg Γ Y hY j hj k d hd]; simp [MKern.substJ, substTerm]]
  simp

end YMFlow.M2.Proofs.Comparison
