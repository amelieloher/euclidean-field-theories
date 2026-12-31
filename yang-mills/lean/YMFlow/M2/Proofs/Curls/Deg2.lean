module

public import YMFlow.M2.Proofs.Curls.Symb
public import YMFlow.M2.Proofs.Curls.Moment2
public import YMFlow.M2.Proofs.Curls.FormClosed
public import YMFlow.M2.Proofs.Curls.Iter

/-!
# l.curls: the hypotheses of the claim for the chain of a form, and the case of degree two

The chain of a translation invariant form with `‖F‖_ν < ∞` which vanishes on gradients satisfies the
hypotheses of the claim. For degree two, the bound on the symbol makes the first moments of the rows
vanish, so `u_3` vanishes at `k_1 = 0` and the claim holds with `u_4 = 0` (06:419).
-/

public section

noncomputable section

namespace YMFlow.M2.Proofs.Curls

open YMFlow

variable {N : ℕ}

theorem inC_toCh {n : ℕ} {F : Form N (n + 1)} (hF : F.TransInv) {ν : ℝ} (hν : 0 < ν)
    (hfin : F.wnorm ν ≠ ⊤) (hV : F.VanishesOnGrad) (Xs : Fin (n + 1) → Lie N) :
    InC (toCh F Xs) 1 :=
  ⟨good_toCh hF hν hfin Xs, closed_toCh hV Xs, fun s _ => degSupp_toCh F Xs s, degSupp_toCh F Xs _⟩

theorem toCh_two (F : Form N 2) (Xs : Fin 2 → Lie N) (a j : Dir) (y : Pt ℤ) :
    toCh F Xs ![((0 : Pt ℤ), {a}), (y, {j})] = F ![((0 : Pt ℤ), a), (y, j)] Xs := by
  have h := toCh_lc F Xs ![((0 : Pt ℤ), a), (y, j)]
  have he : (fun s => lc ((![((0 : Pt ℤ), a), (y, j)] : Fin 2 → Link ℤ) s)) =
      ![((0 : Pt ℤ), {a}), (y, {j})] := by
    funext s; fin_cases s <;> rfl
  rwa [he] at h

theorem M1_toCh_zero {F : Form N 2} {Xs : Fin 2 → Lie N}
    (hmom : ∀ a j b : Dir, ∑' z : Pt ℤ, ((z b : ℤ) : ℝ) * F ![((0 : Pt ℤ), a), (z, j)] Xs = 0)
    (S0 : Finset Dir) (b : Dir) (T : Finset Dir) :
    M1 b (fun c => toCh F Xs ![((0 : Pt ℤ), S0), c]) T = 0 := by
  unfold M1
  by_cases h0 : ∃ a, S0 = {a}
  · by_cases h1 : ∃ j, T = {j}
    · obtain ⟨a, rfl⟩ := h0
      obtain ⟨j, rfl⟩ := h1
      simp only [toCh_two]
      exact hmom a j b
    · have hz : ∀ y : Pt ℤ, toCh F Xs ![((0 : Pt ℤ), S0), (y, T)] = 0 := fun y => by
        rw [toCh, if_neg]
        intro h
        exact h1 (by simpa using h 1)
      simp [hz]
  · have hz : ∀ y : Pt ℤ, toCh F Xs ![((0 : Pt ℤ), S0), (y, T)] = 0 := fun y => by
      rw [toCh, if_neg]
      intro h
      exact h0 (by simpa using h 0)
    simp [hz]

/-- **The claim for two slots** (06:419), under the bound on the symbol near zero. (The degree is
written `0 + 1 + 1` and the chain has `0 + 2` slots, as in the main proof for `l = 1`.) -/
theorem outC_two {F : Form N (0 + 1 + 1)} (hF : F.TransInv) {ν : ℝ} (hν : 0 < ν)
    (hfin : F.wnorm ν ≠ ⊤) (hV : F.VanishesOnGrad) {C' ρ : ℝ} (hρ : 0 < ρ)
    (hb : ∀ k : Dir → ℝ, kEuc k < ρ → ∀ (v : Fin (0 + 1 + 1) → Dir → ℂ) (Xs : Fin (0 + 1 + 1) → Lie N),
      ‖Form.symbol (l := 0 + 1) F (fun _ => -k) v Xs‖ ≤
        C' * kEuc k ^ 2 * (∏ s, ‖v s‖) * ∏ s, ‖Xs s‖)
    (Xs : Fin (0 + 1 + 1) → Lie N) :
    OutC ((claimG (0 + 1) 1).T (@toCh N (0 + 2) F Xs)) (@toCh N (0 + 2) F Xs) 1 := by
  have hI : InC (@toCh N (0 + 2) F Xs) 1 := inC_toCh hF hν hfin hV Xs
  have hm : ∀ (S0 : Finset Dir) (b : Dir) (T : Finset Dir),
      M1 b (fun c => @toCh N (0 + 2) F Xs ![((0 : Pt ℤ), S0), c]) T = 0 :=
    M1_toCh_zero fun a j b => moment_row_zero hν hfin hρ hb a j b Xs
  exact out_two hI (S1_c3_eq_zero hI hm)

end YMFlow.M2.Proofs.Curls
