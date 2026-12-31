module

public import YMFlow.M2.Statements.Linear
public import YMFlow.M2.Proofs.Curls.Deg2
public import YMFlow.M2.Proofs.Curls.Fact
public import YMFlow.M2.Proofs.Curls.PhiNorm

/-!
# l.curls (Lemma 6.8): factorisation through the curl

The map `Φ` is `phi`: for fixed elements `X_s` of the Lie algebra, the form `F` is a chain of cubes
(`toCh`), the construction of 06:383-422 (`mainG`: the claim `claimG`, then the homotopies of the
slots before the last) acts on it by linear operators in position space, and `𝓕(p_1,…,p_l)[Xs]` is its
value at the cubes of the plaquettes. The boundaries in all slots give back `F` (`main_spec`), which is
the factorisation (`factorises`); the majorant of the construction bounds the norm (`wnorm_phi_le`).
For degree two the bound on the symbol (given, or from x.quadeven for forms invariant under `x ↦ -x`)
makes the first moments vanish, which is the step 06:419 (`outC_two`).
-/

public section

namespace YMFlow.M2.Proofs.Curls

open YMFlow

/-- **Lemma l.curls.** -/
theorem proof : (∀ (N : ℕ), _root_.YMFlow.M2.QuadForm.Stmt N) →
    (∀ (N : ℕ), _root_.YMFlow.M2.QuadEven.Stmt N) → _root_.YMFlow.M2.Curls.Stmt := by
  intro _ hQE l hl
  obtain ⟨k, rfl⟩ : ∃ k, l = k + 1 := ⟨l - 1, by omega⟩
  refine ⟨fun N => phi N k, fun ν hν => ?_⟩
  obtain ⟨ν', hν', C, hC, hMB⟩ := (mainG k).ok.2.2 ν hν
  refine ⟨ν', (C * 4).toReal + 1, hν', by positivity, fun N F hF hfin hV h2 => ?_⟩
  have hout : ∀ Xs, OutC ((claimG (k + 1) 1).T (@toCh N (k + 2) F Xs)) (@toCh N (k + 2) F Xs) 1 := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · obtain ⟨C', ρ, hρ, hb⟩ : ∃ C' ρ : ℝ, 0 < ρ ∧ ∀ k : Dir → ℝ, kEuc k < ρ →
          ∀ (v : Fin (0 + 1 + 1) → Dir → ℂ) (Xs : Fin (0 + 1 + 1) → Lie N),
            ‖Form.symbol F (fun _ => -k) v Xs‖ ≤
              C' * kEuc k ^ 2 * (∏ s, ‖v s‖) * ∏ s, ‖Xs s‖ := by
        rcases h2 rfl with hpull | hb
        · obtain ⟨C₀, hC₀⟩ := hQE N F hF hV hpull (Or.inl ⟨ν, hν, hfin⟩)
          exact ⟨C₀, 1, one_pos, fun k _ v Xs => hC₀ k v Xs⟩
        · exact hb
      exact outC_two hF hν hfin hV hρ hb
    · intro Xs
      have hI : InC (@toCh N (k + 2) F Xs) 1 := inC_toCh hF hν hfin hV Xs
      exact out_big hk hI
  have g2 : ∀ Xs, Good (@toCh N (k + 2) F Xs) := fun Xs => good_toCh hF hν hfin Xs
  have hmain : ∀ Xs, bdS (Fin.last (k + 1)) (bdUp k (k + 1) ((mainG k).T (@toCh N (k + 2) F Xs))) =
      @toCh N (k + 2) F Xs := fun Xs => (main_spec (g2 Xs) (hout Xs)).1
  refine ⟨phi_transInv hF hν hfin, factorises F hmain, ?_, phi_conjInv⟩
  calc (phi N k F).wnorm ν' ≤ C * 4 * F.wnorm ν := wnorm_phi_le hF hMB
    _ ≤ ENNReal.ofReal ((C * 4).toReal + 1) * F.wnorm ν := by
      refine mul_le_mul' ?_ le_rfl
      rw [← ENNReal.ofReal_toReal (ENNReal.mul_ne_top hC ENNReal.ofNat_ne_top)]
      exact ENNReal.ofReal_le_ofReal (by rw [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]; linarith)

end YMFlow.M2.Proofs.Curls
