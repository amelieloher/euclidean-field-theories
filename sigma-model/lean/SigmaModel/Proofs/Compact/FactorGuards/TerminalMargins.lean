module

public import SigmaModel.Statements.Compact.Tests
public import SigmaModel.Proofs.Compact.Truncation.RadialSums

/-!
# CompactTerminalMargins (P2:L1463–1469)
The weighted energy bound uses the total exponential bond mass.
-/

public section

open SigmaModel.Compact

namespace SigmaModel

private theorem terminal_energy_bound {R n : ℕ} [NeZero R] (d : Tests) (hd : d.Valid)
    (q : Config (Site R R) n) (s : ℝ) (h : ∀ e, chord q e ≤ s) (x : Site R R) :
    weightedEnergy d.rate q x ≤ 96 * d.rate⁻¹ ^ 2 * s ^ p := by
  have hr : 0 < d.rate := hd.2.2.2.2.2.2.2.2.1
  have hr' : d.rate < 1 := hd.2.2.2.2.2.2.2.2.2.1
  obtain ⟨hs, hm⟩ := exp_shell_mass hr hr'
  have hmass := bond_radial_sum x (fun j => Real.exp (-d.rate * j))
    (fun _ => Real.exp_nonneg _) hs
  unfold weightedEnergy
  calc
    _ ≤ ∑ e : Bond R, Real.exp (-d.rate * bondDistance x e) * s ^ p :=
      Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (norm_nonneg _) (h e) (by norm_num [p])) (Real.exp_nonneg _)
    _ = (∑ e : Bond R, Real.exp (-d.rate * bondDistance x e)) * s ^ p := by
      rw [Finset.sum_mul]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (by
        exact (norm_nonneg _).trans (h (0, 0))) _)
      linarith

private theorem terminal_cutoff_one {R n : ℕ} [NeZero R] (d : Tests) (hd : d.Valid)
    (q : Config (Site R R) n) (x : Site R R) (h : weightedEnergy d.rate q x < d.T / 2) :
    d.χ q x = 1 := by
  have hT : 0 < d.T := hd.2.2.2.2.2.2.2.1
  have hz : d.Ezero q x ≤ weightedEnergy d.rate q x := by
    unfold Tests.Ezero weightedEnergy
    refine Finset.sum_le_sum fun e _ => ?_
    have hpos : 0 ≤ Real.exp (-d.rate * bondDistance x e) * chord q e ^ p := by
      exact mul_nonneg (Real.exp_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)
    split_ifs
    · exact mul_le_of_le_one_right hpos (by linarith [(d.chordCut.bounds (chord q e)).1])
    · exact hpos
  exact d.cut.one _ ((div_le_iff₀ hT).mpr (by linarith))

private theorem terminal_pass_chord {R n : ℕ} (d : Tests) (hd : d.Valid)
    (a₂ a₃ : ℝ) (ha₂ : 8 < a₂) (ha₃ : 3 * a₂ ≤ a₃)
    (q : Config (Site R R) n) (f : PassProfile 1 2) (e : Bond R)
    (he : 0 < terminalPass d.mesh 8 a₂ f q e) :
    chord q e < a₃ / d.mesh := by
  have hm : 0 < (d.mesh : ℝ) := by exact_mod_cast hd.2.2.2.2.2.2.2.2.2.2.2.2.1
  unfold terminalPass at he
  dsimp only at he
  let a : ℝ := if (if e.2 = 0 then e.1.2.val else e.1.1.val) ∈ terminalAxis d.mesh R
    then 8 else a₂
  change 0 < f.f (d.mesh * chord q e / a) at he
  have ha : 0 < a ∧ a ≤ a₂ := by dsimp [a]; split_ifs <;> constructor <;> linarith
  have hc : (d.mesh : ℝ) * chord q e / a < 2 := by
    by_contra! h
    rw [f.zero _ h] at he
    exact (lt_irrefl _ he)
  have hca := (div_lt_iff₀ ha.1).mp hc
  apply (lt_div_iff₀ hm).mpr
  linarith

theorem CompactTerminalMargins.proof : CompactTerminalMargins.Stmt := by
  refine ⟨96, by norm_num, ?_⟩
  intro d hd a₂ a₃ ha₂ ha₃ hsmall R n _ _ _ q
  have hmargin (h : ∀ e : Bond R, chord q e ≤ a₃ / d.mesh) :
      Ecut d.rate q < d.T / 2 ∧ ∀ x, d.χ q x = 1 := by
    have hx (x : Site R R) := (terminal_energy_bound d hd q _ h x).trans_lt hsmall
    refine ⟨?_, fun x => terminal_cutoff_one d hd q x (hx x)⟩
    have : Nonempty (Site R R) := ⟨0⟩
    obtain ⟨x, hxeq⟩ := exists_eq_ciSup_of_finite (f := weightedEnergy d.rate q)
    unfold Ecut
    rw [← hxeq]
    exact hx x
  refine ⟨hmargin, ?_⟩
  intro f hf
  have he (e : Bond R) := terminal_pass_chord d hd a₂ a₃ ha₂ ha₃ q f e (hf e)
  exact ⟨he, hmargin (fun e => (he e).le)⟩

end SigmaModel
