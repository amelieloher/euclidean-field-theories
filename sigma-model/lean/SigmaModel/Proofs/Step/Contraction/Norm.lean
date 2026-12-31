module

public import SigmaModel.Proofs.Step.Contraction.Long

/-! Combine the gathered ball and the outside-ball budget, L1883–L1893. -/

public section

namespace SigmaModel.Contraction

open Classical

variable {𝕜 G G' : Type} [RCLike 𝕜] [AddCommGroup G] [AddCommGroup G'] {n : ℕ}
  {X : StepOn 𝕜 n G G'} {r : ℕ} {δ C : ℝ} {m : ℕ}
  {s A B : ℝ} (I : InputBudget X r δ C m) (L : LongBudget X C m s A)

include I L in
theorem transfer_norm (hB : 0 ≤ B)
    (hball : ∀ Y : G', X.T'.JetLe r X.u' Y (X.T'.bondsIn (X.T'.ball X.M' Y))
      (X.transfer Y (X.T'.ball X.M' Y) (X.T'.bondsIn (X.T'.ball X.M' Y)))
      (441 * (A + B) / (X.g.side : ℝ)^2 * δ)) :
    X.transfer.NormLe X.T' r X.M' X.u' s
      (441 * (Real.exp (2*s) * (A + B) + A) / (X.g.side : ℝ)^2 * δ) := by
  let K := 441 * (A + B) / (X.g.side : ℝ)^2 * δ
  let ball (Y : G') := (X.T'.ball X.M' Y, X.T'.bondsIn (X.T'.ball X.M' Y))
  let mass (Y : G') (P : Finset G') :=
    A / (X.g.side : ℝ)^4 * ∑ x ∈ X.sites {Y}, ∑ k ∈ regionKeys X x P, I.mass x k
  let N (Y : G') (P : Finset G') (E : Finset (EdgeOf G')) :=
    if (P,E) = ball Y then K else
    if ¬ P ⊆ (ball Y).1 ∧ E = X.T'.bondsIn P then
      (Real.exp (s * X.T'.load X.M' P))⁻¹ * mass Y P else 0
  have hδ : 0 ≤ δ := by simpa using I.sum_mass 0 ∅
  have hk : 0 ≤ K := by dsimp [K]; positivity [L.hA]
  refine ⟨N, ?_, ?_⟩
  · intro Y P E
    by_cases hb : (P,E) = ball Y
    · obtain ⟨hp, he⟩ := Prod.mk.inj hb
      subst P
      subst E
      simpa only [N, ite_eq_left rfl, ball, K] using hball Y
    · rw [show N Y P E = if ¬ P ⊆ (ball Y).1 ∧ E = X.T'.bondsIn P then
        (Real.exp (s * X.T'.load X.M' P))⁻¹ * mass Y P else 0 from ite_eq_right hb]
      by_cases ha : ¬ P ⊆ (ball Y).1 ∧ E = X.T'.bondsIn P
      · rw [ite_eq_left ha, ha.2]
        have h := away_jet I L Y P ha.1
        apply Tools.jetLe_congr_test I.hu' h
        intro V _
        simp [StepOn.transfer, TermFamily.gather, ball, ha.1]
      · rw [ite_eq_right ha]
        apply Tools.jetLe_congr_test I.hu' Tools.jetLe_zero
        intro V hV
        unfold StepOn.transfer TermFamily.gather
        split
        · rw [ite_eq_right (by intro h; exact hb (Prod.ext h.1 h.2))]
        · rename_i hbad
          have he : E ≠ X.T'.bondsIn P := by
            intro he
            apply hbad
            have hp : P ⊆ (ball Y).1 := by
              by_contra hn
              exact ha ⟨hn, he⟩
            exact ⟨hp, he ▸ bonds_mono X.T' hp⟩
          symm
          rw [I.singles Y P E V hV, ite_eq_right he]
  · intro Y S
    have hpoint (p : Key G') :
        Real.exp (s * X.T'.load X.M' p.1) * N Y p.1 p.2 =
          (if p = ball Y then Real.exp (s * X.T'.load X.M' (ball Y).1) * K else 0) +
          (if ¬ p.1 ⊆ (ball Y).1 ∧ p.2 = X.T'.bondsIn p.1 then mass Y p.1 else 0) := by
      rcases p with ⟨P,E⟩
      unfold N
      by_cases hb : (P,E) = ball Y
      · have hp : P = (ball Y).1 := congrArg Prod.fst hb
        rw [ite_eq_left hb, ite_eq_left hb, hp]
        simp
      · rw [ite_eq_right hb, ite_eq_right hb, zero_add]
        split <;> simp [(Real.exp_pos _).ne']
    simp only [hpoint, Finset.sum_add_distrib]
    have hbl : (X.T'.load X.M' (ball Y).1 : ℝ) ≤ 2 :=
      Nat.cast_le.mpr (Tools.ball_load_le_two X.T' X.M' Y)
    have hf : ∑ p ∈ S, (if p = ball Y then
        Real.exp (s * X.T'.load X.M' (ball Y).1) * K else 0) ≤ Real.exp (2*s) * K := by
      rw [Finset.sum_ite_eq']
      split
      · exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
          (by simpa [mul_comm] using mul_le_mul_of_nonneg_left hbl L.hs)) hk
      · positivity
    have ha := away_mass_sum I L Y S
    have hc := anchor_card X I.lawful Y
    have hℓ : (0 : ℝ) < X.g.side := by exact_mod_cast I.lawful.side_pos
    calc
      _ ≤ Real.exp (2*s) * K + A / (X.g.side : ℝ)^4 * ((X.sites {Y}).card * δ) :=
        add_le_add hf ha
      _ ≤ Real.exp (2*s) * K + A / (X.g.side : ℝ)^4 * (441 * (X.g.side : ℝ)^2 * δ) := by
        gcongr
        exact div_nonneg L.hA (by positivity)
      _ = _ := by dsimp [K]; field_simp

end SigmaModel.Contraction

