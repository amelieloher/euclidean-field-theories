module

public import SigmaModel.Proofs.Step.WindowRetained.NoisyJets
public import SigmaModel.Proofs.Step.WindowRetained.WindowEval

/-! Absolute noisy Gram jet bounds on the common output ball,
LowWindowRetainedBound, L2028–L2048. -/

public section

namespace SigmaModel.WindowRetained

open Classical Tools StepEvaluation

variable {n : ℕ} (X : StepData) (Y : Lattice) (Z : Lattice → Amb n)

/-- Only a finite noise carrier is needed for the noisy evaluation. -/
noncomputable def noisyAlphabet (A : Finset Lattice) : Finset (Sym2 (Leg Lattice Lattice)) :=
  let J := insert Leg.pole ((Periods.plane.ball X.M' Y).image Leg.out ∪ A.image Leg.noise)
  (J ×ˢ J).image fun p => Sym2.mk p.1 p.2

theorem noisy_alphabet_zero (A : Finset Lattice) (hA : ∀ x ∉ A, Z x = 0)
    (s : Sym2 (Leg Lattice Lattice)) (hs : s ∉ noisyAlphabet X Y A)
    (V : Config Lattice n) :
    letterEval (X.legs Y V Z) s = 0 := by
  let J := insert Leg.pole ((Periods.plane.ball X.M' Y).image Leg.out ∪ A.image Leg.noise)
  have hz (a : Leg Lattice Lattice) (ha : a ∉ J) : X.legs Y V Z a = 0 := by
    cases a with
    | pole => exact (ha (Finset.mem_insert_self _ _)).elim
    | out y =>
      have hy : y ∉ Periods.plane.ball X.M' Y := fun hy =>
        ha (Finset.mem_insert_of_mem (Finset.mem_union_left _
          (Finset.mem_image_of_mem _ hy)))
      simp [StepData.legs, legValue, hy]
    | noise x =>
      have hx : x ∉ A := fun hx => ha (Finset.mem_insert_of_mem
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx)))
      exact hA x hx
  induction s using Sym2.inductionOn with
  | _ a b =>
    by_cases ha : a ∈ J
    · have hb : b ∉ J := fun h => hs
        (Finset.mem_image_of_mem _ (Finset.mem_product.mpr ⟨ha,h⟩))
      exact letter_eval_zero _ _ b (by simp) (hz b hb)
    · exact letter_eval_zero _ _ a (by simp) (hz a ha)

/-- Every bounded-degree series has a global polynomial bound in strength and noise,
uniform in the finite size of its noise carrier. -/
theorem noisy_eval_jet (n d : ℕ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (X : StepData) (Y : Lattice) (V : Config Lattice n)
      (Z : Lattice → Amb n) (A : Finset Lattice) (B N : ℝ),
      1 ≤ X.b → 0 ≤ B → (∀ x, ‖Z x‖ ≤ B) → (∀ x ∉ A, Z x = 0) →
      ∀ F : Gram Lattice Lattice, LetterDegree d F → F.NormLe (fun _ => 1) N →
      JetAt 8 1 (fun v => F.eval (X.legs Y v Z)) V
        (N * (C * X.b ^ (2 * d) * (1 + B) ^ (2 * d))) := by
  obtain ⟨D,hD,hle⟩ := noisy_leg_jet n
  let U : ℝ := 2 ^ 8 * (((8 : ℝ) + 1) ^ 8) ^ 2
  have hU : 1 ≤ U := by dsimp [U]; norm_num
  refine ⟨(U ^ 3 * D ^ 2) ^ d, one_le_pow₀
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hU) (one_le_pow₀ hD)),?_⟩
  intro X Y V Z A B N hb hB hZ hA F hF hN
  have hbudget : 1 ≤ D * X.b * (1 + B) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hD hb) (by linarith)
  have h := WindowTail.eval_jet hF hN (noisyAlphabet X Y A) (fun v => X.legs Y v Z)
    (noisy_alphabet_zero X Y Z A hA) hbudget (hle X hb Y V Z B hB hZ)
  apply Tools.jetAt_mono h
  change N * (U ^ 3 * (D * X.b * (1 + B)) ^ 2) ^ d ≤
    N * ((U ^ 3 * D ^ 2) ^ d * X.b ^ (2 * d) * (1 + B) ^ (2 * d))
  simp only [mul_pow, ← pow_mul]
  ring_nf
  rfl

/-- Changing the output outside the gather ball leaves every noisy evaluation unchanged. -/
theorem noisy_depends (F : Gram Lattice Lattice) :
    DependsOn (fun v : Config Lattice n => F.eval (X.legs Y v Z))
      (Periods.plane.ball X.M' Y : Set Lattice) := by
  intro V W h
  have hmem : Y ∈ Periods.plane.ball X.M' Y := by
    simpa [Periods.ball, Periods.plane] using
      ExpLocalTerms.centre_mem_ball Y (Nat.cast_nonneg (α := ℝ) X.M')
  have hY := h Y hmem
  have hphi : X.legs Y V Z = X.legs Y W Z := by
    funext a
    cases a with
    | pole => simp [StepData.legs, legValue, hY]
    | noise x => rfl
    | out y =>
      by_cases hy : y ∈ Periods.plane.ball X.M' Y
      · simp [StepData.legs, legValue, hy, h y hy, hY]
      · simp [StepData.legs, legValue, hy]
  change F.eval (X.legs Y V Z) = F.eval (X.legs Y W Z)
  rw [hphi]

end SigmaModel.WindowRetained
