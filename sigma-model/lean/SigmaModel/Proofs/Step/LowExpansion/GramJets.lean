module

public import SigmaModel.Proofs.Step.LowExpansion.LegJets
public import SigmaModel.Proofs.Step.LowKernels.Evaluation

/-! Quantitative evaluation of the short exponent coefficients in LowExpansionParts
(L2036–L2038, L2057–L2060). -/

public section

namespace SigmaModel.LowExpansionAux

open Classical Tools StepEvaluation LowKernelEstimates

private noncomputable def alphabet (X : StepData) (Y : Lattice) (B : Finset Lattice) :
    Finset (Sym2 (Leg Lattice Lattice)) :=
  let S := insert Leg.pole ((Periods.plane.ball X.M' Y).image Leg.out ∪ B.image Leg.noise)
  (S ×ˢ S).image fun p => Sym2.mk p.1 p.2

private theorem alphabet_zero {n : ℕ} (X : StepData) (Y : Lattice)
    (B : Finset Lattice) (Z : Lattice → Amb n) (hZ : ∀ x ∉ B, Z x = 0)
    (s : Sym2 (Leg Lattice Lattice)) (hs : s ∉ alphabet X Y B) (V : Config Lattice n) :
    letterEval (X.legs Y V Z) s = 0 := by
  let S := insert Leg.pole ((Periods.plane.ball X.M' Y).image Leg.out ∪ B.image Leg.noise)
  have hz (a : Leg Lattice Lattice) (ha : a ∉ S) : X.legs Y V Z a = 0 := by
    cases a with
    | pole => exact (ha (Finset.mem_insert_self _ _)).elim
    | out y =>
      have hy : y ∉ Periods.plane.ball X.M' Y := fun hy => ha
        (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hy)))
      simp [StepData.legs, legValue, hy]
    | noise x =>
      exact hZ x fun hx => ha (Finset.mem_insert_of_mem
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx)))
  induction s using Sym2.inductionOn with
  | _ a b =>
    simp only [letterEval, Sym2.lift_mk]
    by_cases ha : a ∈ S
    · have hb : b ∉ S := fun h => hs (Finset.mem_image.mpr
        ⟨(a, b), Finset.mem_product.mpr ⟨ha, h⟩, rfl⟩)
      rw [hz b hb, inner_zero_right]
    · rw [hz a ha, inner_zero_left]

/-- At a small output configuration, the derivatives of a finite-degree Gram evaluation
are bounded by the absolute coefficient norm times a fixed power of the scaled leg size. -/
theorem gram_jet_of_chords (n r : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (X : StepData) (Y : Lattice) (V : Config Lattice n)
      (Z : Lattice → Amb n) (S : Finset Lattice) (u B R : ℝ),
      0 ≤ u → u ≤ 1 → u ≤ B → 1 ≤ R → X.eps⁻¹ * B ≤ R →
      (∀ y ∈ Periods.plane.ball X.M' Y, ‖(V y : Amb n) - V Y‖ ≤ B) →
      (∀ x, ‖Z x‖ ≤ R) → (∀ x ∉ S, Z x = 0) →
      ∀ (F : Gram Lattice Lattice) (d : ℕ) (N : ℝ),
        LetterDegree d F → F.NormLe (fun _ => 1) N →
        JetAt r u (fun v => F.eval (X.legs Y v Z)) V (N * (C * R) ^ (4 * d)) := by
  obtain ⟨D, hD, hleg⟩ := leg_jet_of_chords n r
  let Q : ℝ := 2 ^ r * (((r : ℝ) + 1) ^ r) ^ 2
  have hQ : 1 ≤ Q := by
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
      (one_le_pow₀ (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) r])))
  let C := Q * D
  have hC : 1 ≤ C := one_le_mul_of_one_le_of_one_le hQ hD
  refine ⟨C, hC, ?_⟩
  intro X Y V Z S u B R hu hu1 huB hR hscale hch hZ hs F d N hF hN
  have hL := hleg X Y V Z u B R hu hu1 huB hR hscale hch hZ
  have hl (s : Sym2 (Leg Lattice Lattice)) :
      JetAt r u (fun v => letterEval (X.legs Y v Z) s) V (Q * (D * R) ^ 2) := by
    induction s using Sym2.inductionOn with
    | _ a b =>
      have h := jetAt_inner (hL a) (hL b)
      apply jetAt_mono h
      change Q * (D * R) * (D * R) ≤ Q * (D * R) ^ 2
      exact le_of_eq (by ring)
  have hDR : 1 ≤ D * R := one_le_mul_of_one_le_of_one_le hD hR
  have hCR : 1 ≤ C * R := one_le_mul_of_one_le_of_one_le hC hR
  have hQ' : Q ≤ (C * R) ^ 2 := by
    have h := le_mul_of_one_le_right (zero_le_one.trans hQ) hDR
    exact (show Q ≤ C * R by dsimp [C]; simpa only [mul_assoc] using h).trans
      (by nlinarith [sq_nonneg (C * R - 1)])
  have he := eval_jet F hF hN (fun v => X.legs Y v Z) (alphabet X Y S)
    (fun s hs' v => alphabet_zero X Y S Z hs s hs' v) hl
    (R := (C * R) ^ 2) (one_le_pow₀ hCR) hQ'
    (show Q * (Q * (D * R) ^ 2) ≤ (C * R) ^ 2 from le_of_eq (by dsimp [C]; ring))
  simpa only [← pow_mul, show 2 * (2 * d) = 4 * d by omega] using he

end SigmaModel.LowExpansionAux
