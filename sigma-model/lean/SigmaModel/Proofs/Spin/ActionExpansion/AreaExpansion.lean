module

public import SigmaModel.Proofs.Spin.ActionExpansion.Templates
public import SigmaModel.Proofs.Spin.ActionExpansion.LocalRead
public import SigmaModel.Proofs.Spin.ActionExpansion.Gram
public import SigmaModel.Proofs.Spin.ActionExpansion.Geometry

/-!
# Graph area expansion for SpinActionExpansion

The one-site log Jacobian at L3300 contributes the area quadratic in L3477.
-/

public section

namespace SigmaModel.SpinActionExpansion

noncomputable section

private def siteSelect {G H : Type} {n : ℕ} (x : G) (i : Unit × Fin n) :
    (G × Fin n) ⊕ (H × Fin n) :=
  .inl (x, i.2)

private theorem siteSelect_injective {G H : Type} {n : ℕ} (i : Unit × Fin n) :
    Function.Injective (fun x : G => siteSelect (H := H) x i) :=
  fun _ _ h => congrArg Prod.fst (Sum.inl.inj h)

theorem area_expansion (n : ℕ) :
    ∃ δ C B : ℝ, 0 < δ ∧ 0 < C ∧ 0 < B ∧
      ∀ {G H : Type} [Fintype G] [Fintype H] (e : Sph n),
      ∃ a₂ : (Fin 2 → (G × Fin n) ⊕ (H × Fin n)) → ℝ,
        (∀ d η o, 0 ≤ η → (∀ x : G, ∀ (i j : Fin n), d (.inl (x, i)) (.inl (x, j)) ≤ 0) →
          spinWickIncident d η o a₂ ≤ B) ∧
        ∀ (s R : ℝ), 0 < s → 1 ≤ R → s * ((1 + Real.sqrt n) ^ 2 * R) ^ 2 < δ →
          let err := fun z : (G × Fin n) ⊕ (H × Fin n) → ℝ =>
            (∑ x, Real.log (1 - s * ‖tangentFieldCLM e (z ∘ Sum.inl) x‖ ^ 2) / 2) -
              s * spinWickEval a₂ z
          ∀ z, ‖z‖ ≤ R →
            ErrorLe err z ((Fintype.card G : ℝ) * (C * s ^ 2 * R ^ 4)) := by
  let M : ℝ := 1 + Real.sqrt n
  have hM : 1 ≤ M := by unfold M; linarith [Real.sqrt_nonneg (n : ℝ)]
  obtain ⟨δ, C, B, hδ, hC, hB, H⟩ := sum_linear_templates
    (J := Unit × Fin n) (E := Amb n) (gramArea_analyticAt ()) M hM
  let W := (Fintype.card (Unit × Fin n) : ℝ) ^ 3 * B
  refine ⟨δ, C, W + 1, hδ, hC, by positivity, ?_⟩
  intro G H' _ _ e
  have hL : ‖tangentFieldCLM (J := Unit) e‖ ≤ M :=
    (tangentFieldCLM_norm_le e).trans (by unfold M; linarith)
  obtain ⟨a₂, ha₂, herr⟩ := H Finset.univ (siteSelect (G := G) (H := H'))
    (fun _ => tangentFieldCLM e) (fun _ _ => hL) (fun _ => 1) 1 zero_le_one
    (fun _ _ => by norm_num)
  refine ⟨a₂, ?_, ?_⟩
  · intro d η o hη hd
    have hi := ha₂ d η 0 hη siteSelect_injective (fun x _ i j => hd x i.2 j.2) o
    simpa only [one_mul, mul_one, mul_zero, Real.exp_zero, W] using
      hi.trans (le_add_of_nonneg_right zero_le_one)
  · intro s R hs hR hsmall err z hz
    have hh := herr s R hs hR hsmall z hz
    have he (v : (G × Fin n) ⊕ (H' × Fin n) → ℝ) (x : G) :
        gramArea () (s • localGram (tangentFieldCLM e (v ∘ siteSelect x))) =
          Real.log (1 - s * ‖tangentFieldCLM e (v ∘ Sum.inl) x‖ ^ 2) / 2 := by
      simp [gramArea, localGram, tangentFieldCLM_apply, spinChartProject, siteSelect]
    have hzero : gramArea () 0 = 0 := by simp [gramArea]
    simpa only [he, hzero, sub_zero, one_mul, abs_one,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] using hh

end

end SigmaModel.SpinActionExpansion
