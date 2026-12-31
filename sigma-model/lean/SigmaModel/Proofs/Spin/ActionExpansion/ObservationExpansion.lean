module

public import SigmaModel.Proofs.Spin.ActionExpansion.BlockTemplates
public import SigmaModel.Proofs.Spin.ActionExpansion.Templates
public import SigmaModel.Proofs.Spin.ActionExpansion.LocalRead
public import SigmaModel.Proofs.Spin.ActionExpansion.Leading

/-!
# Folded observation expansion for SpinActionExpansion

The leading block form is the observation square in L3324. The quartic and
its weighted coefficient estimate give the observation insertion of L3477.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace SigmaModel.SpinActionExpansion

noncomputable section

variable {G H : Type} [AddCommGroup G] [AddCommGroup H] [Fintype G] [Fintype H]
  {n : ℕ}

/-- The fine tangent field read from joint chart coordinates. -/
def jointFine (e : Sph n) (z : (G × Fin n) ⊕ (H × Fin n) → ℝ) : G → Amb n :=
  tangentFieldCLM e (z ∘ Sum.inl)

/-- The coarse tangent field at the common pole, with its central value fixed. -/
def jointCoarse (e : Sph n) (z : (G × Fin n) ⊕ (H × Fin n) → ℝ) (Y : H) : Amb n :=
  open Classical in
  if Y = 0 then 0 else tangentFieldCLM e (z ∘ Sum.inr) Y

def blockTangentCLM (g : StepGrid) (e : Sph n) (Y : H) :
    (BlockLeg g × Fin n → ℝ) →L[ℝ] (BlockLeg g → Amb n) :=
  open Classical in
  tangentMaskCLM e (Sum.elim (fun _ => true) (fun _ => decide (Y ≠ 0)))

omit [Fintype H] in
private theorem blockTangent_fine (g : StepGrid) (T : Periods G) (U : Periods H) (Y : H)
    (e : Sph n) (z : (G × Fin n) ⊕ (H × Fin n) → ℝ) (k : g.block) :
    blockTangentCLM g e Y (z ∘ blockSelect g T U Y) (.inl k) =
      jointFine e z (T.siteOf g U Y k.1) := by
  rw [blockTangentCLM, tangentMaskCLM_apply]
  simp [jointFine, tangentFieldCLM_apply, spinChartProject, blockSelect]

omit [Fintype G] in
private theorem blockTangent_coarse (g : StepGrid) (T : Periods G) (U : Periods H) (Y : H)
    (e : Sph n) (z : (G × Fin n) ⊕ (H × Fin n) → ℝ) :
    blockTangentCLM g e Y (z ∘ blockSelect g T U Y) (.inr ()) = jointCoarse e z Y := by
  rw [blockTangentCLM, tangentMaskCLM_apply]
  by_cases h : Y = 0 <;>
    simp [jointCoarse, h, tangentFieldCLM_apply, spinChartProject, blockSelect]

/-- The Gram entries of one observation block and its output. -/
def blockGram (g : StepGrid) (T : Periods G) (U : Periods H) (Y : H) (e : Sph n)
    (z : (G × Fin n) ⊕ (H × Fin n) → ℝ) : BlockLeg g × BlockLeg g → ℝ :=
  localGram (blockTangentCLM g e Y (z ∘ blockSelect g T U Y))

theorem blockGram_leading {g : StepGrid} {A : ℕ → ℝ} (hg : g.IsRegular A)
    (T : Periods G) (U : Periods H) (Y : H) (e : Sph n)
    (z : (G × Fin n) ⊕ (H × Fin n) → ℝ) :
    fderiv ℝ (gramObservation (templateWeight g) (.inr ())) 0 (blockGram g T U Y e z) =
      ‖(∑ x, foldKernel U.lift T.proj g.avg Y x • jointFine e z x) -
        jointCoarse e z Y‖ ^ 2 / 2 := by
  rw [blockGram, observation_linear (templateWeight g) (templateWeight_sum hg)]
  rw [blockTangent_coarse, folded_average_apply T U hg.lawful]
  simp only [Fintype.sum_sum_type, templateWeight, Sum.elim_inl, Sum.elim_inr,
    zero_smul, Finset.sum_const_zero, add_zero, blockTangent_fine, norm_sub_rev]
  have he : (∑ k : g.block, g.weight k.1 • jointFine e z (T.siteOf g U Y k.1)) =
      ∑ k ∈ g.block, g.weight k • jointFine e z (T.siteOf g U Y k) :=
    Finset.sum_coe_sort g.block (fun k => g.weight k • jointFine e z (T.siteOf g U Y k))
  rw [he]

theorem observation_expansion (n : ℕ) {g : StepGrid} {A : ℕ → ℝ} (hg : g.IsRegular A) :
    ∃ δ C B : ℝ, 0 < δ ∧ 0 < C ∧ 0 < B ∧
      ∀ {G H : Type} [AddCommGroup G] [AddCommGroup H] [Fintype G] [Fintype H]
      (T : Periods G) (U : Periods H), T.IsCoarse g U →
      ∀ e : Sph n, ∃ a₄ : (Fin 4 → (G × Fin n) ⊕ (H × Fin n)) → ℝ,
        (∀ η o, 0 ≤ η → η ≤ 1 →
          spinWickIncident (fun i j => T.dist (jointSite g T U i) (jointSite g T U j)) η o a₄
            ≤ B) ∧
        ∀ (s R : ℝ), 0 < s → 1 ≤ R → s * ((1 + Real.sqrt n) ^ 2 * R) ^ 2 < δ →
          let err := fun z : (G × Fin n) ⊕ (H × Fin n) → ℝ =>
            (∑ Y, (gramObservation (templateWeight g) (.inr ())
                (s • blockGram g T U Y e z) / s -
              ‖(∑ x, foldKernel U.lift T.proj g.avg Y x • jointFine e z x) -
                jointCoarse e z Y‖ ^ 2 / 2)) - s * spinWickEval a₄ z
          ∀ z, ‖z‖ ≤ R →
            ErrorLe err z ((Fintype.card H : ℝ) * (C * s ^ 2 * R ^ 6)) := by
  let M : ℝ := 1 + Real.sqrt n
  have hM : 1 ≤ M := by unfold M; linarith [Real.sqrt_nonneg (n : ℝ)]
  let w := templateWeight g
  have hw := templateWeight_sum hg
  obtain ⟨D, hD, hdiam⟩ := blockSelect_diameter (n := n) g
  obtain ⟨δ, C, B, hδ, hC, hB, H⟩ := sum_analytic_templates
    (J := BlockLeg g × Fin n) (E := Amb n) (gramObservation_analyticAt hw (.inr ())) M hM
  let W := (Fintype.card (BlockLeg g × Fin n) : ℝ) ^ 5 * B
  refine ⟨δ, C, 1 + W * Real.exp (4 * D), hδ, hC, by positivity, ?_⟩
  intro G' H' _ _ _ _ T U hTU e
  have hL (Y : H') : ‖blockTangentCLM g e Y‖ ≤ M :=
    (tangentMaskCLM_norm_le _ _).trans (by unfold M; linarith)
  obtain ⟨a₄, ha₄, herr⟩ := H Finset.univ (blockSelect g T U) (blockTangentCLM g e)
    (fun Y _ => hL Y) (fun _ => 1) 1 zero_le_one (fun _ _ => by norm_num)
  refine ⟨a₄, ?_, ?_⟩
  · intro η o hη hη₁
    have hi := ha₄
      (fun i j => T.dist (jointSite g T U i) (jointSite g T U j)) η D hη
      (blockSelect_injective hg.lawful hTU) (fun Y _ i j => hdiam T U Y i j) o
    simp only [one_mul] at hi
    refine hi.trans ?_
    have h := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_of_le_one_left (by positivity : 0 ≤ 4 * D) hη₁)) (by positivity : 0 ≤ W)
    linarith
  · intro s R hs hR hsmall err z hz
    have hh := herr s R hs hR hsmall z hz
    have hEq (Y : H') (v : (G' × Fin n) ⊕ (H' × Fin n) → ℝ) :
        localGram (blockTangentCLM g e Y (v ∘ blockSelect g T U Y)) =
          blockGram g T U Y e v := rfl
    simpa only [err, hEq, one_mul, blockGram_leading hg T U, gramObservation_zero hw, sub_zero,
      abs_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] using hh

end

end SigmaModel.SpinActionExpansion
