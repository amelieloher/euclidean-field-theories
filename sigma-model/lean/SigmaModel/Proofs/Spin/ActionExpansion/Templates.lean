module

public import SigmaModel.Proofs.Spin.ActionExpansion.LocalExpansion
public import SigmaModel.Proofs.Spin.ActionExpansion.Coefficients
public import SigmaModel.Proofs.Spin.ActionExpansion.Error
import Mathlib.Tactic.Ring

/-!
# Folded analytic templates for SpinActionExpansion

L3477 sums the local chart coefficients through coordinates, accounting for
periodic identifications when evaluating their monomials.
-/

public section

namespace SigmaModel.SpinActionExpansion

noncomputable section

variable {J K E : Type} [Fintype J] [Fintype K]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def restrictCLM {I : Type} [Fintype I] (loc : J → I) : (I → ℝ) →L[ℝ] (J → ℝ) :=
  ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (R := ℝ) (loc j)

omit [Fintype J] in
theorem restrictCLM_apply {I : Type} [Fintype I] (loc : J → I) (z : I → ℝ) :
    restrictCLM loc z = z ∘ loc := by
  ext j
  simp [restrictCLM]

theorem restrictCLM_norm {I : Type} [Fintype I] (loc : J → I) : ‖restrictCLM loc‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound (f := restrictCLM loc) zero_le_one fun z => ?_
  rw [one_mul, restrictCLM_apply]
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg z)).2 fun j => norm_le_pi_norm z (loc j)

/-- Fold local analytic terms weighted by strength, subtract their known
leading quadratic, and collect the quartic coefficient. -/
theorem sum_analytic_templates {f : (K × K → ℝ) → ℝ} (hf : AnalyticAt ℝ f 0)
    (M : ℝ) (hM : 1 ≤ M) :
    ∃ δ C B : ℝ, 0 < δ ∧ 0 < C ∧ 0 < B ∧
      ∀ {I A : Type} [Fintype I] (S : Finset A) (loc : A → J → I) (L : A → (J → ℝ) →L[ℝ] (K → E)),
        (∀ a ∈ S, ‖L a‖ ≤ M) →
      ∀ (c : A → ℝ) (Kc : ℝ), 0 ≤ Kc → (∀ a ∈ S, |c a| ≤ Kc) →
      ∃ a₄ : (Fin 4 → I) → ℝ,
        (∀ (d : I → I → ℝ) (η D : ℝ), 0 ≤ η →
          (∀ j, Function.Injective (fun a => loc a j)) →
          (∀ a ∈ S, ∀ i j, d (loc a i) (loc a j) ≤ D) →
          ∀ o, spinWickIncident d η o a₄ ≤
            (Fintype.card J : ℝ) ^ 5 * (Kc * B) * Real.exp (η * (4 * D))) ∧
        ∀ (s R : ℝ), 0 < s → 1 ≤ R → s * (M ^ 2 * R) ^ 2 < δ →
        let err := fun z : I → ℝ =>
          (∑ a ∈ S, c a * ((f (s • localGram (L a (z ∘ loc a))) - f 0) / s -
            fderiv ℝ f 0 (localGram (L a (z ∘ loc a))))) -
            s * spinWickEval a₄ z
        ∀ z, ‖z‖ ≤ R → ErrorLe err z ((∑ a ∈ S, |c a|) * (C * s ^ 2 * R ^ 6)) := by
  classical
  obtain ⟨δ, C, B, hδ, hC, hB, H⟩ := local_expansion (J := J) (E := E) hf M hM
  refine ⟨δ, C, B, hδ, hC, hB, ?_⟩
  intro I A _ S loc L hL c Kc hKc hc
  choose q t hq ht he hErr using fun a : S => H (L a) (hL a a.property)
  let t' (a : A) (v : Fin 4 → J) : ℝ := if h : a ∈ S then c a * t ⟨a, h⟩ v else 0
  let a₄ := fun v => ∑ a ∈ S, transportCoefficients (loc a) (t' a) v
  refine ⟨a₄, ?_, ?_⟩
  · intro d η D hη hinj hdiam o
    apply incident_sum_transport_le S loc hinj t' d hη (mul_nonneg hKc hB.le) hdiam _ o
    intro a ha v
    simp only [t', dite_eq_left ha, abs_mul]
    exact mul_le_mul (hc a ha) (ht ⟨a, ha⟩ v) (abs_nonneg _) hKc
  · intro s R hs hR hsmall err z hz
    let F (a : A) (v : I → ℝ) := c a *
      ((f (s • localGram (L a (v ∘ loc a))) - f 0) / s -
        fderiv ℝ f 0 (localGram (L a (v ∘ loc a)))) -
          s * spinWickEval (transportCoefficients (loc a) (t' a)) v
    have hF : err = fun v => ∑ a ∈ S, F a v := by
      funext v
      simp only [err, F, a₄, eval_sum_coefficients, Finset.sum_sub_distrib, Finset.mul_sum]
    rw [hF, Finset.sum_mul]
    apply ErrorLe.sum
    intro a ha
    let j : S := ⟨a, ha⟩
    let T := restrictCLM (loc a)
    have hz' : ‖T z‖ ≤ R :=
      ((T.le_opNorm z).trans (mul_le_of_le_one_left (norm_nonneg _) (restrictCLM_norm _))).trans hz
    have hlocal := hErr j s R hs hR hsmall (T z) hz'
    have hcomp := (ErrorLe.comp T (restrictCLM_norm _) hlocal).smul (c a)
    have hEval (v : I → ℝ) : spinWickEval (transportCoefficients (loc a) (t' a)) v =
        c a * spinWickEval (t j) (v ∘ loc a) := by
      rw [eval_transport]
      simp only [t', dite_eq_left ha, spinWickEval, Finset.mul_sum, mul_assoc, j]
    convert hcomp using 1
    funext v
    simp only [F, hEval, Function.comp_apply, T, restrictCLM_apply, he j, j]
    ring

theorem sum_linear_templates {f : (K × K → ℝ) → ℝ} (hf : AnalyticAt ℝ f 0)
    (M : ℝ) (hM : 1 ≤ M) :
    ∃ δ C B : ℝ, 0 < δ ∧ 0 < C ∧ 0 < B ∧
      ∀ {I A : Type} [Fintype I] (S : Finset A) (loc : A → J → I)
        (L : A → (J → ℝ) →L[ℝ] (K → E)), (∀ a ∈ S, ‖L a‖ ≤ M) →
      ∀ (c : A → ℝ) (Kc : ℝ), 0 ≤ Kc → (∀ a ∈ S, |c a| ≤ Kc) →
      ∃ a₂ : (Fin 2 → I) → ℝ,
        (∀ (d : I → I → ℝ) (η D : ℝ), 0 ≤ η →
          (∀ j, Function.Injective (fun a => loc a j)) →
          (∀ a ∈ S, ∀ i j, d (loc a i) (loc a j) ≤ D) →
          ∀ o, spinWickIncident d η o a₂ ≤
            (Fintype.card J : ℝ) ^ 3 * (Kc * B) * Real.exp (η * (2 * D))) ∧
        ∀ (s R : ℝ), 0 < s → 1 ≤ R → s * (M ^ 2 * R) ^ 2 < δ →
        let err := fun z : I → ℝ =>
          (∑ a ∈ S, c a * (f (s • localGram (L a (z ∘ loc a))) - f 0)) -
            s * spinWickEval a₂ z
        ∀ z, ‖z‖ ≤ R → ErrorLe err z ((∑ a ∈ S, |c a|) * (C * s ^ 2 * R ^ 4)) := by
  classical
  obtain ⟨δ, C, B, hδ, hC, hB, H⟩ := local_linear_expansion (J := J) (E := E) hf M hM
  refine ⟨δ, C, B, hδ, hC, hB, ?_⟩
  intro I A _ S loc L hL c Kc hKc hc
  choose t ht hErr using fun a : S => H (L a) (hL a a.property)
  let t' (a : A) (v : Fin 2 → J) : ℝ := if h : a ∈ S then c a * t ⟨a, h⟩ v else 0
  let a₂ := fun v => ∑ a ∈ S, transportCoefficients (loc a) (t' a) v
  refine ⟨a₂, ?_, ?_⟩
  · intro d η D hη hinj hdiam o
    apply incident_sum_transport_le S loc hinj t' d hη (mul_nonneg hKc hB.le) hdiam _ o
    intro a ha v
    simp only [t', dite_eq_left ha, abs_mul]
    exact mul_le_mul (hc a ha) (ht ⟨a, ha⟩ v) (abs_nonneg _) hKc
  · intro s R hs hR hsmall err z hz
    let F (a : A) (v : I → ℝ) := c a * (f (s • localGram (L a (v ∘ loc a))) - f 0) -
      s * spinWickEval (transportCoefficients (loc a) (t' a)) v
    have hF : err = fun v => ∑ a ∈ S, F a v := by
      funext v
      simp only [err, F, a₂, eval_sum_coefficients, Finset.sum_sub_distrib, Finset.mul_sum]
    rw [hF, Finset.sum_mul]
    apply ErrorLe.sum
    intro a ha
    let j : S := ⟨a, ha⟩
    let T := restrictCLM (loc a)
    have hz' : ‖T z‖ ≤ R :=
      ((T.le_opNorm z).trans (mul_le_of_le_one_left (norm_nonneg _) (restrictCLM_norm _))).trans hz
    have hlocal := hErr j s R hs hR hsmall (T z) hz'
    have hcomp := (ErrorLe.comp T (restrictCLM_norm _) hlocal).smul (c a)
    have hEval (v : I → ℝ) : spinWickEval (transportCoefficients (loc a) (t' a)) v =
        c a * spinWickEval (t j) (v ∘ loc a) := by
      rw [eval_transport]
      simp only [t', dite_eq_left ha, spinWickEval, Finset.mul_sum, mul_assoc, j]
    convert hcomp using 1
    funext v
    simp only [F, hEval, Function.comp_apply, T, restrictCLM_apply, j]
    ring

end

end SigmaModel.SpinActionExpansion

