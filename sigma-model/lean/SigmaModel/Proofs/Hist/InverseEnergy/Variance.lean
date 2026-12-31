module

public import SigmaModel.Proofs.Hist.InverseEnergy.EnergyTools

/-! # Unit-weight variance for HistoryInverseEnergy (P2:L2104–2108) -/

public section

open MeasureTheory
open scoped ComplexConjugate

namespace SigmaModel.HistoryInverseEnergy

open Hist Compact

noncomputable section

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
  {d : StepData X Y (Site R R) J n} {E : Set d.Word} {r : State X Y n}

theorem BoundedMeasurable.boundedTest {A : Type} [MeasurableSpace A] {F : A → ℂ}
    (hf : BoundedMeasurable F) : Hist.boundedTest F := by
  obtain ⟨C, hC⟩ := hf.bound
  exact ⟨max C 0, le_max_right _ _, fun a => le_max_of_le_left (hC a)⟩

theorem BoundedMeasurable.of_test {A : Type} [MeasurableSpace A] {F : A → ℂ}
    (hm : Measurable F) (hf : Hist.boundedTest F) : BoundedMeasurable F := by
  obtain ⟨C, _, hC⟩ := hf
  exact ⟨hm, C, hC⟩

private theorem bounded_conj {A : Type*} [MeasurableSpace A] {F : A → ℂ}
    (hf : BoundedMeasurable F) : BoundedMeasurable (fun a => conj (F a)) :=
  ⟨Complex.continuous_conj.measurable.comp hf.measurable,
    by simpa only [Complex.norm_conj] using hf.bound⟩

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
private theorem variance_pairing (H : Context d E r)
    {F G : d.Collection → ℂ} (hf : BoundedMeasurable F) (hg : BoundedMeasurable G)
    (hinv : d.inverseEquation E r F G)
    (hbilin : ∀ Q : d.Collection → ℂ, BoundedMeasurable Q →
      (∫ γ, conj (Q γ) * (-d.generator E r G γ) ∂d.π E r) =
        ∫ γ, ∑ j ∈ members γ, conj (Q γ - Q (Collection.erase γ j)) *
          (G γ - G (Collection.erase γ j)) ∂d.π E r) :
    (∫ γ, ‖F γ - ∫ η, F η ∂d.π E r‖ ^ 2 ∂d.π E r) =
      edgeIntegral d E r (fun z => d.rate E r z.1 z.2 *
        pairing (edgeDiff F z.1 z.2) (edgeDiff G z.1 z.2)) := by
  classical
  have := H.probability
  let Fc (γ : d.Collection) := F γ - ∫ η, F η ∂d.π E r
  let q (z : d.Collection × d.Word) := conj (edgeDiff F z.1 z.2) * edgeDiff G z.1 z.2
  let p (z : d.Collection × d.Word) := pairing (edgeDiff F z.1 z.2) (edgeDiff G z.1 z.2)
  have hFc : BoundedMeasurable Fc := hf.sub (.const _)
  have hq : BoundedMeasurable q := (bounded_conj (bounded_edgeDiff hf)).mul (bounded_edgeDiff hg)
  have hp : BoundedMeasurable p := (bounded_edgeDiff hf).pairing (bounded_edgeDiff hg)
  have hL : (∫ γ, conj (Fc γ) * (-d.generator E r G γ) ∂d.π E r) =
      ∫ γ, conj (Fc γ) * Fc γ ∂d.π E r := by
    apply integral_congr_ae
    filter_upwards [H.active] with γ hγ
    rw [hinv.2.2.2.1 γ hγ]
  have hR : (∫ γ, ∑ j ∈ members γ, conj (Fc γ - Fc (Collection.erase γ j)) *
      (G γ - G (Collection.erase γ j)) ∂d.π E r) = ∫ γ, deletionSum q γ ∂d.π E r := by
    apply integral_congr_ae
    filter_upwards [H.active] with γ hγ
    rw [deletionSum_eq_members]
    apply Finset.sum_congr rfl
    intro j hj
    cases hj' : γ j with
    | inl a => simp [members, hj'] at hj
    | inr g =>
      simp only [q, edgeDiff, (erase_admits hγ hj').2]
      have he : Fc γ - Fc (Collection.erase γ j) = F γ - F (Collection.erase γ j) := by
        unfold Fc
        abel
      rw [he]
  have hreal := congrArg Complex.re (hL.symm.trans ((hbilin Fc hFc).trans hR))
  have h1 : Integrable (fun γ => conj (Fc γ) * Fc γ) (d.π E r) :=
    ((bounded_conj hFc).mul hFc).integrable _
  have h2 : Integrable (deletionSum q) (d.π E r) := (bounded_deletionSum hq).integrable _
  change (∫ γ, conj (Fc γ) * Fc γ ∂d.π E r).re =
    (∫ γ, deletionSum q γ ∂d.π E r).re at hreal
  have hRe₁ : (∫ γ, conj (Fc γ) * Fc γ ∂d.π E r).re =
      ∫ γ, (conj (Fc γ) * Fc γ).re ∂d.π E r := (integral_re h1).symm
  have hRe₂ : (∫ γ, deletionSum q γ ∂d.π E r).re =
      ∫ γ, (deletionSum q γ).re ∂d.π E r := (integral_re h2).symm
  rw [hRe₁, hRe₂] at hreal
  have hc (γ : d.Collection) : (conj (Fc γ) * Fc γ).re = ‖Fc γ‖ ^ 2 := pairing_self _
  have hDel (γ : d.Collection) : (deletionSum q γ).re = deletionSum p γ := by
    rw [deletionSum_eq_members, Complex.re_sum, deletionSum_eq_members]
    apply Finset.sum_congr rfl
    intro j _
    cases γ j
    · rfl
    · rfl
  simp_rw [hc, hDel, palm_integral H hp] at hreal
  exact hreal

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem variance_bound (H : Context d E r)
    {F G : d.Collection → ℂ} (hf : BoundedMeasurable F) (hinv : d.inverseEquation E r F G)
    (hbilin : ∀ Q : d.Collection → ℂ, BoundedMeasurable Q →
      (∫ γ, conj (Q γ) * (-d.generator E r G γ) ∂d.π E r) =
        ∫ γ, ∑ j ∈ members γ, conj (Q γ - Q (Collection.erase γ j)) *
          (G γ - G (Collection.erase γ j)) ∂d.π E r)
    (henergy : d.form E r (fun _ => 1) G ≤ 4 * d.form E r (fun _ => 1) F) :
    (∫ γ, ‖F γ - ∫ η, F η ∂d.π E r‖ ^ 2 ∂d.π E r) ≤
      2 * d.form E r (fun _ => 1) F := by
  have hg := BoundedMeasurable.of_test hinv.1 hinv.2.1
  let a (z : d.Collection × d.Word) := d.rate E r z.1 z.2
  let f (z : d.Collection × d.Word) := edgeDiff F z.1 z.2
  let g (z : d.Collection × d.Word) := edgeDiff G z.1 z.2
  let q (z : d.Collection × d.Word) := a z * pairing (f z) (g z)
  let eF (z : d.Collection × d.Word) := a z * ‖f z‖ ^ 2
  let eG (z : d.Collection × d.Word) := a z * ‖g z‖ ^ 2
  have hF : BoundedMeasurable f := bounded_edgeDiff hf
  have hG : BoundedMeasurable g := bounded_edgeDiff hg
  have hq : BoundedMeasurable q := H.rate.mul (hF.pairing hG)
  have hGq : BoundedMeasurable eG := H.rate.mul hG.norm.sq
  have hFormF : d.form E r (fun _ => 1) F = edgeIntegral d E r eF := by
    simpa only [edgeDensity, one_mul] using form_eq H (.const 1) hf
  have hFormG : d.form E r (fun _ => 1) G = edgeIntegral d E r eG := by
    simpa only [edgeDensity, one_mul] using form_eq H (.const 1) hg
  -- Put the inverse difference in the first slot so its energy has coefficient 1/4.
  have hGfourth : BoundedMeasurable (fun z => eG z / 4) := by
    simp only [div_eq_mul_inv]
    exact hGq.mul (.const _)
  have hb' := edgeIntegral_mono H (hq.sub hGfourth) (H.rate.mul hF.norm.sq) (fun z => by
    have hy := mul_le_mul_of_nonneg_left (pairing_young (g z) (f z))
      (show 0 ≤ a z from rate_nonneg _ _)
    rw [pairing_comm] at hy
    dsimp only [q, eF, eG]
    linarith only [hy])
  rw [edgeIntegral_sub H hq hGfourth, edgeIntegral_div, ← hFormF, ← hFormG] at hb'
  have hvar := variance_pairing H hf hg hinv hbilin
  change (∫ γ, ‖F γ - ∫ η, F η ∂d.π E r‖ ^ 2 ∂d.π E r) = edgeIntegral d E r q at hvar
  rw [hvar]
  linarith only [hb', henergy]

end

end SigmaModel.HistoryInverseEnergy



