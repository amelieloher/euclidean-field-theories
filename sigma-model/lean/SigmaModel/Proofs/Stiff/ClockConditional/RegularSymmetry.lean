module

public import SigmaModel.Proofs.Hist.ObservationSymmetry.Pass
public import SigmaModel.Proofs.Compact.Laws.WeightSupport
public import SigmaModel.Proofs.Hist.Rotation.Invariance

/-!
# Symmetry of the regular integral for ClockConditional (P2:L2481, L2993)
-/

public section

open MeasureTheory SigmaModel.Compact SigmaModel.HistoryObservationSymmetry

namespace SigmaModel.ClockConditional

private theorem regularIntegrand_perm {g : Grid} {n : ℕ} {φ : ℝ → ℝ} {t : Tests} {b : ℝ}
    {U : Config g.X n → ℝ} {S : Config g.Y n → Config g.X n} {σ : g.Y ≃ g.Y} {f : g.X ≃ g.X}
    (h : GridIsometry g φ t.τ U S σ f) (B : Bonds g σ f)
    {Z : Config g.X n × Config g.Y n → ℝ}
    (hZ : ∀ q ∈ chart t.τ, ∀ V, Z (q ∘ f.symm, V ∘ σ.symm) = Z (q, V))
    {V : Config g.Y n} (hV : V ∈ chart (4 * t.τ)) {q : Config g.X n}
    (hq : q ∈ chart t.τ) :
    g.regularIntegrand φ t b U S Z (q ∘ f.symm) (V ∘ σ.symm) =
      g.regularIntegrand φ t b U S Z q V := by
  have hU := h.energy (q ∘ f.symm) ((chart_perm B.fine_joins _ q).mpr hq)
  have hS := h.centre (V ∘ σ.symm) ((chart_perm B.coarse_joins _ V).mpr hV)
  have fine_cancel : (q ∘ f.symm) ∘ f = q := by
    funext x
    simp
  have coarse_cancel : (V ∘ σ.symm) ∘ σ = V := by
    funext x
    simp
  rw [fine_cancel] at hU
  simp only [coarse_cancel] at hS
  have hres (x : g.X) :
      residualChord (q ∘ f.symm) (S (V ∘ σ.symm)) (f x) = residualChord q (S V) x := by
    simp only [residualChord, Function.comp_apply, Equiv.symm_apply_apply, ← hS]
  have hpen : t.Dres (q ∘ f.symm) (S (V ∘ σ.symm)) = t.Dres q (S V) := by
    unfold Tests.Dres
    rw [← Equiv.sum_comp f]
    simp only [hres]
  have hprod : (∏ x, t.ξ (residualChord (q ∘ f.symm) (S (V ∘ σ.symm)) x)) =
      ∏ x, t.ξ (residualChord q (S V) x) := by
    rw [← Equiv.prod_comp f]
    simp only [hres]
  have hW : g.Wzero φ (q ∘ f.symm) (V ∘ σ.symm) = g.Wzero φ q V := by
    unfold Grid.Wzero
    rw [← Equiv.sum_comp σ]
    simp only [noiseChord_perm h]
  rw [Grid.regularIntegrand, Grid.regularIntegrand, ← hU, hW, hpen, hZ _ hq, hprod]

/-- A grid isometry preserving the partition also preserves the regular factor. -/
theorem regularFactor_perm {g : Grid} {n : ℕ} {φ : ℝ → ℝ} {t : Tests} {b : ℝ}
    {U : Config g.X n → ℝ} {S : Config g.Y n → Config g.X n} {σ : g.Y ≃ g.Y} {f : g.X ≃ g.X}
    (hg : g.Legal) (h : GridIsometry g φ t.τ U S σ f)
    {Z : Config g.X n × Config g.Y n → ℝ}
    (hZ : ∀ q ∈ chart t.τ, ∀ V, Z (q ∘ f.symm, V ∘ σ.symm) = Z (q, V))
    {V : Config g.Y n} (hV : V ∈ chart (4 * t.τ)) :
    g.regularFactor φ t b U S Z (V ∘ σ) = g.regularFactor φ t b U S Z V := by
  obtain ⟨B⟩ := exists_bonds hg h.fine_dist h.coarse_dist
  have cancel : (V ∘ σ) ∘ σ.symm = V := by
    funext Y
    simp
  have hV' : V ∘ σ ∈ chart (4 * t.τ) :=
    (chart_perm B.coarse_joins _ (V ∘ σ)).mp (cancel.symm ▸ hV)
  let E := MeasurableEquiv.piCongrLeft (fun _ : g.X => Sph n) f
  have hE : ∀ q : Config g.X n, E q = q ∘ f.symm := by
    intro q
    funext x
    obtain ⟨x, rfl⟩ := f.surjective x
    simpa only [Function.comp_apply, Equiv.symm_apply_apply] using
      MeasurableEquiv.piCongrLeft_apply_apply f (β := fun _ => Sph n) q x
  have hm : MeasurePreserving E (productUnif g.X n) (productUnif g.X n) :=
    measurePreserving_piCongrLeft (fun _ => sphUnif n) f
  have hc : E ⁻¹' (chart t.τ) = chart t.τ := by
    ext q
    change E q ∈ chart t.τ ↔ q ∈ chart t.τ
    rw [hE]
    exact chart_perm B.fine_joins _ q
  unfold Grid.regularFactor
  rw [← hm.setIntegral_preimage_emb E.measurableEmbedding
    (fun q => g.regularIntegrand φ t b U S Z q V) (chart t.τ), hc]
  refine setIntegral_congr_fun (CompactLaws.isOpen_chart _).measurableSet fun q hq => ?_
  rw [hE]
  simpa only [cancel] using (regularIntegrand_perm h B hZ hV' hq).symm

end SigmaModel.ClockConditional

