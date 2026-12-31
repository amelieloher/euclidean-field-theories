module

public import SigmaModel.Proofs.Spin.Divergence.ResidualAssembly

/-!
# Consequences of the pointwise weighted velocity envelope
L3354–L3367. The cutoff derivative involves the total velocity, while the
actual field inherits the weighted decay at each site.
-/

public section

open scoped Matrix RealInnerProductSpace

namespace SigmaModel.SpinDivergence

open Bg LiftFlatScore
noncomputable section

variable {L r n : ℕ} [NeZero L] {G S : Type} [Fintype S]

theorem slice_velocity_bounds (D : ChartTransfer ((spinAux L r).Grp 0) G n)
    (u : ((spinAux L r).Grp 0 × Fin n → ℝ) → (spinAux L r).Grp 0 × Fin n → ℝ)
    (ι : S → (spinAux L r).Grp 0) (m : S → ℝ) (hm : ∀ y, 0 ≤ m y)
    (α C F K : ℝ) (hα : 0 < α) (hC : 0 ≤ C) (hF : 0 ≤ F) (hK : 0 ≤ K)
    (hfield : ∀ q x, ‖D.field u (ambientConfig q) (D.label x)‖ ≤
      F*D.noise*‖siteVector x (u (D.coords (ambientConfig q)))‖)
    (hcutoff : ∀ z v, |fderiv ℝ D.cutoff z v| ≤ K*∑ x, ‖siteVector x v‖)
    (hsite : ∀ z x, ‖siteVector x (u z)‖ ≤ C*D.noise*
      ∑ y, (spinInverseWeight α D.σ (((spinAux L r).per 0).dist x (ι y)))⁻¹*m y)
    (hsmall : K*(Fintype.card ((spinAux L r).Grp 0):ℝ)*C*D.noise*Fintype.card S ≤ 1)
    (hsmall' : F*C*D.noise^2*Fintype.card S ≤ 1) :
    let M := sSup (insert 0 (Set.range m))
    (∀ q x, ‖D.field u (ambientConfig q) (D.label x)‖ ≤ F*C*D.noise^2*
      ∑ y, (spinInverseWeight α D.σ (((spinAux L r).per 0).dist x (ι y)))⁻¹*m y) ∧
    (∀ z, |fderiv ℝ D.cutoff z (projectedCoords D.pole (u z))| ≤ M) ∧
    (∀ q x, ‖D.field u (ambientConfig q) (D.label x)‖ ≤ M) ∧
    ∀ q x t, 0 ≤ t → (∀ y, t ≤ ((spinAux L r).per 0).dist x (ι y)) →
      ‖D.field u (ambientConfig q) (D.label x)‖ ≤
        M*(F*C*D.noise^2*Fintype.card S*Real.exp (-α*t/D.σ^6)) := by
  intro M
  let X := spinAux L r
  have hM : 0 ≤ M := source_sup_nonneg m
  have hσ : 0 < D.σ := by linarith [D.sigma_ge]
  have hf (q : Config G n) (x : X.Grp 0) :
      ‖D.field u (ambientConfig q) (D.label x)‖ ≤ F*C*D.noise^2*
      ∑ y, (spinInverseWeight α D.σ ((X.per 0).dist x (ι y)))⁻¹*m y := by
    refine (hfield q x).trans ?_
    calc
      _ ≤ F*D.noise*(C*D.noise*∑ y, (spinInverseWeight α D.σ
          ((X.per 0).dist x (ι y)))⁻¹*m y) :=
        mul_le_mul_of_nonneg_left (hsite _ _) (mul_nonneg hF D.noise_pos.le)
      _ = _ := by ring
  refine ⟨hf,fun z => ?_,fun q x => ?_,fun q x t ht hfar => ?_⟩
  · refine (hcutoff z _).trans ?_
    have hs (x : X.Grp 0) : ‖siteVector x (projectedCoords D.pole (u z))‖ ≤
        C*D.noise*(Fintype.card S*M) :=
      (projected_site_norm D.pole (u z) x).trans ((hsite z x).trans
        (mul_le_mul_of_nonneg_left (weighted_source_sum_le α D.σ hα.le ι m hm x)
          (mul_nonneg hC D.noise_pos.le)))
    calc
      _ ≤ K*∑ _ : X.Grp 0, C*D.noise*(Fintype.card S*M) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hs x) hK
      _ = (K*(Fintype.card (X.Grp 0):ℝ)*C*D.noise*Fintype.card S)*M := by
        simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]; ring
      _ ≤ M := mul_le_of_le_one_left hM hsmall
  · refine (hf q x).trans ?_
    calc
      _ ≤ F*C*D.noise^2*(Fintype.card S*M) :=
        mul_le_mul_of_nonneg_left (weighted_source_sum_le α D.σ hα.le ι m hm x) (by positivity)
      _ = (F*C*D.noise^2*Fintype.card S)*M := by ring
      _ ≤ M := mul_le_of_le_one_left hM hsmall'
  · refine (hf q x).trans ?_
    calc
      _ ≤ F*C*D.noise^2*(Real.exp (-α*t/D.σ^6)*Fintype.card S*M) :=
        mul_le_mul_of_nonneg_left (weighted_source_sum_tail α D.σ hα.le hσ ι m hm x t ht hfar)
          (by positivity)
      _ = _ := by ring

end

end SigmaModel.SpinDivergence
