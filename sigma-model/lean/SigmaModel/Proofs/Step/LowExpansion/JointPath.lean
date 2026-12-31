module

public import SigmaModel.Proofs.Step.LowExpansion.HighJets
public import SigmaModel.Proofs.Step.LowExpansion.PathRemainders

/-! Insert the time and rotation coordinates into the numerator jet bounds (L2038). -/

public section

namespace SigmaModel.LowExpansionAux

open LiftFlatScore

variable {E X X' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [AddCommGroup X] [AddCommGroup X'] {n : ℕ}
  (I : FormalInput X X') (φ : E → Leg X X' → Amb n) (x : E) (R : ℝ)

theorem joint_parameter_data (hS : FiniteFieldStencils I) (hB : StencilMass I R)
    (hC : @ParameterCompositions (ℝ × E) _ _ n 16 R)
    (hφ : ∀ a, LiftFlatScore.JetAt 16 (fun z => φ z a) x R)
    (t : ℝ) (ht : |t| ≤ R) (hv : FormalInput.PathValues I (φ x) t) :
    FormalInput.ParameterData (r := 16) I (fun z : ℝ × E => φ z.2) Prod.fst (t,x) R := by
  have hR : 1 ≤ R := by linarith [hC.two]
  let F : (ℝ × E) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ E
  let G : (ℝ × E) →L[ℝ] E := ContinuousLinearMap.snd ℝ ℝ E
  have hF : ‖F‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound F zero_le_one (fun p => by
    change ‖p.1‖ ≤ 1*‖p‖
    rw [one_mul,Prod.norm_def]
    exact le_max_left _ _)
  have hG : ‖G‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound G zero_le_one (fun p => by
    change ‖p.2‖ ≤ 1*‖p‖
    rw [one_mul,Prod.norm_def]
    exact le_max_right _ _)
  refine ⟨hS,hB,hC,?_,?_,hv⟩
  · change LiftFlatScore.JetAt 16 (⇑F) (t,x) R
    refine ⟨F.contDiff.contDiffAt,fun k hk => ?_⟩
    cases k with
    | zero =>
      rw [norm_iteratedFDeriv_zero]
      exact ht
    | succ k =>
      rw [← norm_iteratedFDeriv_fderiv, show fderiv ℝ (⇑F) = fun _ => F from
        funext fun y => F.fderiv]
      cases k with
      | zero =>
        rw [norm_iteratedFDeriv_zero]
        exact hF.trans hR
      | succ k => simp [iteratedFDeriv_succ_const,zero_le_one.trans hR]
  · intro a
    have hh := LiftFlatScore.JetAt.affine (x := (t,x)) G 0
      (by simpa [G] using hφ a)
    have hh' : LiftFlatScore.JetAt 16 (fun z : ℝ × E => φ z.2 a) (t,x)
        (R * (max 1 ‖G‖) ^ 16) := by
      simpa [G] using hh
    rw [max_eq_left hG,one_pow,mul_one] at hh'
    exact hh'

variable (hS : FiniteFieldStencils I) (hM : FormalInput.FieldMass I)
  (hO : OriginStencils I) (hB : StencilMass I R) (hO' : OriginMass I R)
  (hC : @ParameterCompositions (ℝ × E) _ _ n 16 R)
  (hφ : ∀ a, LiftFlatScore.JetAt 16 (fun z => φ z a) x R)
  (he : ∀ z, inner ℝ (φ z Leg.pole) (φ z Leg.pole) = 1)
  (ht : ∀ z y, inner ℝ (φ z Leg.pole) (φ z (Leg.out y)) = 0)

include hS hM hO hB hO' hC hφ he ht in
theorem joint_path_remainders (Y : X') (g : ℝ) (hg : 0 < g) (hg₁ : g ≤ 1)
    (hv : ∀ t ∈ Set.Icc 0 g, FormalInput.PathValues I (φ x) t) :
    LiftFlatScore.JetAt 8 (fun z => (g^2)⁻¹ * FormalInput.pathNumerator I (φ z) Y g -
      ∑ j ∈ Finset.range 8, g ^ ((j:ℤ)-2) *
        (PowerSeries.coeff j (I.exponentAt Y)).eval (φ z)) x
      ((Nat.factorial 8 : ℝ) * (9*R^18000050*g^6)) ∧
    LiftFlatScore.JetAt 8 (fun z => (g^2)⁻¹ * FormalInput.highNumerator I (φ z) Y g) x
      ((Nat.factorial 8 : ℝ) * (9*R^18000050*g^4)) := by
  have hR : 1 ≤ R := by linarith [hC.two]
  have hD (t : ℝ) (ht' : t ∈ Set.Icc 0 g) :=
    joint_parameter_data I φ x R hS hB hC hφ t
      (by rw [abs_of_nonneg ht'.1]; exact ht'.2.trans (hg₁.trans hR)) (hv t ht')
  refine ⟨numerator_remainder I φ Y hS hM hO he ht hg (by positivity) (fun t ht' => ?_),
    high_remainder I φ Y hS hM hO he ht hg (by positivity) (fun t ht' => ?_)⟩
  · exact FormalInput.numerator_jet I _ Prod.fst _ R (hD t ht') hO hO' Y
  · have hh := FormalInput.highNumerator_jet I _ Prod.fst _ R (hD t ht') hO hO' Y
    exact ⟨hh.smooth.of_le (by norm_num),fun k hk => hh.norm_le k (by omega)⟩

end SigmaModel.LowExpansionAux
