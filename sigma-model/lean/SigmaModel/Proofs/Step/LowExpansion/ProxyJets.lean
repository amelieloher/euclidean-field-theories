module

public import SigmaModel.Proofs.Step.LowExpansion.PathAtValue
public import SigmaModel.Proofs.Step.LowExpansion.JointPath
public import SigmaModel.Proofs.Step.LowExpansion.TailJets

/-! Ordinary jets of the common-pole approximation and its retained tail (L2038–L2061). -/

@[expose] public section

namespace SigmaModel.LowExpansionAux

open Classical LiftFlatScore

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n : ℕ} {X₀ : StepData} {K : ℝ} (P : PlaneInputs n X₀ K)
  (φ : E → Leg Lattice Lattice → Amb n) (x : E) (R : ℝ)

local notation "I" => X₀.shortIn n
local notation "Icut" => cutFormal (X₀.shortIn n) (X₀.M/1000)

include P in
/-- The ordinary rotation parameters are held variable while the final time is fixed. -/
theorem tail_spatial_jet (M : Finset (ℕ × ℕ)) (hM : M ⊆ polyOrders)
    (S : ∀ p : ℕ × ℕ, Lattice → Finset (Fin p.2 → Site 0 0 × Site 0 0))
    (hs : ∀ p ∈ M, ∀ o, ∀ r ∈ S p o, X₀.M/1000 ≤ LocNear.polyLength r)
    (Y : Lattice) (hK : 1 ≤ K) (hRK : K ≤ R)
    (hC : @ParameterCompositions (ℝ × E) _ _ n 16 R)
    (hφ : ∀ a, LiftFlatScore.JetAt 16 (fun z => φ z a) x R)
    (hg : 0 < X₀.eps) (hg₁ : X₀.eps ≤ 1)
    (hv : FormalInput.PathValues I (φ x) X₀.eps) :
    LiftFlatScore.JetAt 8 (fun z => (X₀.eps^2)⁻¹ * oldTail I (φ z) Y M S X₀.eps) x
      ((X₀.eps^2)⁻¹ * (3*Real.exp (-K⁻¹*(X₀.M/1000))*K) * R^18000050) := by
  have hR : 1 ≤ R := hK.trans hRK
  obtain ⟨A,hA⟩ := P.grid
  have ho := site_weight_finite (X₀.shortIn n) hA.lawful rfl rfl
  have D := joint_parameter_data I φ x R P.stencil (P.mass.mono hRK) hC hφ X₀.eps
    (by rw [abs_of_nonneg hg.le]; exact hg₁.trans hR) hv
  have hh := oldTail_jet I (fun z : ℝ × E => φ z.2) Prod.fst (X₀.eps,x) R D
    Y M hM ho (P.origin.mono hRK) S (inv_nonneg.mpr (zero_le_one.trans hK))
    (zero_le_one.trans hK) (fun p hp => P.family p (hM hp)) hs
  let L := ContinuousLinearMap.inr ℝ ℝ E
  have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound L zero_le_one (fun p => by
    change ‖((0:ℝ),p)‖ ≤ 1*‖p‖
    rw [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _),one_mul])
  have h' := LiftFlatScore.JetAt.affine (x := x) L (X₀.eps,0)
    (by simpa [L] using hh)
  rw [max_eq_left hL,one_pow,mul_one] at h'
  have h'' : LiftFlatScore.JetAt 16 (fun z => oldTail I (φ z) Y M S X₀.eps) x
      (3*Real.exp (-K⁻¹*(X₀.M/1000))*K*R^18000036) := by simpa [L] using h'
  have hκ : 0 ≤ (X₀.eps^2)⁻¹ := inv_nonneg.mpr (sq_nonneg _)
  have hp := (h''.smul ((X₀.eps^2)⁻¹)).mono
    (show ‖(X₀.eps^2)⁻¹‖ * _ ≤ (X₀.eps^2)⁻¹ *
      (3*Real.exp (-K⁻¹*(X₀.M/1000))*K) * R^18000050 by
      rw [Real.norm_of_nonneg hκ]
      calc
        _ = (X₀.eps^2)⁻¹*(3*Real.exp (-K⁻¹*(X₀.M/1000))*K)*R^18000036 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR (by decide))
          (by positivity))

  exact ⟨hp.smooth.of_le (by norm_num),fun k hk => hp.norm_le k (by omega)⟩

include P in
theorem proxy_remainders (Y : Lattice) (hK : 1 ≤ K) (hRK : K ≤ R)
    (hC : @ParameterCompositions (ℝ × E) _ _ n 16 R)
    (hφ : ∀ a, LiftFlatScore.JetAt 16 (fun z => φ z a) x R)
    (he : ∀ z, inner ℝ (φ z Leg.pole) (φ z Leg.pole) = 1)
    (ht : ∀ z y, inner ℝ (φ z Leg.pole) (φ z (Leg.out y)) = 0)
    (hg : 0 < X₀.eps) (hg₁ : X₀.eps ≤ 1)
    (hv : ∀ t ∈ Set.Icc 0 X₀.eps, FormalInput.PathValues I (φ x) t)
    (S : ∀ p : ℕ × ℕ, Lattice → Finset (Fin p.2 → Site 0 0 × Site 0 0))
    (hs : ∀ p ∈ polyOrders, ∀ o, ∀ r ∈ S p o, X₀.M/1000 ≤ LocNear.polyLength r) :
    let e := (X₀.eps^2)⁻¹ * (3*Real.exp (-K⁻¹*(X₀.M/1000))*K) * R^18000050
    LiftFlatScore.JetAt 8 (fun z =>
      (X₀.eps^2)⁻¹ * (FormalInput.pathNumerator Icut (φ z) Y X₀.eps -
        oldTail I (φ z) Y polyOrders S X₀.eps) -
      ∑ j ∈ Finset.range 8, X₀.eps^((j:ℤ)-2) *
        (PowerSeries.coeff j ((Icut).exponentAt Y)).eval (φ z)) x
      ((Nat.factorial 8 : ℝ) * (9*R^18000050*X₀.eps^6)+e) ∧
    LiftFlatScore.JetAt 8 (fun z =>
      (X₀.eps^2)⁻¹ * (FormalInput.highNumerator Icut (φ z) Y X₀.eps -
        oldTail I (φ z) Y (polyOrders.filter (·.1 = 2)) S X₀.eps)) x
      ((Nat.factorial 8 : ℝ) * (9*R^18000050*X₀.eps^4)+e) := by
  obtain ⟨A,hA⟩ := P.grid
  have hS := cutFormal_stencils I (X₀.M/1000) P.stencil
  have hM := cutFormal_fieldMass I (X₀.M/1000) P.fieldMass
  have hO := cutFormal_origin I (X₀.M/1000) hA.lawful rfl rfl
  have hB := cutFormal_mass I (X₀.M/1000) K P.mass
  have hv' (t : ℝ) (hmem : t ∈ Set.Icc 0 X₀.eps) :
      FormalInput.PathValues Icut (φ x) t :=
    ⟨(hv t hmem).out_unit,(hv t hmem).ref_unit,(hv t hmem).out_rad,
      (hv t hmem).chart_rad,(hv t hmem).mean_norm⟩
  have hr := joint_path_remainders Icut φ x R hS hM hO (hB.mono hRK)
    (P.cutOrigin.mono hRK) hC hφ he ht Y X₀.eps hg hg₁ hv'
  have ht₀ := tail_spatial_jet P φ x R polyOrders (Finset.Subset.refl _) S hs Y
    hK hRK hC hφ hg hg₁ (hv _ ⟨hg.le,le_rfl⟩)
  have ht₁ := tail_spatial_jet P φ x R (polyOrders.filter (·.1 = 2))
    (Finset.filter_subset _ _) S
    (fun p hp => hs p (Finset.mem_filter.mp hp).1) Y hK hRK hC hφ hg hg₁
      (hv _ ⟨hg.le,le_rfl⟩)
  dsimp only
  constructor
  · apply (hr.1.sub ht₀).congr
    filter_upwards [] with z
    ring
  · apply (hr.2.sub ht₁).congr
    filter_upwards [] with z
    ring

end SigmaModel.LowExpansionAux


