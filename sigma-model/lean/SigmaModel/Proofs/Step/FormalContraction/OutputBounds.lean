module

public import SigmaModel.Proofs.Step.FormalContraction.ScaleBounds

/-!
# Output bounds and comparison of the scalar subtractions
L1964–L1968, L1986 and L6851–L6857. The extraction of a family and the affine
coefficient are bounded linear operations at a smaller external rate.
-/

@[expose] public section

namespace SigmaModel.FormalContraction

open Classical

noncomputable def collectionConstant (σ ρ : ℝ) : ℝ :=
  (1 + 2*polyWeight σ (1,0)^2) * ((1 + 6/ρ)^3)^6

theorem collectionConstant_pos {σ ρ : ℝ} (hρ : 0 < ρ) :
    0 < collectionConstant σ ρ := by unfold collectionConstant; positivity

theorem collect_uniform {g : StepGrid} {ρ σ K : ℝ}
    (hρ : 0 < ρ) (hσ : 0 ≤ σ) (hσρ : σ ≤ ρ/2) {F : Gram Lattice Lattice}
    (hF : F.NormLe (anchorWeight g Periods.plane Periods.plane ρ 0) K)
    (h : ℕ) (hh : h ≤ 3) :
    FamilyLe σ (collectionConstant σ ρ*K) (coefFamily h F) := by
  have hC : 1 ≤ (1 + 6/ρ)^3 := by
    apply one_le_pow₀
    have : 0 ≤ 6/ρ := by positivity
    linarith
  apply bound_mono (family_of_anchor_norm hρ hσ hσρ hF)
  unfold collectionConstant
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hC (by omega)) (by positivity)) (norm_nonneg hF)

private theorem constant_bound {ω : Leg Lattice Lattice → ℝ} {F : Gram Lattice Lattice}
    {K : ℝ} (hF : F.NormLe ω K) : |MvPowerSeries.coeff 0 F| ≤ K := by
  simpa using hF.2 {0}

private theorem affine_norm_difference {g : StepGrid} {ρ σ K t : ℝ}
    (hρ : 0 < ρ) (hσ : 0 ≤ σ) (hσρ : σ ≤ ρ/2)
    {F G : Gram Lattice Lattice}
    (hF : F.NormLe (anchorWeight g Periods.plane Periods.plane ρ 0) K)
    (hG : G.NormLe (anchorWeight g Periods.plane Periods.plane ρ 0) K)
    (hD : (F-G).NormLe (anchorWeight g Periods.plane Periods.plane ρ 0) (K*t)) :
    |affineCoef F - affineCoef G| ≤ collectionConstant σ ρ*(K*t) := by
  rw [← affine_sub hσ (collect_uniform hρ hσ hσρ hF 1 (by decide))
    (collect_uniform hρ hσ hσρ hG 1 (by decide))]
  exact affine_bound hσ (collect_uniform hρ hσ hσρ hD 1 (by decide))

private theorem norm_scalar_product_diff {ω : Leg Lattice Lattice → ℝ}
    {F G : Gram Lattice Lattice} {a b K M t : ℝ} (hF : F.NormLe ω K)
    (hD : (F-G).NormLe ω (K*t)) (hDscalar : |a-b| ≤ M*t) (hb : |b| ≤ M) :
    (a • F-b • G).NormLe ω (2*M*K*t) := by
  rw [show a • F-b • G = (a-b) • F + b • (F-G) by module]
  refine norm_mono (norm_add (norm_smul hF _) (norm_smul hD _)) ?_
  calc
    _ ≤ M*t*K + M*(K*t) := add_le_add
      (mul_le_mul_of_nonneg_right hDscalar (norm_nonneg hF))
      (mul_le_mul_of_nonneg_right hb (norm_nonneg hD))
    _ = _ := by ring

/-- Uniform bounds and differences for the four scalars and the five extracted families. -/
theorem output_of_series {I J : FormalInput Lattice Lattice} {ρ σ K t : ℝ}
    (hρ : 0 < ρ) (hσ : 0 ≤ σ) (hσρ : σ ≤ ρ/2) (hK : 0 < K) (ht : 0 ≤ t)
    (_hGrid : I.grid = J.grid)
    (hI : StepSeriesBounds I (anchorWeight I.grid Periods.plane Periods.plane ρ 0) K)
    (hJ : StepSeriesBounds J (anchorWeight I.grid Periods.plane Periods.plane ρ 0) K)
    (hD : StepSeriesDifference I J (anchorWeight I.grid Periods.plane Periods.plane ρ 0) (K*t)) :
    let R := formalStep I
    let S := formalStep J
    let C := collectionConstant σ ρ
    let L := 1 + 2*K + 2*C*K + C*(K+4*C*K^2)
    InBox (fun _ => σ) (fun _ => L) R.poly ∧ |R.d₂|+|R.d₄|+|R.α|+|R.ζ| ≤ L ∧
      InBox (fun _ => σ) (fun _ => L*t) (R.poly-S.poly) ∧
        |R.α-S.α|+|R.ζ-S.ζ| ≤ L*t := by
  let R := formalStep I
  let S := formalStep J
  let C := collectionConstant σ ρ
  let M := C*K
  let L := 1 + 2*K + 2*C*K + C*(K+4*C*K^2)
  let ω := anchorWeight I.grid Periods.plane Periods.plane ρ 0
  have hC : 0 < C := collectionConstant_pos hρ
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hMKt : 0 ≤ M*K*t := mul_nonneg (mul_nonneg hM hK.le) ht
  have hA : |R.α| ≤ M := affine_bound hσ (collect_uniform hρ hσ hσρ hI.second 1 (by decide))
  have hZ : |R.ζ| ≤ M := affine_bound hσ (collect_uniform hρ hσ hσρ hI.fourth 1 (by decide))
  have hA' : |S.α| ≤ M := affine_bound hσ (collect_uniform hρ hσ hσρ hJ.second 1 (by decide))
  have hZ' : |S.ζ| ≤ M := affine_bound hσ (collect_uniform hρ hσ hσρ hJ.fourth 1 (by decide))
  have hΔA : |R.α-S.α| ≤ M*t :=
    (affine_norm_difference hρ hσ hσρ hI.second hJ.second hD.second).trans_eq (by dsimp [M]; ring)
  have hΔZ : |R.ζ-S.ζ| ≤ M*t :=
    (affine_norm_difference hρ hσ hσρ hI.fourth hJ.fourth hD.fourth).trans_eq (by dsimp [M]; ring)
  have hE2 := norm_mono (norm_smul hI.energy₂ R.α) (mul_le_mul_of_nonneg_right hA hK.le)
  have hE4 := norm_mono (norm_smul hI.energy₄ R.α) (mul_le_mul_of_nonneg_right hA hK.le)
  have hS2 := norm_mono (norm_smul hI.second R.α) (mul_le_mul_of_nonneg_right hA hK.le)
  have hZ2 := norm_mono (norm_smul hI.energy₂ R.ζ) (mul_le_mul_of_nonneg_right hZ hK.le)
  have hDE2 := norm_scalar_product_diff hI.energy₂ hD.energy₂ hΔA hA'
  have hDE4 := norm_scalar_product_diff hI.energy₄ hD.energy₄ hΔA hA'
  have hDS2 := norm_scalar_product_diff hI.second hD.second hΔA hA'
  have hDZ2 := norm_scalar_product_diff hI.energy₂ hD.energy₂ hΔZ hZ'
  have collect (F : Gram Lattice Lattice) (N : ℝ) (hF : F.NormLe ω N)
      (h : ℕ) (hh : h ≤ 3) (hN : N ≤ K+4*M*K) :
      FamilyLe σ L (coefFamily h F) := by
    apply bound_mono (collect_uniform hρ hσ hσρ hF h hh)
    refine (mul_le_mul_of_nonneg_left hN hC.le).trans ?_
    dsimp [L,M]
    linarith [mul_nonneg hC.le hK.le]
  have collectD (F : Gram Lattice Lattice) (N : ℝ) (hF : F.NormLe ω N)
      (h : ℕ) (hh : h ≤ 3) (hN : N ≤ (K+4*M*K)*t) :
      FamilyLe σ (L*t) (coefFamily h F) := by
    apply bound_mono (collect_uniform hρ hσ hσρ hF h hh)
    refine (mul_le_mul_of_nonneg_left hN hC.le).trans ?_
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ ht
    dsimp [L,M]
    linarith [mul_nonneg hC.le hK.le]
  refine ⟨?_,?_,?_,?_⟩
  · intro p hp
    simp only [polyOrders,Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl
    · exact collect _ _ hI.second 2 (by decide) (le_add_of_nonneg_right (by positivity))
    · exact collect _ _ (norm_sub hI.second hE2) 1 (by decide) (by nlinarith [hMKt])
    · exact collect _ _ hI.fourth 3 (by decide) (le_add_of_nonneg_right (by positivity))
    · exact collect _ _ (norm_sub (norm_sub hI.fourth hE4) hS2) 2 (by decide) (by nlinarith [hMKt])
    · exact collect _ _ (norm_sub hI.fourth hZ2) 1 (by decide) (by nlinarith [hMKt])
  · have hd2 : |R.d₂| ≤ K := constant_bound hI.second
    have hd4 : |R.d₄| ≤ K := constant_bound hI.fourth
    dsimp [L,M] at *
    nlinarith [mul_nonneg hC.le (show 0 ≤ K+4*C*K^2 by positivity)]
  · intro p hp
    simp only [polyOrders,Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl
    · change FamilyLe σ (L*t) (coefFamily 2 (I.second 0) - coefFamily 2 (J.second 0))
      rw [← coefFamily_sub]
      exact collectD _ _ hD.second 2 (by decide) (by nlinarith [hMKt])
    · change FamilyLe σ (L*t)
        (coefFamily 1 (I.second 0-R.α • I.energyCoef 2) -
          coefFamily 1 (J.second 0-S.α • J.energyCoef 2))
      rw [← coefFamily_sub, show (I.second 0-R.α • I.energyCoef 2) -
        (J.second 0-S.α • J.energyCoef 2) =
        (I.second 0-J.second 0)-(R.α • I.energyCoef 2-S.α • J.energyCoef 2) by abel]
      exact collectD _ _ (norm_sub hD.second hDE2) 1 (by decide) (by nlinarith [hMKt])
    · change FamilyLe σ (L*t) (coefFamily 3 (I.fourth 0) - coefFamily 3 (J.fourth 0))
      rw [← coefFamily_sub]
      exact collectD _ _ hD.fourth 3 (by decide) (by nlinarith [hMKt])
    · change FamilyLe σ (L*t)
        (coefFamily 2 (I.fourth 0-R.α • I.energyCoef 4-R.α • I.second 0) -
          coefFamily 2 (J.fourth 0-S.α • J.energyCoef 4-S.α • J.second 0))
      rw [← coefFamily_sub, show (I.fourth 0-R.α • I.energyCoef 4-R.α • I.second 0) -
        (J.fourth 0-S.α • J.energyCoef 4-S.α • J.second 0) =
        (I.fourth 0-J.fourth 0)-(R.α • I.energyCoef 4-S.α • J.energyCoef 4) -
          (R.α • I.second 0-S.α • J.second 0) by abel]
      exact collectD _ _ (norm_sub (norm_sub hD.fourth hDE4) hDS2) 2 (by decide)
        (by nlinarith [hMKt])
    · change FamilyLe σ (L*t)
        (coefFamily 1 (I.fourth 0-R.ζ • I.energyCoef 2) -
          coefFamily 1 (J.fourth 0-S.ζ • J.energyCoef 2))
      rw [← coefFamily_sub, show (I.fourth 0-R.ζ • I.energyCoef 2) -
        (J.fourth 0-S.ζ • J.energyCoef 2) =
        (I.fourth 0-J.fourth 0)-(R.ζ • I.energyCoef 2-S.ζ • J.energyCoef 2) by abel]
      exact collectD _ _ (norm_sub hD.fourth hDZ2) 1 (by decide) (by nlinarith [hMKt])
  · have hl : 2*M ≤ L := by
      dsimp [L,M]
      linarith [mul_nonneg hC.le (show 0 ≤ K+4*C*K^2 by positivity)]
    exact (add_le_add hΔA hΔZ).trans ((by linarith : M*t+M*t ≤ (2*M)*t).trans
      (mul_le_mul_of_nonneg_right hl ht))

end SigmaModel.FormalContraction

