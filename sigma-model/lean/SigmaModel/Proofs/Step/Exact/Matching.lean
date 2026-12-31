module

public import SigmaModel.Proofs.Step.Exact.Reconstruction
public import SigmaModel.Proofs.Step.Exact.EnergySeries

/-! Successive splitting by degree and affine subtraction (L1964–L1968). -/

public section

namespace SigmaModel.ExactMatch

open Classical FormalContraction

private def Outer (F : Gram Lattice Lattice) : Prop :=
  ∀ m, MvPowerSeries.coeff m F ≠ 0 →
    ∀ s ∈ m.support, ∃ Y Z, s = s(Leg.out Y, Leg.out Z)

private theorem outer_sub {F G : Gram Lattice Lattice} (hF : Outer F) (hG : Outer G) :
    Outer (F-G) := by
  intro m hm
  by_cases h : MvPowerSeries.coeff m F = 0
  · apply hG m
    intro h'
    exact hm (by simp [h,h'])
  · exact hF m h

private theorem outer_smul {F : Gram Lattice Lattice} (hF : Outer F) (t : ℝ) :
    Outer (t • F) := fun m hm => hF m (fun h => hm (by simp [h]))

private theorem degree_zero_eq (m : Monomial) : degree m = 0 ↔ m = 0 := by
  constructor
  · intro h
    ext s
    rw [Finsupp.zero_apply]
    by_contra hs
    have ht := Finset.single_le_sum (s := m.support) (f := fun s => m s)
      (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr hs)
    rw [degree_eq, Finsupp.sum] at h
    omega
  · rintro rfl
    exact map_zero degree

theorem degree_affine (F : Gram Lattice Lattice) (H : Gram Lattice Lattice)
    (ρ : ℝ) (hρ : 0 < ρ) {g : StepGrid} {N M : ℝ}
    (hF : F.NormLe (anchorWeight g Periods.plane Periods.plane ρ 0) N)
    (hH : H.NormLe (anchorWeight g Periods.plane Periods.plane ρ 0) M)
    (hHaff : affineCoef H = 1) :
    HasSum (fun r : Pairs 1 => coefFamily 1 (F - affineCoef F • H) r *
      dispInner (r 0).1 (r 0).2) 0 := by
  have hF' := family_of_anchor_norm hρ (by norm_num : 0 ≤ (0 : ℝ)) (by linarith)
    (h := 1) hF
  have hH' := family_of_anchor_norm hρ (by norm_num : 0 ≤ (0 : ℝ)) (by linarith)
    (h := 1) hH
  rw [coefFamily_sub, coefFamily_smul]
  have h₁ := (affine_abs_summable (by norm_num : 0 ≤ (0 : ℝ)) hF').of_abs.hasSum
  have h₂ := (affine_abs_summable (by norm_num : 0 ≤ (0 : ℝ)) hH').of_abs.hasSum
  change HasSum (fun r => (coefFamily 1 F r - affineCoef F * coefFamily 1 H r) *
    dispInner (r 0).1 (r 0).2) 0
  have hsum := h₁.sub (h₂.mul_left (affineCoef F))
  change HasSum _ (affineCoef F - affineCoef F * affineCoef H) at hsum
  rw [hHaff, mul_one, sub_self] at hsum
  simpa only [sub_mul, mul_assoc] using hsum

private theorem recon_one (F H : Gram Lattice Lattice) (sym : Finset (Bool × Bool × Bool))
    (hs : sym.Nonempty) (hF : ∀ γ ∈ sym, Gram.IsMoved (symMap γ) F F)
    (hH : ∀ γ ∈ sym, Gram.IsMoved (symMap γ) H H)
    (hoF : Outer F) (hoH : Outer H)
    (ha : HasSum (fun r : Pairs 1 => coefFamily 1 (F - affineCoef F • H) r *
      dispInner (r 0).1 (r 0).2) 0) (m : Monomial) :
    MvPowerSeries.coeff m (polySeries sym (coefFamily 1 (F - affineCoef F • H))) =
      if degree m = 1 then MvPowerSeries.coeff m (F - affineCoef F • H) else 0 := by
  apply polySeries_reconstruct _ _ _ hs
    (fun γ hγ => (hF γ hγ).sub ((hH γ hγ).smul _))
    (outer_sub hoF (outer_smul hoH _))
  intro _
  simpa only [Fin.sum_univ_one] using ha

private theorem recon_other {h : ℕ} (hh : h ≠ 1) (F : Gram Lattice Lattice)
    (sym : Finset (Bool × Bool × Bool)) (hs : sym.Nonempty)
    (hF : ∀ γ ∈ sym, Gram.IsMoved (symMap γ) F F) (hoF : Outer F) (m : Monomial) :
    MvPowerSeries.coeff m (polySeries sym (coefFamily h F)) =
      if degree m = h then MvPowerSeries.coeff m F else 0 :=
  polySeries_reconstruct F h sym hs hF hoF (fun h => (hh h).elim) m

private theorem hom_coeff_zero {F : Gram Lattice Lattice} {d : ℕ} (hF : OuterHom d F)
    {m : Monomial} (hm : degree m ≠ d) : MvPowerSeries.coeff m F = 0 := by
  by_contra hn
  exact hm (hF m hn).1

private theorem outerLe_coeff_zero {F : Gram Lattice Lattice} {d : ℕ} (hF : F.IsOuterLe d)
    {m : Monomial} (hm : d < degree m) : MvPowerSeries.coeff m F = 0 := by
  by_contra hn
  rw [degree_eq] at hm
  exact (not_le_of_gt hm) (hF m hn).2

/-- Algebraic data needed to match the two low-order series. -/
structure MatchData (I : FormalInput Lattice Lattice) : Prop where
  nonempty : I.sym.Nonempty
  outer₂ : (I.second 0).IsOuterLe 2
  outer₄ : (I.fourth 0).IsOuterLe 3
  energy₂ : OuterHom 1 (I.energyCoef 2)
  energy₄ : OuterHom 2 (I.energyCoef 4)
  symmetry₂ : ∀ γ ∈ I.sym, Gram.IsMoved (symMap γ) (I.second 0) (I.second 0)
  symmetry₄ : ∀ γ ∈ I.sym, Gram.IsMoved (symMap γ) (I.fourth 0) (I.fourth 0)
  symEnergy : ∀ γ ∈ I.sym, ∀ j, Gram.IsMoved (symMap γ) (I.energyCoef j) (I.energyCoef j)
  affine₂ : HasSum (fun r : Pairs 1 => coefFamily 1
      (I.second 0 - affineCoef (I.second 0) • I.energyCoef 2) r *
        dispInner (r 0).1 (r 0).2) 0
  affine₄ : HasSum (fun r : Pairs 1 => coefFamily 1
      (I.fourth 0 - affineCoef (I.fourth 0) • I.energyCoef 2) r *
        dispInner (r 0).1 (r 0).2) 0

variable {I : FormalInput Lattice Lattice}

private theorem recon_second_one (h : MatchData I) (m : Monomial) :
    MvPowerSeries.coeff m (polySeries I.sym ((formalStep I).poly 1 1)) =
      if degree m = 1 then MvPowerSeries.coeff m
        (I.second 0 - (formalStep I).α • I.energyCoef 2) else 0 :=
  recon_one _ _ _ h.nonempty h.symmetry₂ (fun γ hg => h.symEnergy γ hg 2)
    (fun m hm => (h.outer₂ m hm).1) (fun m hm => (h.energy₂ m hm).2) h.affine₂ m

private theorem recon_second_two (h : MatchData I) (m : Monomial) :
    MvPowerSeries.coeff m (polySeries I.sym ((formalStep I).poly 1 2)) =
      if degree m = 2 then MvPowerSeries.coeff m (I.second 0) else 0 :=
  recon_other (by decide) _ _ h.nonempty h.symmetry₂ (fun m hm => (h.outer₂ m hm).1) m

private theorem recon_fourth_one (h : MatchData I) (m : Monomial) :
    MvPowerSeries.coeff m (polySeries I.sym ((formalStep I).poly 2 1)) =
      if degree m = 1 then MvPowerSeries.coeff m
        (I.fourth 0 - (formalStep I).ζ • I.energyCoef 2) else 0 :=
  recon_one _ _ _ h.nonempty h.symmetry₄ (fun γ hg => h.symEnergy γ hg 2)
    (fun m hm => (h.outer₄ m hm).1) (fun m hm => (h.energy₂ m hm).2) h.affine₄ m

private theorem recon_fourth_two (h : MatchData I) (m : Monomial) :
    MvPowerSeries.coeff m (polySeries I.sym ((formalStep I).poly 2 2)) =
      if degree m = 2 then MvPowerSeries.coeff m (I.fourth 0 -
        (formalStep I).α • I.energyCoef 4 - (formalStep I).α • I.second 0) else 0 :=
  recon_other (by decide) _ _ h.nonempty
    (fun γ hg => ((h.symmetry₄ γ hg).sub ((h.symEnergy γ hg 4).smul _)).sub
      ((h.symmetry₂ γ hg).smul _))
    (outer_sub (outer_sub (fun m hm => (h.outer₄ m hm).1)
      (outer_smul (fun m hm => (h.energy₄ m hm).2) _))
      (outer_smul (fun m hm => (h.outer₂ m hm).1) _)) m

private theorem recon_fourth_three (h : MatchData I) (m : Monomial) :
    MvPowerSeries.coeff m (polySeries I.sym ((formalStep I).poly 2 3)) =
      if degree m = 3 then MvPowerSeries.coeff m (I.fourth 0) else 0 :=
  recon_other (by decide) _ _ h.nonempty h.symmetry₄ (fun m hm => (h.outer₄ m hm).1) m

theorem match_second (h : MatchData I) :
    let R := formalStep I
    I.second 0 = MvPowerSeries.C R.d₂ + R.α • I.energyCoef 2 +
      polySeries I.sym (R.poly 1 1) + polySeries I.sym (R.poly 1 2) := by
  dsimp only
  ext m
  rw [map_add, map_add, map_add, MvPowerSeries.coeff_C, MvPowerSeries.coeff_smul,
    recon_second_one h, recon_second_two h]
  simp only [map_sub, MvPowerSeries.coeff_smul]
  by_cases h0 : m = 0
  · subst m
    simp [hom_coeff_zero h.energy₂ (show degree 0 ≠ 1 by simp), formalStep]
  · rw [ite_eq_right h0]
    by_cases h1 : degree m = 1
    · simp [h1]
    · by_cases h2 : degree m = 2
      · simp [h2, hom_coeff_zero h.energy₂ h1]
      · have hd : 2 < degree m := by
          have hne : degree m ≠ 0 := fun he => h0 ((degree_zero_eq m).mp he)
          omega
        simp [h1, h2, hom_coeff_zero h.energy₂ h1, outerLe_coeff_zero h.outer₂ hd]

theorem match_fourth (h : MatchData I) :
    let R := formalStep I
    I.fourth 0 = MvPowerSeries.C R.d₄ + R.ζ • I.energyCoef 2 + R.α • I.energyCoef 4 +
      polySeries I.sym (R.poly 2 1) + polySeries I.sym (R.poly 2 2) +
      R.α • polySeries I.sym (R.poly 1 2) + polySeries I.sym (R.poly 2 3) := by
  dsimp only
  ext m
  simp only [map_add, MvPowerSeries.coeff_smul, MvPowerSeries.coeff_C,
    recon_fourth_one h, recon_fourth_two h, recon_second_two h, recon_fourth_three h,
    map_sub]
  by_cases h0 : m = 0
  · subst m
    simp [hom_coeff_zero h.energy₂ (show degree 0 ≠ 1 by simp),
      hom_coeff_zero h.energy₄ (show degree 0 ≠ 2 by simp), formalStep]
  · rw [ite_eq_right h0]
    by_cases h1 : degree m = 1
    · have he₂ : degree m ≠ 2 := by omega
      simp [h1, hom_coeff_zero h.energy₄ he₂]
    · by_cases h2 : degree m = 2
      · simp [h2, hom_coeff_zero h.energy₂ h1]
        ring
      · by_cases h3 : degree m = 3
        · simp [h3, hom_coeff_zero h.energy₂ h1, hom_coeff_zero h.energy₄ h2]
        · have hd : 3 < degree m := by
            have hne : degree m ≠ 0 := fun he => h0 ((degree_zero_eq m).mp he)
            omega
          simp [h1, h2, h3, hom_coeff_zero h.energy₂ h1, hom_coeff_zero h.energy₄ h2,
            outerLe_coeff_zero h.outer₄ hd]

end SigmaModel.ExactMatch
