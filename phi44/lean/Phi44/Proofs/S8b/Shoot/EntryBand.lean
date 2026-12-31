module

public import Phi44.Defs.S8b.Flow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith

/-! Initial band and its independence once the entry walls are crossed
(paper lines 2256–2260 and 2297, deviation D-S8b-1). -/

namespace Phi44.Proofs

open Set

/-- On the initial band the level-zero wall test is the preimage under
the unique fitted mass coordinate. -/
public theorem shooting_wallSet_zero {b Q M : ℕ} [NeZero b] [NeZero Q]
    {θ g θ' A Cbar K' : ℝ} {n i : ℕ} {ν r gm : ℕ → ℝ → ℝ}
    (hu : UniqueFlowCoords b Q M θ g (schedAt b n θ') 0
      {mass | |mass - bandCentre (schedAt b n θ' 0)| ≤ Cbar * g})
    (hc : IsFlowCoords b Q M θ g (schedAt b n θ') 0
      {mass | |mass - bandCentre (schedAt b n θ' 0)| ≤ Cbar * g} ν r gm) :
    WallSet b Q M θ g n θ' i A Cbar K' 0 =
      Icc (bandCentre (schedAt b n θ' 0) - Cbar * g) (bandCentre (schedAt b n θ' 0) + Cbar * g) ∩
        r 0 ⁻¹' Icc
          (-(A * couplingScale g i * (b : ℝ) ^ (2 * ((0 : ℤ) - i))) -
            K' * couplingScale g 0 ^ 2)
          (K' * couplingScale g 0 ^ 2) := by
  let center := bandCentre (schedAt b n θ' 0)
  have he (mass : ℝ) : |mass - center| ≤ Cbar * g ↔
      mass ∈ Icc (center - Cbar * g) (center + Cbar * g) := by
    constructor
    · intro h
      exact ⟨by linarith only [(abs_le.mp h).1], by linarith only [(abs_le.mp h).2]⟩
    · intro h
      exact abs_le.mpr ⟨by linarith only [h.1], by linarith only [h.2]⟩
  ext mass
  constructor
  · intro hm
    obtain ⟨hb, hw⟩ := hm
    obtain ⟨v, q, G, hcoords, hlo, hhi⟩ := hw 0 le_rfl
    have hc' : (v, q, G) = (ν 0 mass, r 0 mass, gm 0 mass) :=
      (hu 0 le_rfl mass hb).unique hcoords (hc 0 le_rfl mass hb)
    have hr : q = r 0 mass := congrArg (fun c : ℝ × ℝ × ℝ => c.2.1) hc'
    exact ⟨(he mass).mp hb, hr ▸ hlo, hr ▸ hhi⟩
  · rintro ⟨hb, hlo, hhi⟩
    have hb' := (he mass).mpr hb
    refine ⟨hb', fun m hm => ?_⟩
    have heq : m = 0 := Nat.le_zero.mp hm
    subst m
    exact ⟨ν 0 mass, r 0 mass, gm 0 mass, hc 0 le_rfl mass hb', hlo, hhi⟩

/-- A wider band gives the same shooting sets at every level if its
level-zero wall set already lies within the smaller band. -/
public theorem shooting_wallSet_band_stable {b Q M : ℕ} [NeZero b] [NeZero Q]
    {θ g θ' A C₀ C₁ K' : ℝ} {n i j : ℕ} (hg : 0 ≤ g) (hC : C₀ ≤ C₁)
    (hbase : ∀ mass ∈ WallSet b Q M θ g n θ' i A C₁ K' 0,
      |mass - bandCentre (schedAt b n θ' 0)| ≤ C₀ * g) :
    WallSet b Q M θ g n θ' i A C₁ K' j = WallSet b Q M θ g n θ' i A C₀ K' j := by
  ext mass
  constructor
  · intro h
    exact ⟨hbase mass ⟨h.1, fun m hm => h.2 m (hm.trans (Nat.zero_le j))⟩, h.2⟩
  · intro h
    exact ⟨h.1.trans (mul_le_mul_of_nonneg_right hC hg), h.2⟩

/-- A uniform lower derivative bound and a bound at the center give the
initial wall crossings at both ends of a sufficiently wide band. -/
public theorem shooting_entry_crossing {f : ℝ → ℝ} {center g Cbar D A K' a : ℝ}
    (hg : 0 < g) (hC : 4 * (A + 1) + 2 * D ≤ Cbar)
    (hA : 0 ≤ A) (hD : 0 ≤ D) (ha : a ≤ A * g) (hK : K' * g ^ 2 ≤ g)
    (hf : DifferentiableOn ℝ f (Icc (center - Cbar * g) (center + Cbar * g)))
    (hd : ∀ l ∈ Ioo (center - Cbar * g) (center + Cbar * g), 1 / 2 ≤ deriv f l)
    (hcenter : |f center| ≤ D * g) :
    f (center - Cbar * g) < -a - K' * g ^ 2 ∧ K' * g ^ 2 < f (center + Cbar * g) := by
  have hC₀ : 0 < Cbar := by linarith only [hC, hA, hD]
  have hpos := mul_pos hC₀ hg
  have hl : center - Cbar * g < center := by linarith only [hpos]
  have hr : center < center + Cbar * g := by linarith only [hpos]
  have hsL : Icc (center - Cbar * g) center ⊆ Icc (center - Cbar * g) (center + Cbar * g) :=
    Icc_subset_Icc le_rfl hr.le
  have hsR : Icc center (center + Cbar * g) ⊆ Icc (center - Cbar * g) (center + Cbar * g) :=
    Icc_subset_Icc hl.le le_rfl
  have hiL : Ioo (center - Cbar * g) center ⊆ Ioo (center - Cbar * g) (center + Cbar * g) :=
    Ioo_subset_Ioo le_rfl hr.le
  have hiR : Ioo center (center + Cbar * g) ⊆ Ioo (center - Cbar * g) (center + Cbar * g) :=
    Ioo_subset_Ioo hl.le le_rfl
  have hf' : DifferentiableOn ℝ f (Ioo (center - Cbar * g) (center + Cbar * g)) :=
    hf.mono Ioo_subset_Icc_self
  obtain ⟨x, hx, hL⟩ := exists_deriv_eq_slope f hl (hf.continuousOn.mono hsL) (hf'.mono hiL)
  obtain ⟨y, hy, hR⟩ := exists_deriv_eq_slope f hr (hf.continuousOn.mono hsR) (hf'.mono hiR)
  have hhL := (le_div_iff₀ (sub_pos.mpr hl)).mp (hL ▸ hd x (hiL hx))
  have hhR := (le_div_iff₀ (sub_pos.mpr hr)).mp (hR ▸ hd y (hiR hy))
  have hscale := mul_le_mul_of_nonneg_right hC hg.le
  exact ⟨by nlinarith only [hhL, (abs_le.mp hcenter).2, hscale, hK, ha, hg,
      mul_nonneg hA hg.le],
    by nlinarith only [hhR, (abs_le.mp hcenter).1, hscale, hK, hg, mul_nonneg hA hg.le]⟩

end Phi44.Proofs
