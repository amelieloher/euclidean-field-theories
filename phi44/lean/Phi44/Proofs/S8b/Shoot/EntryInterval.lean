module

public import Phi44.Defs.S8b.Flow
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Phi44.Proofs.S8b.Shoot.EntryBand
import Phi44.Proofs.S8b.Shoot.Intervals
public import Phi44.Proofs.S8b.Shoot.Allowance
import Phi44.Proofs.S8b.Shoot.EntryScalars
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! The retained closed interval at the initial level and the buffered
band comparison (paper line 2297). -/

namespace Phi44.Proofs

open Set

variable {b Q M : ℕ} [NeZero b] [NeZero Q]

/-- At level zero the bare-mass band contains an interior interval mapped
in increasing order onto the prescribed walls. -/
public theorem shooting_entry_interval {θ g θ' A Cbar K' D : ℝ} {n i : ℕ}
    (hb : 1 < b) (hg : 0 < g) (hA : 0 ≤ A) (hD : 0 ≤ D) (hK : 0 < K')
    (hC : 4 * (A + 1) + 2 * D ≤ Cbar) (hKg : K' * g ^ 2 ≤ g)
    {ν r gm : ℕ → ℝ → ℝ}
    (ht : schedAt b n θ' 0 ∈ Ioc (0 : ℝ) (1 / 4))
    (hbuf : 2 * Cbar * g ≤ 1 / 4)
    (hu : UniqueFlowCoords b Q M θ g (schedAt b n θ') 0
      (Ioo (bandCentre (schedAt b n θ' 0) - 2 * Cbar * g)
        (bandCentre (schedAt b n θ' 0) + 2 * Cbar * g)))
    (hc : IsFlowCoords b Q M θ g (schedAt b n θ') 0
      (Ioo (bandCentre (schedAt b n θ' 0) - 2 * Cbar * g)
        (bandCentre (schedAt b n θ' 0) + 2 * Cbar * g)) ν r gm)
    (hr : ContDiffOn ℝ 1 (r 0)
      (Ioo (bandCentre (schedAt b n θ' 0) - 2 * Cbar * g)
        (bandCentre (schedAt b n θ' 0) + 2 * Cbar * g)))
    (hder : ∀ l ∈ Ioo (bandCentre (schedAt b n θ' 0) - 2 * Cbar * g)
        (bandCentre (schedAt b n θ' 0) + 2 * Cbar * g), 1 / 2 ≤ deriv (r 0) l)
    (happrox : ∀ l ∈ Ioo (bandCentre (schedAt b n θ' 0) - 2 * Cbar * g)
        (bandCentre (schedAt b n θ' 0) + 2 * Cbar * g),
      |r 0 l - ((1 + l / 64)⁻¹ * l - schedAt b n θ' 0)| ≤ D * g) :
    let center := bandCentre (schedAt b n θ' 0)
    let a := shootAllowance b g A i 0
    ∃ α β, center - Cbar * g < α ∧ α < β ∧ β < center + Cbar * g ∧
      WallSet b Q M θ g n θ' i A Cbar K' 0 = Icc α β ∧
      StrictMonoOn (r 0) (Icc α β) ∧ r 0 '' Icc α β = Icc (-a - K' * g ^ 2) (K' * g ^ 2) ∧
      ∀ j, WallSet b Q M θ g n θ' i A Cbar K' j =
        WallSet b Q M θ g n θ' i A (4 * (A + 1) + 2 * D) K' j := by
  intro center a
  let L := center - Cbar * g
  let U := center + Cbar * g
  let S := Ioo (center - 2 * Cbar * g) (center + 2 * Cbar * g)
  have hCb : 0 < Cbar := by linarith only [hC, hA, hD]
  have hpos := mul_pos hCb hg
  have hLU : L < U := by dsimp [L, U]; linarith only [hpos]
  have hsub : Icc L U ⊆ S := by
    intro l hl
    change center - Cbar * g ≤ l ∧ l ≤ center + Cbar * g at hl
    change center - 2 * Cbar * g < l ∧ l < center + 2 * Cbar * g
    exact ⟨by linarith only [hl.1, hpos], by linarith only [hl.2, hpos]⟩
  have hcenter : center ∈ S := by
    dsimp [S]
    constructor <;> nlinarith only [hpos]
  have hcenter' := (shooting_entry_band_inside ht.1.le ht.2 hbuf) (Ioo_subset_Icc_self hcenter)
  have hzero := shooting_entry_gaussian_mass hcenter'.1.le ht.1.le ht.2
  change |(1 + center / 64)⁻¹ * center - schedAt b n θ' 0| ≤ 2 * |center - center| at hzero
  rw [sub_self center, abs_zero, mul_zero] at hzero
  have hzero' := abs_eq_zero.mp (le_antisymm hzero (abs_nonneg _))
  have hrCenter : |r 0 center| ≤ D * g := by simpa only [hzero', sub_zero] using happrox center hcenter
  have hdiff : DifferentiableOn ℝ (r 0) (Icc L U) :=
    (hr.mono hsub).differentiableOn (by norm_num)
  have hpos' (l : ℝ) (hl : l ∈ Ioo L U) : 1 / 2 ≤ deriv (r 0) l :=
    hder l (hsub (Ioo_subset_Icc_self hl))
  have hm : StrictMonoOn (r 0) (Icc L U) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc L U) hdiff.continuousOn
    intro l hl
    rw [interior_Icc] at hl
    exact (by norm_num : (0 : ℝ) < 1 / 2).trans_le (hpos' l hl)
  obtain ⟨ha₀, ha⟩ := shooting_allowance_bounds hb (Nat.zero_le i) hg hA
  rw [shooting_couplingScale_zero] at ha
  have ha' : a ≤ A * g := ha
  obtain ⟨hleft, hright⟩ := shooting_entry_crossing hg hC hA hD ha' hKg hdiff hpos' hrCenter
  have hwalls : -a - K' * g ^ 2 < K' * g ^ 2 := by
    have hh := mul_pos hK (sq_pos_of_pos hg)
    nlinarith only [show 0 ≤ a from ha₀, hh]
  obtain ⟨α, β, hα, hαβ, hβ, he, hm', him⟩ :=
    shooting_interval_cut hLU hwalls hdiff.continuousOn hm hleft hright
  have hband (l : ℝ) (hl : |l - center| ≤ Cbar * g) : l ∈ S := hsub
    ⟨by dsimp [L]; linarith only [(abs_le.mp hl).1],
      by dsimp [U]; linarith only [(abs_le.mp hl).2]⟩
  have hw := shooting_wallSet_zero (b := b) (Q := Q) (M := M) (θ := θ) (g := g)
    (n := n) (θ' := θ') (i := i) (A := A) (Cbar := Cbar) (K' := K')
    (fun m hm l hl => hu m hm l (hband l hl)) (fun m hm l hl => hc m hm l (hband l hl))
  have hw' : WallSet b Q M θ g n θ' i A Cbar K' 0 = Icc L U ∩ r 0 ⁻¹' Icc
      (-a - K' * g ^ 2) (K' * g ^ 2) := by
    rw [hw, shooting_couplingScale_zero]
    rfl
  refine ⟨α, β, hα, hαβ, hβ, hw'.trans he, hm', him, ?_⟩
  intro j
  apply shooting_wallSet_band_stable hg.le hC
  let T := 4 * (A + 1) + 2 * D
  have hT : 0 < T := by dsimp [T]; linarith only [hA, hD]
  have hTC : T * g ≤ Cbar * g := mul_le_mul_of_nonneg_right hC hg.le
  let l := center - T * g
  let u := center + T * g
  have hl : l ∈ Icc L U := ⟨by dsimp [l, L]; linarith only [hTC],
    by dsimp [l, U]; linarith only [hpos, mul_pos hT hg]⟩
  have hu' : u ∈ Icc L U := ⟨by dsimp [u, L]; linarith only [hpos, mul_pos hT hg],
    by dsimp [u, U]; linarith only [hTC]⟩
  have hI : Icc l u ⊆ Icc L U := Icc_subset_Icc hl.1 hu'.2
  obtain ⟨hbelow, habove⟩ := shooting_entry_crossing hg (le_refl T) hA hD ha' hKg
    (hdiff.mono hI) (fun x hx => hder x (hsub (hI (Ioo_subset_Icc_self hx)))) hrCenter
  intro mass hmass
  rw [hw'] at hmass
  change mass ∈ Icc L U ∧ r 0 mass ∈ Icc (-a - K' * g ^ 2) (K' * g ^ 2) at hmass
  have hlow : l ≤ mass := by
    by_contra! hlt
    exact (not_lt_of_ge hmass.2.1) ((hm hmass.1 hl hlt).trans hbelow)
  have hhigh : mass ≤ u := by
    by_contra! hlt
    exact (not_lt_of_ge hmass.2.2) (habove.trans (hm hu' hmass.1 hlt))
  change |mass - center| ≤ T * g
  exact abs_le.mpr ⟨by dsimp [l] at hlow; linarith only [hlow],
    by dsimp [u] at hhigh; linarith only [hhigh]⟩

end Phi44.Proofs
