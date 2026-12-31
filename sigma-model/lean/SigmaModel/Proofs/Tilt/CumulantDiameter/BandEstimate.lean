module

public import SigmaModel.Proofs.Tilt.CumulantDiameter.LocalSquare
import SigmaModel.Proofs.Excess.Bands.Closed.CountBandsCyclic
import SigmaModel.Proofs.Excess.LocalBands.Closed.CountBandsLocal

/-! Localized and cyclic band estimates for `TiltCumulantDiameter`, P2:L5249 and L7320–L7343. -/

public section

open Finset SigmaModel.TiltPathTranslates
open scoped ENNReal

namespace SigmaModel.TiltCumulantDiameter

/-- Use the localized band estimate when the common square fits into the reduced
period. In the other case the cyclic estimate already has the desired prefactor. -/
theorem exists_band_estimate (n : ℕ) (hn : 3 ≤ n) :
    ∃ β₀ : ℝ, 1 ≤ β₀ ∧ ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ β ≥ β₀, ∀ (R s b : ℕ) [NeZero R], 3 ≤ R → 2 * s ≤ R →
      C * rBeta n β ≤ s → s ≤ b → ∀ (o : Site R R) (S T : Finset (Site R R)),
      S ∪ T ⊆ square o b → CountBandsSeparated s S T →
      countBandTV (n := n) β S T ≤
        ENNReal.ofReal (C * Real.sqrt ((6 * b : ℝ) / s) * Real.exp (-(c * s / rBeta n β))) := by
  obtain ⟨C₁, c₁, β₁, hC₁, hc₁, _, hcyc⟩ := CountBandsCyclic.proof n hn
  obtain ⟨C₂, c₂, β₂, hC₂, hc₂, _, hloc⟩ := CountBandsLocal.proof n hn
  let C := max C₁ C₂
  let c := min c₁ c₂
  refine ⟨max 1 (max β₁ β₂), le_max_left _ _, C, c, hC₁.trans_le (le_max_left _ _),
    lt_min hc₁ hc₂, ?_⟩
  intro β hβ R s b _ hR hs hscale hsb o S T hsub hsep
  have hβ' := (le_max_right 1 (max β₁ β₂)).trans hβ
  have hr : 0 < rBeta n β := Real.exp_pos _
  have hC1 := le_max_left C₁ C₂
  have hC2 := le_max_right C₁ C₂
  have hc1 := min_le_left c₁ c₂
  have hc2 := min_le_right c₁ c₂
  by_cases h : 6 * b < R
  · apply (hloc β ((le_max_right β₁ β₂).trans hβ') R s b hR hs
      ((mul_le_mul_of_nonneg_right hC2 hr.le).trans hscale) hsb h o S T hsub hsep).trans
    apply ENNReal.ofReal_le_ofReal
    gcongr
  · apply (hcyc β ((le_max_left β₁ β₂).trans hβ') R s hR hs
      ((mul_le_mul_of_nonneg_right hC1 hr.le).trans hscale) S T hsep).trans
    apply ENNReal.ofReal_le_ofReal
    have hR' : (R : ℝ) ≤ 6 * b := by exact_mod_cast (le_of_not_gt h)
    gcongr

private theorem coarse_cut_sizes {p H d : ℕ} (hp : 0 < p) (hH : 0 < H)
    (hd : 2 * (p + 1) * (4 * H + 2) ≤ d) :
    let K := 2 * (p + 1)
    let g := d / K
    let G := g + 1 - 2 * H
    0 < g ∧ 2 * H ≤ g ∧ G ≤ g ∧ g ≤ d ∧ H ≤ d ∧
      2 * ((p + 1) * g) ≤ d ∧ d ≤ (2 * K) * G := by
  dsimp only
  let K := 2 * (p + 1)
  let g := d / K
  let G := g + 1 - 2 * H
  have hK : 0 < K := by dsimp [K]; omega
  have hbig : 4 * H + 2 ≤ g := (Nat.le_div_iff_mul_le hK).mpr (by simpa [K, mul_comm] using hd)
  have hgd : g ≤ d := Nat.div_le_self _ _
  have hgd' : K * g ≤ d := Nat.mul_comm g K ▸ Nat.div_mul_le_self d K
  have hlt : d ≤ K * (g + 1) := by
    have h := Nat.div_add_mod d K
    have hm := Nat.mod_lt d hK
    change K * g + d % K = d at h
    rw [Nat.mul_succ]
    omega
  have hG : g + 1 ≤ 2 * G := by dsimp [G]; omega
  change 0 < g ∧ 2 * H ≤ g ∧ G ≤ g ∧ g ≤ d ∧ H ≤ d ∧
    2 * ((p + 1) * g) ≤ d ∧ d ≤ (2 * K) * G
  refine ⟨by omega, by omega, by dsimp [G]; omega, hgd, by omega, ?_, ?_⟩
  · simpa only [K, mul_assoc] using hgd'
  · exact hlt.trans ((Nat.mul_le_mul_left K hG).trans (le_of_eq (by ac_rfl)))

/-- At large diameter, some nontrivial split of the anchors has exponentially small
TV between the joint and product spin restrictions. -/
theorem exists_footprint_tv_bound (n : ℕ) (hn : 3 ≤ n) :
    ∃ β₀ : ℝ, 1 ≤ β₀ ∧ ∀ (p H : ℕ), 0 < p → 0 < H → ∀ a : ℝ, 0 < a →
      ∃ D : ℕ, ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ β ≥ β₀, ∀ (m B : ℕ) [NeZero m] [NeZero (m * B)], 3 ≤ m → 0 < B →
      a * rBeta n β ≤ B → ∀ (x : Fin p → Site m m) (i k : Fin p)
      (F : Fin p → Finset (Site (m * B) (m * B))),
      (∀ j, siteDist (x j) (x i) ≤ siteDist (x k) (x i)) →
      (∀ j, ∀ y ∈ F j, ∃ δ₁ δ₂ : ℤ, δ₁.natAbs ≤ H * B ∧ δ₂.natAbs ≤ H * B ∧
        y.1 = scaleHom m B _ (Nat.mul_comm _ _) (x j).1 + δ₁ ∧
        y.2 = scaleHom m B _ (Nat.mul_comm _ _) (x j).2 + δ₂) →
      D ≤ siteDist (x k) (x i) →
      ∃ I : Finset (Fin p), I.Nonempty ∧ I ≠ univ ∧
        countBandTV (n := n) β (bandSites F I) (bandSites F (univ \ I)) ≤
          ENNReal.ofReal (C * Real.exp (-c * siteDist (x k) (x i))) := by
  obtain ⟨β₀, hβ₀, C, c, hC, hc, hband⟩ := exists_band_estimate n hn
  refine ⟨β₀, hβ₀, ?_⟩
  intro p H hp hH a ha
  let K := 2 * (p + 1)
  let η := a / (2 * K)
  have hK : 0 < K := by dsimp [K]; omega
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨D₀, hD₀⟩ := exists_nat_ge (C / η)
  refine ⟨max D₀ (K * (4 * H + 2)), C * Real.sqrt (60 * K), c * η, by positivity,
    mul_pos hc hη, ?_⟩
  intro β hβ m B _ _ hm hB hscale x i k F hd hF hD
  let d := siteDist (x k) (x i)
  let g := d / K
  let G := g + 1 - 2 * H
  let s := G * B
  let b := (2 * (d + H) + 1) * B
  have hD₁ : D₀ ≤ d := (le_max_left _ _).trans hD
  have hD₂ : K * (4 * H + 2) ≤ d := (le_max_right _ _).trans hD
  obtain ⟨hg, hHg, hGg, hgd, hHd, hcut, hratio⟩ := coarse_cut_sizes hp hH hD₂
  change 0 < g at hg
  change 2 * H ≤ g at hHg
  change G ≤ g at hGg
  change g ≤ d at hgd
  change 2 * ((p + 1) * g) ≤ d at hcut
  change d ≤ (2 * K) * G at hratio
  have hd' : 0 < d := hg.trans_le hgd
  have hG : 0 < G := by dsimp [G]; omega
  have hcoords : ∃ first, (p + 1) * g ≤
      (bandCoord first (x k) - bandCoord first (x i)).valMinAbs.natAbs := by
    have hcut' := hcut
    unfold d siteDist at hcut'
    by_cases h : (p + 1) * g ≤ ((x k).1 - (x i).1).valMinAbs.natAbs
    · exact ⟨true, by simpa [bandCoord] using h⟩
    · refine ⟨false, ?_⟩
      simp only [bandCoord, Bool.false_eq_true, ite_false]
      omega
  obtain ⟨first, hfirst⟩ := hcoords
  obtain ⟨I, hI, hIc, hsep⟩ := separate_footprints x F first i k hg hHg hfirst
    (fun j y hy => by
      obtain ⟨δ₁, δ₂, hδ₁, hδ₂, hy₁, hy₂⟩ := hF j y hy
      cases first
      · exact ⟨δ₂, hδ₂, hy₂⟩
      · exact ⟨δ₁, hδ₁, hy₁⟩)
  obtain ⟨o, ho⟩ := footprints_subset_square hB x F i hd hF
  have hsub : bandSites F I ∪ bandSites F (univ \ I) ⊆ square o b := by
    apply Subset.trans _ ho
    intro y hy
    rcases mem_union.mp hy with h | h <;>
      obtain ⟨j, _, hj⟩ := mem_bandSites.mp h <;>
      exact mem_bandSites.mpr ⟨j, mem_univ _, hj⟩
  have hd_m : d ≤ m := by
    unfold d siteDist
    have h₁ := ZMod.natAbs_valMinAbs_le ((x k).1 - (x i).1)
    have h₂ := ZMod.natAbs_valMinAbs_le ((x k).2 - (x i).2)
    omega
  have h2s : 2 * s ≤ m * B := by
    dsimp [s]
    rw [← mul_assoc]
    apply Nat.mul_le_mul_right
    refine le_trans ?_ (hcut.trans hd_m)
    have h := Nat.le_mul_of_pos_left g (show 0 < p + 1 by omega)
    omega
  have hsb : s ≤ b := Nat.mul_le_mul_right _ (by omega)
  have hR : 3 ≤ m * B := hm.trans (Nat.le_mul_of_pos_right _ hB)
  have hs_pos : 0 < s := Nat.mul_pos hG hB
  have hr : 0 < rBeta n β := Real.exp_pos _
  have hscale' : η * d ≤ (s : ℝ) / rBeta n β := by
    have ht : (d : ℝ) ≤ 2 * K * G := by exact_mod_cast hratio
    have hr' : a ≤ (B : ℝ) / rBeta n β := (le_div_iff₀ hr).mpr hscale
    calc
      _ ≤ η * (2 * K * G) := mul_le_mul_of_nonneg_left ht hη.le
      _ = (G : ℝ) * a := by
        dsimp [η]
        have h : (2 * (K : ℝ)) ≠ 0 := by positivity
        field_simp
      _ ≤ _ := by
        dsimp [s]
        push_cast
        rw [mul_div_assoc]
        gcongr
  have hsmall : C * rBeta n β ≤ s := by
    apply (le_div_iff₀ hr).mp
    have ht : C ≤ η * D₀ := by simpa [mul_comm] using (div_le_iff₀ hη).mp hD₀
    exact ht.trans ((mul_le_mul_of_nonneg_left (by exact_mod_cast hD₁) hη.le).trans hscale')
  have hsize : (6 * b : ℝ) / s ≤ 60 * K := by
    have hb : 2 * (d + H) + 1 ≤ 5 * d := by omega
    have hbr : (2 * (d + H) + 1 : ℝ) ≤ 5 * d := by exact_mod_cast hb
    have hrat : (d : ℝ) ≤ 2 * K * G := by exact_mod_cast hratio
    apply (div_le_iff₀ (by exact_mod_cast hs_pos)).mpr
    dsimp [b, s]
    push_cast
    have hb' : (2 * (d + H) + 1 : ℝ) ≤ 10 * K * G :=
      hbr.trans (by nlinarith only [hrat])
    have hh := mul_le_mul_of_nonneg_right hb' (show 0 ≤ (B : ℝ) by positivity)
    nlinarith only [hh]
  refine ⟨I, hI, hIc, (hband β hβ _ s b hR h2s hsmall hsb o _ _ hsub hsep).trans ?_⟩
  apply ENNReal.ofReal_le_ofReal
  have he : -(c * (s : ℝ) / rBeta n β) ≤ -(c * η) * d := by
    rw [mul_div_assoc, neg_mul, mul_assoc, ← neg_mul]
    simpa only [neg_mul] using neg_le_neg (mul_le_mul_of_nonneg_left hscale' hc.le)
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (Real.sqrt_le_sqrt hsize) (Real.exp_le_exp.mpr he)
      (Real.exp_pos _).le (Real.sqrt_nonneg _)) hC.le

end SigmaModel.TiltCumulantDiameter
