module

public import Phi44.Proofs.S1011.Qdiff.Readout
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The estimates for the profiles and the two averaging laws
(paper lines 3650–3658). -/

open MeasureTheory
open scoped Matrix

namespace Phi44.Proofs

public theorem qdiff_terminal {b N i : ℕ} [NeZero b] [NeZero N]
    {ρ t νm ν ν' gm g g' U W B ε I F : ℝ}
    (H₁ H₂ : TorusField N → ℝ)
    (hρ : 0 < ρ) (hU0 : 0 ≤ U) (hW : 0 ≤ W) (hWU : W ≤ U) (hB : 0 ≤ B)
    (hSU : convexExpMass (ρ / 4) ^ 4 ≤ U)
    (hGU : (2 * convexExpMass ρ ^ 2 *
      (1 + 2 * (2 * B) * (2 * Real.exp (B / 2) * convexExpMass ρ) * convexExpMass ρ ^ 2)) ≤ U)
    (hε : 0 ≤ ε) (hIz : gm ^ 3 ≤ I) (hIe : ε ≤ I)
    (hgm : gm ∈ Set.Icc (0 : ℝ) 1) (hg : 0 ≤ g) (hg' : 0 ≤ g')
    (hx : g ≤ U * gm) (hx' : g' ≤ U ^ 2 * gm)
    (hνm : νm ∈ Set.Icc (1 / 2 : ℝ) 2)
    (hv : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (hv' : ν' ∈ Set.Icc (1 / 2 : ℝ) 2)
    (hν : |ν - νm| ≤ U * gm) (hcoord : |ν - ν'| ≤ U * (g ^ 2 + gm ^ 3))
    (hq0 : |ν ^ 2 * g - ν' ^ 2 * g'| ≤ U * gm ^ 2)
    (hga : ∀ l ν₀, ν₀ ∈ Set.Icc (1 / 2 : ℝ) 2 →
      (refCov b l N ν₀ t).PosDef ∧ ∀ p q, |refCov b l N ν₀ t p q| ≤ B)
    (hCov : ∀ (l : ℕ), ∀ u ∈ Set.Icc (1 / 2 : ℝ) 2, ∀ u' ∈ Set.Icc (1 / 2 : ℝ) 2, ∀ p q,
      |refCov b l N u t p q - refCov b l N u' t p q| ≤ U * |u - u'|)
    (hLong : ∀ u ∈ Set.Icc (1 / 2 : ℝ) 2, ∀ p q,
      |refCov b i N u t p q - refCov b (i - 1) N u t p q| ≤ U * ε)
    (hpNorm : ∀ u ∈ Set.Icc (1 / 2 : ℝ) 2, ∀ u' ∈ Set.Icc (1 / 2 : ℝ) 2,
      norm4 ρ (fun xs => quarticProfile b i N u t xs - quarticProfile b i N u' t xs) ≤ U ^ 2 * |u - u'|)
    (hPmatch : ∀ u ∈ Set.Icc (1 / 2 : ℝ) 2,
      norm4 ρ (fun xs => quarticProfile b i N u t xs - quarticProfile b (i - 1) N u t xs) ≤ U * ε)
    (hH₁ : IsRegularEnergy H₁) (hH₂ : IsRegularEnergy H₂)
    (hA6 : ∀ xs, |refAvgDeriv b i N ν t 6 H₁ xs| ≤ W * g ^ 2 * env ρ 1 xs)
    (hA8 : ∀ φ xs, |derivEntry 8 H₁ φ xs| ≤ W * g ^ 2 * envGrowth ρ 1 xs φ)
    (hB6 : ∀ xs, |refAvgDeriv b (i - 1) N ν' t 6 H₂ xs| ≤ W * g' ^ 2 * env ρ 1 xs)
    (hB8 : ∀ φ xs, |derivEntry 8 H₂ φ xs| ≤ W * g' ^ 2 * envGrowth ρ 1 xs φ)
    (hF : norm4 ρ (fun xs => coordF4 b i N t H₁ ν g xs - coordF4 b (i - 1) N t H₂ ν' g' xs) ≤ F) :
    norm4 ρ (fun xs => refAvgDeriv b i N νm t 4 (fun ψ => H₁ ψ - H₂ ψ) xs -
      6 * (ν ^ 2 * g - ν' ^ 2 * g') * quarticProfile b i N νm t xs) ≤
      U ^ 7 * I + (U ^ 7 * (U ^ 4 + 2 * U ^ 2) + U ^ 8) * I +
        (6 * ((U ^ 4 + 4 * U ^ 5 * (U ^ 2 + 1) + 4 * U ^ 3) * I) + F) := by
  have hgm0 := hgm.1
  let S := convexExpMass (ρ / 4) ^ 4
  let G := 2 * convexExpMass ρ ^ 2 *
    (1 + 2 * (2 * B) * (2 * Real.exp (B / 2) * convexExpMass ρ) * convexExpMass ρ ^ 2)
  let CP := U ^ 4 + 4 * U ^ 5 * (U ^ 2 + 1) + 4 * U ^ 3
  let CB := U ^ 7 * (U ^ 4 + 2 * U ^ 2) + U ^ 8
  let Z := gm ^ 3
  have hZ : 0 ≤ Z := pow_nonneg hgm.1 _
  have hν' : |ν - ν'| ≤ U * (U ^ 2 + 1) * gm ^ 2 := by
    have hh := hcoord
    have h₁ := pow_le_pow_left₀ hg hx 2
    have h₂ : Z ≤ gm ^ 2 := by dsimp only [Z]; simpa only [pow_succ, mul_one] using mul_le_mul_of_nonneg_left hgm.2 (sq_nonneg _)
    refine hh.trans ((mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hU0).trans_eq ?_)
    ring
  have hν₀' : |ν' - νm| ≤ (U ^ 3 + 2 * U) * gm := by
    rw [show ν' - νm = -(ν - ν') + (ν - νm) by ring]
    rw [show (U ^ 3 + 2 * U) * gm = (U * (U ^ 2 + 1)) * gm + U * gm by ring]
    refine (abs_add_le ..).trans (add_le_add ?_ hν)
    rw [abs_neg]
    exact hν'.trans (mul_le_mul_of_nonneg_left
      (by simpa only [pow_two, mul_one] using mul_le_mul_of_nonneg_left hgm.2 hgm.1) (by positivity))
  have hmove (l : ℕ) {ν z A₀ : ℝ} {H : TorusField (N) → ℝ}
      (hH : IsRegularEnergy H) (hν₀ : ν ∈ Set.Icc (1 / 2 : ℝ) 2)
      (hA₀ : 0 ≤ A₀)
      (hCD : ∀ p q, |refCov b i (N) (νm) (t) p q - refCov b l (N) ν (t) p q| ≤ A₀)
      (h6 : ∀ xs, |refAvgDeriv b l (N) ν (t) 6 H xs| ≤ (W * z ^ 2) * env ρ 1 xs)
      (h8 : ∀ φ xs, |derivEntry 8 H φ xs| ≤ (W * z ^ 2) * envGrowth ρ 1 xs φ) :
      norm4 ρ (fun xs => refAvgDeriv b i (N) (νm) (t) 4 H xs -
        refAvgDeriv b l (N) ν (t) 4 H xs) ≤ (U ^ 3 * z ^ 2) * A₀ := by
    let C₀ := refCov b l (N) ν (t)
    let C₁ := refCov b i (N) (νm) (t)
    let A₁ := min A₀ (2 * B)
    obtain ⟨hc₀, hC₀⟩ := hga l ν hν₀
    obtain ⟨hc₁, hC₁⟩ := hga i νm hνm
    have hA₁ : 0 ≤ A₁ := le_min hA₀ (by positivity)
    have hh (p q : TorusSite (N)) : |C₁ p q - C₀ p q| ≤ A₁ := by
      exact le_min (hCD p q) ((abs_sub _ _).trans ((add_le_add (hC₁ p q) (hC₀ p q)).trans_eq (by ring)))
    have hh' : ∀ xs, |refAvgDeriv b i (N) (νm) (t) 4 H xs -
        refAvgDeriv b l (N) ν (t) 4 H xs| ≤ G * (W * z ^ 2) * A₁ * env ρ 1 xs :=
      qdiff_fourth_average hH hc₀ hc₁ hρ (by positivity) hA₁ (min_le_right _ _)
        (fun p => (le_abs_self _).trans (hC₀ p p)) (fun p => (le_abs_self _).trans (hC₁ p p))
        hh h6 h8
    refine (qdiff_norm_env hρ (by dsimp only [G]; have := convexExpMass_pos hρ; positivity) hh').trans ?_
    change G * (W * z ^ 2) * A₁ * S ≤ _
    calc
      _ = (G * (W) * S) * z ^ 2 * A₁ := by ring
      _ ≤ _ := by rw [show U ^ 3 = U * U * U by ring]; gcongr; exact min_le_left _ _
  have hmoveA : norm4 ρ (fun xs => refAvgDeriv b i (N) (νm) (t) 4 (H₁) xs -
      refAvgDeriv b i (N) (ν) (t) 4 (H₁) xs) ≤ U ^ 7 * I := by
    have h := hmove i hH₁ hv (show 0 ≤ U ^ 2 * gm by positivity)
      (fun p q => (hCov i νm hνm ν hv p q).trans (by rw [abs_sub_comm]; exact (mul_le_mul_of_nonneg_left hν hU0).trans_eq (by ring)))
      hA6 hA8
    refine h.trans ?_
    calc
      _ ≤ (U ^ 3 * (U * gm) ^ 2) * (U ^ 2 * gm) := by gcongr
      _ = U ^ 7 * Z := by dsimp only [Z]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hIz (by positivity)
  have hmoveB : norm4 ρ (fun xs => refAvgDeriv b i (N) (νm) (t) 4 (H₂) xs -
      refAvgDeriv b (i - 1) (N) (ν') (t) 4 (H₂) xs) ≤ CB * I := by
    let Δ := (U ^ 4 + 2 * U ^ 2) * gm + U * ε
    have hΔ : 0 ≤ Δ := by dsimp only [Δ]; positivity
    have hh (p q : TorusSite (N)) :
        |refCov b i (N) (νm) (t) p q - refCov b (i - 1) (N) (ν') (t) p q| ≤ Δ := by
      let d := refCov b (i - 1) (N) (νm) (t) p q
      let a := refCov b i (N) (νm) (t) p q
      let c := refCov b (i - 1) (N) (ν') (t) p q
      change |a - c| ≤ _
      rw [show a - c = (a - d) + (d - c) by ring]
      have h₁ : |a - d| ≤ U * ε := hLong νm hνm p q
      have h₂ : |d - c| ≤ U * ((U ^ 3 + 2 * U) * gm) :=
        (hCov (i - 1) νm hνm ν' hv' p q).trans
          (mul_le_mul_of_nonneg_left (by simpa only [abs_sub_comm νm ν'] using hν₀') hU0)
      exact ((abs_add_le ..).trans (add_le_add h₁ h₂)).trans_eq (by dsimp only [Δ]; ring)
    have h := hmove (i - 1) hH₂ hv' hΔ hh hB6 hB8
    refine h.trans ?_
    calc
      _ ≤ (U ^ 3 * (U ^ 2 * gm) ^ 2) * Δ := by gcongr
      _ = U ^ 7 * (U ^ 4 + 2 * U ^ 2) * Z + U ^ 8 * (gm ^ 2 * ε) := by dsimp only [Z, Δ]; ring
      _ ≤ CB * I := by
        dsimp only [CB]
        rw [add_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left hIz (by positivity))
          (mul_le_mul_of_nonneg_left
            ((mul_le_of_le_one_left hε (pow_le_one₀ hgm.1 hgm.2)).trans hIe) (by positivity))
  have hprofile : norm4 ρ (fun xs =>
      ν ^ 2 * g * quarticProfile b i (N) (ν) (t) xs -
      ν' ^ 2 * g' * quarticProfile b (i - 1) (N) (ν') (t) xs -
      (ν ^ 2 * g - ν' ^ 2 * g') * quarticProfile b i (N) (νm) (t) xs) ≤ CP * I := by
    have hq : |ν ^ 2 * g - ν' ^ 2 * g'| ≤ U * gm ^ 2 :=
      hq0
    have hg' : |ν' ^ 2 * g'| ≤ 4 * U ^ 2 * gm := by
      rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) hg'), mul_assoc]
      have h : ν' ^ 2 ≤ 4 := (pow_le_pow_left₀
        (show 0 ≤ ν' by linarith only [hv'.1]) hv'.2 2).trans_eq (by norm_num)
      exact mul_le_mul h hx' hg' (by norm_num)
    have h₀ := (hpNorm ν hv νm hνm).trans (mul_le_mul_of_nonneg_left hν (sq_nonneg _))
    have h₁ := (hpNorm ν hv ν' hv').trans (mul_le_mul_of_nonneg_left hν' (sq_nonneg _))
    have h₂ := hPmatch ν' hv'
    refine (qdiff_profile_difference hq hg' (by positivity) (by positivity) (by positivity) h₀ h₁ h₂).trans ?_
    calc
      _ = U ^ 4 * Z + (4 * U ^ 5 * (U ^ 2 + 1)) * Z + (4 * U ^ 3) * (gm * ε) := by
        dsimp only [Z]
        ring
      _ ≤ _ := by
        dsimp only [CP]
        simp only [add_mul]
        exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hIz (by positivity))
          (mul_le_mul_of_nonneg_left hIz (by positivity)))
          (mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left hε hgm.2).trans hIe) (by positivity))
  exact qdiff_readout hH₁ hH₂ hmoveA hmoveB hprofile hF

end Phi44.Proofs
