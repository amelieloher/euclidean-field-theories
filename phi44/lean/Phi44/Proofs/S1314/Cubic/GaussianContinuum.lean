module

public import Phi44.Proofs.S1314.Cubic.AngularQuadrature
import Phi44.Proofs.S1314.Cubic.GridCutoffs
public import Phi44.Proofs.S1314.Cubic.ReferenceCutoffComparison

/-!
# Uniform Gaussian continuum limit

The choices are made in the paper's order. The upper rate is chosen
before the lower rate, and the lattice mass and side thresholds are
chosen once the compact rate band is fixed.
-/

open Matrix MeasureTheory Filter Set Finset
open scoped Matrix Topology

namespace Phi44.Proofs

/-- On a compact positive rate interval whose upper endpoint is small,
the normalized Gaussian norm is close to the continuum value in
(e.I0), uniformly in stiffness, depth, and the large torus side. -/
public theorem cubic_gaussian_continuum (hG : GaussianReference.Stmt) (ha : GaussianReference.alias.Stmt)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ s₀ > (0 : ℝ), s₀ ≤ 1 ∧ ∀ s₁ ∈ Ioc 0 s₀, ∃ N₀ : ℕ, ∃ t₀ > (0 : ℝ),
      ∀ (b : ℕ) [NeZero b], 3 ≤ b → Odd b → ∀ N ≥ N₀, ∀ [NeZero N], Even N →
      ∀ m : ℕ, ∀ ν ∈ Icc (1 / 2 : ℝ) 2, ∀ t ∈ Ioc (0 : ℝ) 1, t ≤ t₀ → 1 ≤ t * (N : ℝ) ^ 2 →
      ∀ u ∈ Icc s₁ s₀,
      |u * (ν ^ 4 * (sqNorm (refLaw b m N ν t)
        (fun φ => (cubicReferenceSolution b m N ν t u φ : ℂ))).toReal) - cubicIntegral| ≤ ε := by
  obtain ⟨B, hB, hTail⟩ := cubic_reference_tail_bounds hG
  obtain ⟨D, hD, hComp⟩ := cubic_reference_cutoff_comparison hG
  obtain ⟨a, k, hk₀, hk, hCore⟩ := cubic_continuum_core (show 0 < ε / 6 by positivity)
  let e := min (1 / 2 : ℝ) (ε / (6 * 96 * 136 * B))
  have he : 0 < e := lt_min (by norm_num) (by positivity)
  have he₁ : e ≤ 1 / 2 := min_le_left ..
  have heB : 96 * 136 * e * B ≤ ε / 6 := by
    have ht : e ≤ ε / (6 * 96 * 136 * B) := min_le_right ..
    have h := (le_div_iff₀ (show 0 < 6 * 96 * 136 * B by positivity)).mp ht
    linarith only [h]
  let R := min (1 / 2 : ℝ) (min (Real.sqrt (e / (16 * D))) (e / (12 * D)))
  have hR : 0 < R := lt_min (by norm_num) (lt_min (Real.sqrt_pos.mpr (by positivity)) (by positivity))
  have hR₁ : 2 * R ≤ 1 := by linarith only [show R ≤ 1 / 2 from min_le_left ..]
  have hReg : D * (2 * R) ^ 2 ≤ e / 4 := by
    have h := pow_le_pow_left₀ hR.le (show R ≤ Real.sqrt (e / (16 * D)) from
      (min_le_right ..).trans (min_le_left ..)) 2
    rw [Real.sq_sqrt (by positivity)] at h
    have hh := (le_div_iff₀ (show 0 < 16 * D by positivity)).mp h
    nlinarith only [hh]
  have hMult : D * (6 * R) ≤ e / 2 := by
    have h : R ≤ e / (12 * D) := (min_le_right ..).trans (min_le_right ..)
    have hh := (le_div_iff₀ (show 0 < 12 * D by positivity)).mp h
    linarith only [hh]
  let l := R / (16 * Real.pi)
  have hl : 0 < l := by dsimp [l]; positivity
  let s₀ := min 1 (min (R ^ 2 / (2 * k ^ 2)) (ε * l ^ 2 / (6 * 96 * B)))
  have hs₀ : 0 < s₀ := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
  have hs₀₁ : s₀ ≤ 1 := min_le_left ..
  have hlarge : 96 * s₀ * (B / l ^ 2) ≤ ε / 6 := by
    have h : s₀ ≤ ε * l ^ 2 / (6 * 96 * B) := (min_le_right ..).trans (min_le_right ..)
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (show 0 < l ^ 2 by positivity)).mpr
    calc
      _ = (96 * B) * s₀ := by ring
      _ ≤ (96 * B) * (ε * l ^ 2 / (6 * 96 * B)) :=
        mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by field_simp [hB.ne']
  refine ⟨s₀, hs₀, hs₀₁, ?_⟩
  intro s₁ hs₁
  let κ := Real.sqrt (ε * s₁ ^ 2 / (6 * 96 * B))
  have hκ : 0 < κ := Real.sqrt_pos.mpr (by positivity [hs₁.1])
  have hsmall : 96 * (B * κ ^ 2 / s₁ ^ 2) ≤ ε / 6 := by
    dsimp only [κ]
    rw [Real.sq_sqrt (by positivity)]
    field_simp [hB.ne', hs₁.1.ne']
    ring_nf
    exact le_rfl
  let ρ := min (κ / 16) (min (Real.sqrt (s₁ / 2) * a / 2)
    (Real.sqrt (ε * ((κ / 2) ^ 4 * s₁ ^ 2) / (6 * 96 * 4 * B))))
  have hρ : 0 < ρ := lt_min (by positivity) (lt_min (by positivity [hs₁.1]) (Real.sqrt_pos.mpr (by positivity [hs₁.1])))
  have hsep : 4 * ρ < κ / 2 := by linarith only [show ρ ≤ κ / 16 from min_le_left .., hκ]
  have hthin : 96 * (B * (2 * ρ) ^ 2 / ((κ / 2) ^ 4 * s₁ ^ 2)) ≤ ε / 6 := by
    have hh := pow_le_pow_left₀ hρ.le
      (show ρ ≤ Real.sqrt (ε * ((κ / 2) ^ 4 * s₁ ^ 2) / (6 * 96 * 4 * B)) from
        (min_le_right ..).trans (min_le_right ..)) 2
    rw [Real.sq_sqrt (by positivity)] at hh
    have hp : 0 < (κ / 2) ^ 4 * s₁ ^ 2 := by positivity [hs₁.1]
    rw [← mul_div_assoc, div_le_iff₀ hp]
    have hh' := mul_le_mul_of_nonneg_left hh (show 0 ≤ 96 * 4 * B by positivity)
    convert hh' using 1
    · ring
    · field_simp [hB.ne']
  let t₀ := min (e * ρ ^ 2 / (4 * D)) (e / 16)
  have ht₀ : 0 < t₀ := lt_min (by positivity) (by positivity)
  obtain ⟨ND, hND⟩ := cubic_grid_cutoff_indices hR hκ hρ hsep
  obtain ⟨NQ, hNQ⟩ := cubic_angular_quadrature hρ hR hR₁ hs₁.1
    (Icc s₁ s₀ ×ˢ Icc (1 / 2 : ℝ) 2) (isCompact_Icc.prod isCompact_Icc)
    (show 0 < ε / (6 * 96) by positivity)
  refine ⟨max ND NQ, t₀, ht₀, ?_⟩
  intro b _ hb ho N hN _ hEven m ν hν t ht ht₁ hm u hu
  have hu₀ := hs₁.1.trans_le hu.1
  have hu₁ := hu.2.trans hs₀₁
  have hν₀ := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hν.1
  have hν₄ : ν ^ 4 ≤ 16 := (pow_le_pow_left₀ hν₀.le hν.2 4).trans_eq (by norm_num)
  have hWeight : 6 * (u * ν ^ 4) ≤ 96 := by
    have h := mul_le_mul hu₁ hν₄ (by positivity : 0 ≤ ν ^ 4) (by norm_num : (0 : ℝ) ≤ 1)
    linarith only [h]
  have htReg : D * t ≤ e * ρ ^ 2 / 4 := by
    have h : t ≤ e * ρ ^ 2 / (4 * D) := ht₁.trans (min_le_left ..)
    have hh := (le_div_iff₀ (show 0 < 4 * D by positivity)).mp h
    linarith only [hh]
  have htMult : D * (6 * R) + 8 * t ≤ e := by
    have h : t ≤ e / 16 := ht₁.trans (min_le_right ..)
    linarith only [h, hMult]
  let F := cubicReferenceIntegrand b m N ν t u
  let χ (p q : TorusSite N) := cubicMomentumCutoff ρ R (cubicCenteredPair p q)
  let G (p q : TorusSite N) := cubicCutoffWeight ρ R s₁ u ν (cubicCenteredPair p q)
  let V (H : TorusSite N → TorusSite N → ℝ) := (∑ p, ∑ q, H p q) / (N : ℝ) ^ 8
  let I := ((2 * Real.pi) ^ 8)⁻¹ * ∫ q, cubicCutoffWeight ρ R s₁ u ν q
  let w := 6 * (u * ν ^ 4)
  have hw : 0 ≤ w := by dsimp [w]; positivity
  obtain ⟨L, A, S, hL, hSep, hLm, hlL, hA₁, hA₂, hSm, hS₂⟩ := hND N ((le_max_left ..).trans hN)
  obtain ⟨hF, hUF, hBall, hLarge, hThin⟩ := hTail b hb ho N hEven m ν hν t ht hm u hu₀
  have hLF := cubic_reference_cutoff_tail hρ hR (by linarith only [hR₁]) hLm hSm F hF (A := A)
  have hdiff : V F - V (fun p q => χ p q * F p q) = V (fun p q => (1 - χ p q) * F p q) := by
    unfold V
    rw [← sub_div, ← Finset.sum_sub_distrib]
    refine congrArg (fun z : ℝ => z / (N : ℝ) ^ 8) (sum_congr rfl fun p _ => ?_)
    rw [← Finset.sum_sub_distrib]
    exact sum_congr rfl fun q _ => by ring
  have hdiff₀ : 0 ≤ V (fun p q => (1 - χ p q) * F p q) := by
    exact div_nonneg (sum_nonneg fun p _ => sum_nonneg fun q _ => mul_nonneg
      (sub_nonneg.mpr (cubic_momentum_cutoff_range ρ R _).2) (hF p q)) (by positivity)
  have hBall' := (hBall A).trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hA₂ 2) hB.le) (sq_nonneg _))
  have hLarge' := (hLarge L hL).trans (div_le_div_of_nonneg_left hB.le (by positivity : 0 < l ^ 2)
    (pow_le_pow_left₀ hl.le hlL 2))
  have hThin' := (hThin S A hSep).trans ((div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hS₂ 2) hB.le) (by positivity)).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hA₁ 4) (sq_nonneg u))))
  have hV₁ : |w * V F - w * V (fun p q => χ p q * F p q)| ≤ ε / 2 := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hw, hdiff, abs_of_nonneg hdiff₀]
    have h := mul_le_mul_of_nonneg_left (hLF.trans (add_le_add (add_le_add hLarge' hBall') hThin')) hw
    have hL' := mul_le_mul_of_nonneg_right
      (show w ≤ 96 * s₀ by
        dsimp only [w]
        have hh := mul_le_mul hu.2 hν₄ (by positivity : 0 ≤ ν ^ 4) hs₀.le
        linarith only [hh]) (show 0 ≤ B / l ^ 2 by positivity)
    have hB' := (mul_le_mul_of_nonneg_right hWeight (show 0 ≤ B * κ ^ 2 / u ^ 2 by positivity)).trans
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) (by positivity [hs₁.1])
        (pow_le_pow_left₀ hs₁.1.le hu.1 2)) (by norm_num : (0 : ℝ) ≤ 96))
    have hT' := (mul_le_mul_of_nonneg_right hWeight
      (show 0 ≤ B * (2 * ρ) ^ 2 / ((κ / 2) ^ 4 * u ^ 2) by positivity)).trans
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) (by positivity [hs₁.1])
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs₁.1.le hu.1 2) (by positivity)))
        (by norm_num : (0 : ℝ) ≤ 96))
    linarith only [h, hL', hB', hT', hlarge, hsmall, hthin]
  have hV₂ : |w * V (fun p q => χ p q * F p q) - w * V G| ≤ ε / 6 := by
    have h := hComp b hb ho N hEven m ν hν t ht hm u hu₀ s₁ hu.1 ρ hρ R hR hR₁ e he he₁ hReg htReg htMult
    rw [← mul_sub, abs_mul, abs_of_nonneg hw]
    refine (mul_le_mul_of_nonneg_left h hw).trans ?_
    have hW : w * (136 * e * V F) = (6 * ν ^ 4) * (136 * e) * (u * V F) := by dsimp [w]; ring
    rw [hW]
    have hh := mul_le_mul_of_nonneg_left hUF (by positivity : 0 ≤ (6 * ν ^ 4) * (136 * e))
    exact hh.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (show 6 * ν ^ 4 ≤ 96 by linarith only [hν₄]) (by positivity : 0 ≤ 136 * e)) hB.le).trans_eq
      (by ring) |>.trans heB)
  have hV₃ : |w * V G - w * I| ≤ ε / 6 := by
    have h := hNQ N ((le_max_right ..).trans hN) hEven (u, ν) ⟨hu, hν⟩
    rw [← mul_sub, abs_mul, abs_of_nonneg hw]
    exact (mul_le_mul hWeight h.le (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  have ha' : 2 * ρ ≤ Real.sqrt (u / ν) * a := by
    have h : ρ ≤ Real.sqrt (s₁ / 2) * a / 2 := (min_le_right ..).trans (min_le_left ..)
    have hh : s₁ / 2 ≤ u / ν := (div_le_div_of_nonneg_left hs₁.1.le hν₀ hν.2).trans
      (div_le_div_of_nonneg_right hu.1 hν₀.le)
    linarith only [h, mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hh) hk₀.le]
  have hk' : Real.sqrt (u / ν) * k ≤ R := by
    have hh : u / ν ≤ 2 * s₀ := (div_le_div_of_nonneg_left hu₀.le (by norm_num) hν.1).trans_eq
      (by ring) |>.trans (mul_le_mul_of_nonneg_left hu.2 (by norm_num))
    have h : s₀ ≤ R ^ 2 / (2 * k ^ 2) := (min_le_right ..).trans (min_le_left ..)
    have he := (le_div_iff₀ (show 0 < 2 * k ^ 2 by positivity)).mp h
    have hf : (Real.sqrt (u / ν) * k) ^ 2 ≤ R ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg k), he]
    exact le_of_sq_le_sq hf hR.le
  have hV₄ : |w * I - cubicIntegral| ≤ ε / 6 := by
    have h := cubic_continuum_cutoff_error (umin := s₁) hρ hR hu₀ hu.1
      ((by norm_num : (1 / 4 : ℝ) ≤ 1 / 2).trans hν.1) ha' hk'
    have hEq : w * I = (6 / (2 * Real.pi) ^ 8) *
        (u * ν ^ 4 * ∫ q, cubicCutoffWeight ρ R s₁ u ν q) := by dsimp [w, I]; ring
    rw [hEq]
    exact h.trans hCore.le
  obtain ⟨_, _, _, _, hReference⟩ := hG
  have hC := ((hReference b hb ho).1 N hEven m ν hν t ht).1
  rw [cubic_gaussian_momentum_norm ha hb ho hEven m hν ht hu₀ hC hm]
  have heq : u * (ν ^ 4 * (6 * (∑ p, ∑ q, F p q) / (N : ℝ) ^ 8)) = w * V F := by
    dsimp [w, V]
    ring
  rw [heq]
  have h := (abs_sub_le (w * V F) (w * V (fun p q => χ p q * F p q)) cubicIntegral).trans
    (add_le_add hV₁ ((abs_sub_le _ (w * V G) _).trans (add_le_add hV₂
      ((abs_sub_le _ (w * I) _).trans (add_le_add hV₃ hV₄)))))
  linarith only [h]

end Phi44.Proofs
