module

public import SigmaModel.Proofs.Drift.Schur.AliasGeometry
public import SigmaModel.Proofs.Drift.Schur.SchurSymbols

/-!
# The uniform scalar difference on the coarse box

Off the principal alias, the two quadratic denominators absorb a
fourth-order input difference, giving the factor (L^{-2}) in L2330–L2332.
-/

public section

open scoped Matrix

namespace SigmaModel.DriftSchur

open FreeStep

private theorem alias_zero_norm_le {φ : ℝ → ℝ} {L : ℕ} {p : Fin 2 → ℂ}
    (hL : 0 < L) (hp : ∀ i, |(p i).re| ≤ 4) (hi : ∀ i, |(p i).im| ≤ 1) :
    ‖Bg.aliasMomentum (ordinaryGrid φ L).mat p 0‖ ≤ 5 / L := by
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [ordinaryAlias_apply φ (L := L) hL p 0 i]
  simp only [momentumPeriod, Pi.zero_apply, Int.cast_zero, mul_zero, add_zero,
    norm_div, Complex.norm_natCast]
  exact div_le_div_of_nonneg_right ((Complex.norm_le_abs_re_add_abs_im _).trans
    (by linarith [hp i, hi i])) hLr.le

private theorem centredAliasNorm_le {L : ℕ} (hL : 0 < (L : ℝ))
    {q : Fin 2 → ℂ} (hq : ∀ i, |(q i).im| ≤ (L : ℝ)⁻¹)
    (hω : 1 ≤ (L : ℝ) * ‖fun i => (q i).re‖) :
    ‖q‖ ≤ 2 * ((L : ℝ) * ‖fun i => (q i).re‖) / L := by
  let w := ‖fun i => (q i).re‖
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  have hre : |(q i).re| ≤ w := norm_le_pi_norm (fun i => (q i).re) i
  have him : |(q i).im| ≤ w := (hq i).trans (by
    rw [inv_eq_one_div, div_le_iff₀ hL, mul_comm]
    exact hω)
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ((add_le_add hre him).trans_eq ?_)
  field_simp
  ring

private theorem scaledPowerBound {j : ℕ} (_hj : j ≤ 2) {L e a z : ℝ} (hL : 0 < L)
    (he : 0 ≤ e) (_ha : 0 ≤ a) (hz : 0 ≤ z) (hle : z ≤ a / L) :
    L ^ 2 * (e * z ^ (j + 2)) ≤ a ^ (j + 2) * (e / L ^ j) := by
  calc
    _ ≤ L ^ 2 * (e * (a / L) ^ (j + 2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hz hle _) he) (by positivity)
    _ = _ := by rw [div_pow, pow_add]; field_simp; rw [pow_add]; ring

theorem schurDifference_box {φ : ℝ → ℝ} {L : ℕ} (hg : (ordinaryGrid φ L).IsLawful)
    {κ κ' : Lattice → ℝ} {p : Fin 2 → ℂ} {m P U β E : ℝ}
    (hm : 0 < m) (hP : 0 ≤ P) (_hU : 0 ≤ U) (hβ : 0 < β) (hE : 0 ≤ E)
    (hp : ∀ i, |(p i).re| ≤ 4) (hpi : ∀ i, |(p i).im| ≤ 1)
    {j : ℕ} (hj : j ≤ 2) :
    let g := ordinaryGrid φ L
    let w l := aliasPlus g p l * aliasMinus g p l
    ‖w 0‖ ≤ U ^ 2 → (∑ l ∈ g.block.erase 0, ‖w l‖) ≤ U ^ 2 →
    ‖aliasDispersion g κ p 0‖ ≤ P → ‖aliasDispersion g κ' p 0‖ ≤ P →
    m ≤ ‖aliasDenominator g κ p‖ → m ≤ ‖aliasDenominator g κ' p‖ →
    (∀ l ∈ g.block.erase 0,
      let q := aliasCenter φ hg.side_pos p l
      let s := (L : ℝ) * ‖fun i => (q i).re‖
      1 ≤ s ∧ (∀ i, |(q i).im| ≤ (L : ℝ)⁻¹) ∧
        β * s ^ 2 ≤ ‖aliasDispersion g κ p l‖ ∧ β * s ^ 2 ≤ ‖aliasDispersion g κ' p l‖) →
    (let k := Bg.aliasMomentum g.mat p 0;
      ‖waveSymbol κ k - waveSymbol κ' k‖ ≤ E * ‖k‖ ^ (j + 2)) →
    (∀ l ∈ g.block.erase 0, let q := aliasCenter φ hg.side_pos p l;
      ‖waveSymbol κ q - waveSymbol κ' q‖ ≤ E * ‖q‖ ^ (j + 2)) →
    ‖coarseAlias g κ p - coarseAlias g κ' p‖ ≤
      ((625 * U ^ 2 + P ^ 2 * (16 / β ^ 2) * U ^ 2) / m ^ 2) * (E / (L : ℝ) ^ j) := by
  intro g w hw hws hd hd' hD hD' hlow h₀ hδ
  have hL : (0 : ℝ) < L := by exact_mod_cast hg.side_pos
  have hcard : (g.block.card : ℝ) = (L : ℝ) ^ 2 := by
    rw [ordinaryBlock_card hg]
    push_cast
    rfl
  have he0 : ‖aliasDispersion g κ p 0 - aliasDispersion g κ' p 0‖ ≤
      625 * (E / (L : ℝ) ^ j) := by
    let k := Bg.aliasMomentum g.mat p 0
    unfold aliasDispersion
    rw [← mul_sub, norm_mul, Complex.norm_natCast, hcard]
    have hn := alias_zero_norm_le (φ := φ) hg.side_pos hp hpi
    refine (mul_le_mul_of_nonneg_left h₀ (sq_nonneg _)).trans
      ((scaledPowerBound hj hL hE (by norm_num) (norm_nonneg k) hn).trans ?_)
    exact mul_le_mul_of_nonneg_right ((pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 5)
      (show j + 2 ≤ 4 by omega)).trans_eq (by norm_num)) (by positivity)
  let R := (16 / β ^ 2) * (E / (L : ℝ) ^ j)
  have he (l : Lattice) (hl : l ∈ g.block.erase 0) :
      aliasDispersion g κ p l ≠ 0 ∧ aliasDispersion g κ' p l ≠ 0 ∧
      ‖aliasDispersion g κ p l - aliasDispersion g κ' p l‖ ≤
        R * (‖aliasDispersion g κ p l‖ * ‖aliasDispersion g κ' p l‖) := by
    let q := aliasCenter φ hg.side_pos p l
    let s := (L : ℝ) * ‖fun i => (q i).re‖
    obtain ⟨hs, him, hl₁, hl₂⟩ := hlow l hl
    have hb : 0 < β * s ^ 2 := mul_pos hβ (sq_pos_of_pos (zero_lt_one.trans_le hs))
    refine ⟨norm_pos_iff.mp (hb.trans_le hl₁), norm_pos_iff.mp (hb.trans_le hl₂), ?_⟩
    obtain ⟨n, hc, hq, _⟩ := aliasCenter_data φ hg.side_pos p l
    have hq' : Bg.aliasMomentum g.mat p l = q + momentumPeriod n := hq
    have hn := centredAliasNorm_le hL him hs
    have hs₀ : 0 ≤ s := zero_le_one.trans hs
    have eqnorm : ‖aliasDispersion g κ p l - aliasDispersion g κ' p l‖ =
        (L : ℝ) ^ 2 * ‖waveSymbol κ q - waveSymbol κ' q‖ := by
      unfold aliasDispersion
      rw [hq', waveSymbol_periodic_shift, waveSymbol_periodic_shift, ← mul_sub, norm_mul,
        Complex.norm_natCast, hcard]
    rw [eqnorm]
    calc
      _ ≤ ((2 * s) ^ (j + 2)) * (E / (L : ℝ) ^ j) :=
        (mul_le_mul_of_nonneg_left (hδ l hl) (sq_nonneg _)).trans
          (scaledPowerBound hj hL hE (by positivity) (norm_nonneg _) hn)
      _ ≤ (16 * s ^ 4) * (E / (L : ℝ) ^ j) := by
        have hp := (pow_le_pow_right₀
          (show (1 : ℝ) ≤ 2 * s by linarith) (show j + 2 ≤ 4 by omega))
        have hp' : (2 * s) ^ (j + 2) ≤ 16 * s ^ 4 := hp.trans_eq (by ring)
        exact mul_le_mul_of_nonneg_right hp' (by positivity)
      _ = R * ((β * s ^ 2) * (β * s ^ 2)) := by
        dsimp [R]
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul hl₁ hl₂ hb.le (norm_nonneg _)) (by dsimp [R]; positivity)
  have h := schurQuotientDifference (g.block.erase 0) (w 0) (aliasDispersion g κ p 0)
    (aliasDispersion g κ' p 0) w (aliasDispersion g κ p) (aliasDispersion g κ' p) hm hD hD' he
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hp₂ : ‖aliasDispersion g κ p 0‖ * ‖aliasDispersion g κ' p 0‖ ≤ P ^ 2 := by
    rw [pow_two]
    exact mul_le_mul hd hd' (norm_nonneg _) hP
  refine h.trans ?_
  calc
    _ ≤ (U ^ 2 * (625 * (E / (L : ℝ) ^ j)) + P ^ 2 * (R * U ^ 2)) / m ^ 2 :=
      div_le_div_of_nonneg_right (add_le_add
        (mul_le_mul hw he0 (norm_nonneg _) (sq_nonneg _))
        (mul_le_mul hp₂ (mul_le_mul_of_nonneg_left hws hR) (by positivity) (sq_nonneg _)))
        (sq_nonneg _)
    _ = _ := by dsimp [R]; ring

end SigmaModel.DriftSchur
