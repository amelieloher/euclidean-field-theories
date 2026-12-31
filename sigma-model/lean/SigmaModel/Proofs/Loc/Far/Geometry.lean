module

public import SigmaModel.Proofs.Loc.Far.Rates
public import SigmaModel.Proofs.Loc.Far.Scales
public import SigmaModel.Statements.Loc.Derivatives
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The size and scale conditions for the sparsity and filling estimates (L2882, L2990, L3021). -/

public section

namespace SigmaModel.LocFar

theorem farGeometry {n E i t w l : ℕ} (s : StepScales n) {b ε : ℝ}
    (hb100 : 100 ≤ b) (hbexp : Real.exp 4 ≤ b) (hε : 0 < ε) (hbfill : 4 / ε ≤ b)
    (hP : 1000 ≤ s.P) (hrange : s.InRange i b) (hsides : LocDerivativeSides (E + 13) t w b)
    (hl : b ^ (E + 13 + 1) ≤ (l : ℝ)) :
    let P : ℝ := E + 11
    let R := (l : ℝ) / b ^ (E + 13 - 1)
    let u := s.u i
    let M := s.M i
    b ^ (P + 4) ≤ min (t : ℝ) w ∧ b ^ (P + 3) ≤ (l : ℝ) ∧
    b ^ 2 ≤ R ∧ 1 ≤ M ∧ (M : ℝ) ≤ 5 * Real.log b ^ 2 ∧
    (M : ℝ) ≤ 10 * b ∧ (M : ℝ) ^ 2 ≤ b ^ (E + 13 - 1) ∧
    0 < u ∧ (Real.sqrt b)⁻¹ ≤ u ∧ b⁻¹ ≤ u ∧ (2 * b)⁻¹ ≤ u ∧
    s.ω i ≤ Real.exp (-(Real.log b) ^ 100) ∧
    3 ≤ t ∧ 3 ≤ w ∧ 4 ≤ ε * u * (⌈b ^ 2⌉₊ : ℕ) ∧ 1 ≤ min (t : ℝ) w * ε * u := by
  intro P R u M
  let D := E + 13
  have hD : 5 ≤ D := by unfold D; omega
  have hb : 1 ≤ b := (by norm_num : (1 : ℝ) ≤ 100).trans hb100
  have hbpos : 0 < b := zero_lt_one.trans_le hb
  have hside' : b ^ (P + 4) ≤ min (t : ℝ) w := by
    have hh : P + 4 = ((D + 2 : ℕ) : ℝ) := by unfold P D; push_cast; ring
    rw [hh, Real.rpow_natCast]
    exact le_min hsides.2.2.1 hsides.2.2.2
  have hl' : b ^ (P + 3) ≤ (l : ℝ) := by
    have hh : P + 3 = ((D + 1 : ℕ) : ℝ) := by unfold P D; push_cast; ring
    rw [hh, Real.rpow_natCast]
    exact hl
  have hR : b ^ 2 ≤ R := by
    apply (le_div_iff₀ (pow_pos hbpos _)).2
    rw [← pow_add, show 2 + (D - 1) = D + 1 by omega]
    exact hl
  have ⟨hM, hMlog, hub, hω⟩ := scaleComparisons s (i := i) hP hbexp hrange
  have ⟨hMb, hMR⟩ := walkScaleBound hb100 hD hMlog
  have hu : 0 < u := (inv_pos.mpr (Real.sqrt_pos.mpr hbpos)).trans_le hub
  have hui := inverseStrength hb hub
  have hu2 : (2 * b)⁻¹ ≤ u :=
    ((inv_le_inv₀ (by positivity) hbpos).2 (by linarith only [hb])).trans hui
  have hmin : b ^ 2 ≤ min (t : ℝ) w := by
    have hpow := pow_le_pow_right₀ hb (show 2 ≤ D + 2 by omega)
    exact le_min (hpow.trans hsides.2.2.1) (hpow.trans hsides.2.2.2)
  have ht3 : (3 : ℝ) ≤ t := (by nlinarith only [hb100, sq_nonneg (b - 100)] :
    (3 : ℝ) ≤ b ^ 2).trans (hmin.trans (min_le_left _ _))
  have hw3 : (3 : ℝ) ≤ w := (by nlinarith only [hb100, sq_nonneg (b - 100)] :
    (3 : ℝ) ≤ b ^ 2).trans (hmin.trans (min_le_right _ _))
  have hεb : 4 ≤ ε * b := by simpa only [mul_comm] using (div_le_iff₀ hε).mp hbfill
  have hfill {m : ℝ} (hm : b ^ 2 ≤ m) : 4 ≤ ε * u * m := by
    have hi' : b ≤ u * m := by
      calc
        _ = b⁻¹ * b ^ 2 := by rw [pow_two, ← mul_assoc, inv_mul_cancel₀ hbpos.ne', one_mul]
        _ ≤ u * m := mul_le_mul hui hm (sq_nonneg b) hu.le
    exact hεb.trans ((mul_le_mul_of_nonneg_left hi' hε.le).trans_eq (by ring))
  refine ⟨hside', hl', hR, hM, hMlog, hMb, hMR, hu, hub, hui, hu2, hω, ?_, ?_,
    hfill (Nat.le_ceil _), ?_⟩
  · exact_mod_cast ht3
  · exact_mod_cast hw3
  · exact (by norm_num : (1 : ℝ) ≤ 4).trans ((hfill hmin).trans_eq (by ring))

end SigmaModel.LocFar
