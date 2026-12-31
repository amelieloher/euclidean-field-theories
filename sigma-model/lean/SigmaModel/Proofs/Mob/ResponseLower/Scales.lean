module

public import SigmaModel.Proofs.Mob.WaveScales.Box
public import SigmaModel.Proofs.Mob.ResponseLower.Packing

/-! The uniform loss of the separated-square coverage and its conversion to
the stiffness at the observation length, L5633 and L5682. -/

public section

namespace SigmaModel.MobResponseLowerProof

open Real

theorem coverage_error {L N J R : ℕ} {b P r C : ℝ}
    (hL : 2 ≤ L) (hb : 1 ≤ b) (hP : 1 ≤ P) (hr : 1 ≤ r)
    (hR : 2*L^J ≤ R) (hm : LocMargin L N J R R b P)
    (hratio : r/(L : ℝ)^J ≤ C*mobEpsilon b) :
    1 - ((R / (L^J+1) : ℕ) : ℝ)^2 * (((L^J : ℕ) : ℝ)/R)^2 ≤
      (2*C+4)*mobEpsilon b := by
  let s := L^J
  have hs : 0 < s := Nat.pow_pos (by omega)
  have hsR : s ≤ R := by dsimp [s]; omega
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hR' : (0 : ℝ) < R := by exact_mod_cast (hs.trans_le hsR)
  have h₁ : 1/(s : ℝ) ≤ C*mobEpsilon b := by
    exact (div_le_div_of_nonneg_right hr hs'.le).trans (by simpa [s] using hratio)
  obtain ⟨j, hJj, hjN, hdiv, _, hmargin⟩ := hm
  have hpow : L^j ≤ R := Nat.le_of_dvd (hs.trans_le hsR) hdiv
  have hpow' : (L : ℝ)^j ≤ R := by exact_mod_cast hpow
  have hpb : b ≤ (L : ℝ)^(j-J) := by
    have h : b ≤ b ^ P := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hb hP
    exact h.trans hmargin
  have hbpos : 0 < b := by linarith
  have hbs : b*(s : ℝ) ≤ R := calc
    _ ≤ (L : ℝ)^(j-J)*(s : ℝ) := mul_le_mul_of_nonneg_right hpb hs'.le
    _ = (L : ℝ)^j := by
      rw [show (s : ℝ) = (L : ℝ)^J by simp [s], ← pow_add, Nat.sub_add_cancel hJj.le]
    _ ≤ _ := hpow'
  have h₂ : (s : ℝ)/R ≤ mobEpsilon b := calc
    _ ≤ 1/b := (div_le_div_iff₀ hR' hbpos).mpr (by simpa [mul_comm] using hbs)
    _ ≤ _ := by
      rw [one_div, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hb (by norm_num)
  have h := (packing_fraction hs hsR).2.2
  calc
    _ ≤ 2/(s : ℝ)+4*(s : ℝ)/R := h
    _ ≤ (2*C+4)*mobEpsilon b := by
      calc
        _ = 2*(1/(s : ℝ))+4*((s : ℝ)/R) := by ring
        _ ≤ 2*(C*mobEpsilon b)+4*mobEpsilon b :=
          add_le_add (mul_le_mul_of_nonneg_left h₁ (by norm_num))
            (mul_le_mul_of_nonneg_left h₂ (by norm_num))
        _ = _ := by ring

theorem epsilon_compare {b B : ℝ} (hb : 1 ≤ b) (hBpos : 0 < B) (hB : B ≤ 2*b) :
    mobEpsilon b ≤ 2*mobEpsilon B := by
  have h := Real.rpow_le_rpow_of_nonpos hBpos hB
    (by norm_num : -(1/3 : ℝ) ≤ 0)
  unfold mobEpsilon
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by linarith : 0 ≤ b)] at h
  have htwo : (1/2 : ℝ) ≤ (2:ℝ)^(-(1/3 : ℝ)) := by
    calc
      _ = (2:ℝ)^(-1 : ℝ) := by norm_num [Real.rpow_neg_one]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have hp : 0 ≤ b^(-(1/3 : ℝ)) := Real.rpow_nonneg (by linarith) _
  nlinarith only [h, mul_le_mul_of_nonneg_right htwo hp]

/-- A normalized lower bound at the box scale transfers through the relative
mobility comparison of L5682. -/
theorem transfer_lower {a M θ θ' b B C D : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hθ : 0 < θ) (hθ' : 0 < θ') (hb : 1 ≤ b) (hB : 0 < B) (hcomp : B ≤ 2*b)
    (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hratio : |θ/θ' - 1| ≤ C*mobEpsilon b)
    (hlower : a-M/θ ≤ D*mobEpsilon b) :
    a-M/θ' ≤ (2*(C+(1+C)*D))*mobEpsilon B := by
  let ε := mobEpsilon b
  let q := θ/θ'
  have hε : 0 ≤ ε := Real.rpow_nonneg (by linarith) _
  have hε' : ε ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hb (by norm_num)
  have hq : 0 ≤ q := div_nonneg hθ.le hθ'.le
  have hq₁ : 1-q ≤ C*ε := by
    have h := (abs_le.mp hratio).1
    dsimp [q, ε]
    linarith
  have hq₂ : q ≤ 1+C := by
    have h := (abs_le.mp hratio).2
    have h' := mul_le_mul_of_nonneg_left hε' hC
    dsimp [q, ε] at *
    linarith
  have h₁ : (1-q)*a ≤ C*ε :=
    (mul_le_mul_of_nonneg_right hq₁ ha).trans
      (mul_le_of_le_one_right (mul_nonneg hC hε) ha')
  have h₂ : q*(a-M/θ) ≤ (1+C)*(D*ε) :=
    (mul_le_mul_of_nonneg_left hlower hq).trans
      (mul_le_mul_of_nonneg_right hq₂ (mul_nonneg hD hε))
  calc
    _ = (1-q)*a + q*(a-M/θ) := by dsimp [q]; field_simp; ring
    _ ≤ C*ε + (1+C)*(D*ε) := add_le_add h₁ h₂
    _ = (C+(1+C)*D)*ε := by ring
    _ ≤ (C+(1+C)*D)*(2*mobEpsilon B) :=
      mul_le_mul_of_nonneg_left (epsilon_compare hb hB hcomp) (by positivity)
    _ = _ := by ring

end SigmaModel.MobResponseLowerProof
