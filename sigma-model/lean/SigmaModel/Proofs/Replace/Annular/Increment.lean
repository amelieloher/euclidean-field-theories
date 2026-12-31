module

public import SigmaModel.Proofs.Replace.Annular.LocalData
public import SigmaModel.Proofs.Replace.Annular.Scales
public import SigmaModel.Statements.Compact.Changes

/-! Uniform remainder error, including radii below the agreement width,
P2:L1425–1431. -/

public section

namespace SigmaModel.Replace

open Compact

theorem AnnularData.cubic_bound {R : ℕ} [NeZero R] {P : Problem R} {l : ℝ}
    (H : AnnularData P l) : (radius l : ℝ)^3*P.u^4 ≤ P.u^(1/4:ℝ) := calc
  _ ≤ (P.u^(-5/4:ℝ))^3*P.u^4 := by gcongr; exact H.floor_le.trans H.upper
  _ = _ := by
    rw [← Real.rpow_natCast (P.u^(-5/4:ℝ)), ← Real.rpow_mul H.u_pos.le,
      ← Real.rpow_natCast P.u 4, ← Real.rpow_add H.u_pos]
    norm_num

theorem AnnularData.tail_bound {R : ℕ} [NeZero R] {P : Problem R} {l η : ℝ}
    (H : AnnularData P l) (hη : 0 < η)
    (htail : l^2*Real.exp (-(η/2)*l) ≤ 1) :
    Real.exp (-η*(radius l : ℝ)) ≤ P.u^(1/4:ℝ) := by
  have hl : 0 < l := by linarith [H.l_ge_eight]
  have ht : l*P.u ≥ 8 := by
    have := (div_le_iff₀ H.u_pos).mp H.lower
    linarith
  have hpow : 1 ≤ l^2*P.u := by nlinarith [mul_le_mul_of_nonneg_left ht hl.le, H.l_ge_eight]
  have htail' : Real.exp (-(η/2)*l) ≤ P.u := by
    apply (le_of_mul_le_mul_left ?_ (show 0 < l^2 by positivity))
    nlinarith
  calc
    _ ≤ Real.exp (-(η/2)*l) := Real.exp_le_exp.mpr (by
      nlinarith [mul_le_mul_of_nonneg_left H.floor_half hη.le])
    _ ≤ P.u := htail'
    _ ≤ _ := by
      simpa using Real.rpow_le_rpow_of_exponent_ge H.u_pos H.u_le_one
        (show (1/4:ℝ) ≤ 1 by norm_num)

private theorem crude_bound {R : ℕ} [NeZero R] {P : Problem R} {l B ζ : ℝ}
    (H : AnnularData P l) (hB : 0 < B) (hζ : 0 < ζ) (hz : P.d.ζ = ζ)
    (hsmall : radius l < 2*P.s₀+4)
    (hpoly : P.d.δ^(1/4:ℝ)*(1+(P.s₀:ℝ))^4 ≤ ζ/(125*B)) :
    B*((radius l+P.s₀+1 : ℕ):ℝ)^3 ≤
      scale (Replace.lambda P.d) P.u * P.u^(1/4:ℝ) := by
  let s : ℝ := P.s₀+1
  have hs : 0 < s := by dsimp [s]; positivity
  have hd := delta_pos H.localData.1
  have hδ : 0 < P.d.δ^(1/4:ℝ) := by positivity
  have hsmall' : (radius l : ℝ) < 2*(P.s₀:ℝ)+4 := by exact_mod_cast hsmall
  have hr : l < (radius l : ℝ)+1 := Nat.lt_floor_add_one l
  have hsum : ((radius l+P.s₀+1 : ℕ):ℝ) ≤ 5*s := by
    dsimp [s]; push_cast; linarith
  have hul : 8 ≤ l*P.u := (div_le_iff₀ H.u_pos).mp H.lower
  have hsu : 1 ≤ s*P.u := by
    dsimp [s]
    nlinarith [mul_le_mul_of_nonneg_right (show l ≤ 8*((P.s₀:ℝ)+1) by
      linarith) H.u_pos.le]
  have hp : 125*B*P.d.δ^(1/4:ℝ)*s^4 ≤ ζ := by
    have hh := (le_div_iff₀ (show 0 < 125*B by positivity)).mp hpoly
    dsimp [s]
    nlinarith
  have hp' : 125*B*P.d.δ^(1/4:ℝ)*s^3 ≤ ζ*P.u := by
    apply le_of_mul_le_mul_right ?_ hs
    have h := mul_le_mul_of_nonneg_left hsu hζ.le
    nlinarith
  have hp'' : 125*B*s^3 ≤ ζ*P.d.δ^(-1/4:ℝ)*P.u := by
    rw [show (-1/4:ℝ) = -(1/4) by ring, Real.rpow_neg hd.le, ← div_eq_mul_inv]
    rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
    nlinarith
  have hpow : P.u ≤ P.u^(3/4:ℝ) := by
    simpa using Real.rpow_le_rpow_of_exponent_ge H.u_pos H.u_le_one
      (show (3/4:ℝ) ≤ 1 by norm_num)
  calc
    _ ≤ B*(5*s)^3 := by gcongr
    _ = 125*B*s^3 := by ring
    _ ≤ ζ*P.d.δ^(-1/4:ℝ)*P.u := hp''
    _ ≤ ζ*P.d.δ^(-1/4:ℝ)*P.u^(3/4:ℝ) := by gcongr
    _ = Replace.lambda P.d*Real.sqrt P.u*P.u^(1/4:ℝ) := by
      rw [Replace.lambda, hz, Real.sqrt_eq_rpow,
        show (3/4:ℝ) = 1/2+1/4 by norm_num, Real.rpow_add H.u_pos]
      ring
    _ ≤ _ := by unfold scale; nlinarith [Real.rpow_nonneg H.u_pos.le (1/4:ℝ)]

theorem increment_bound {R : ℕ} [NeZero R] {P : Problem R} {l ζ B B' η : ℝ}
    (H : AnnularData P l) {v : Config (Site R R) 3}
    (hB : 0 < B) (hB' : 0 < B') (hη : 0 < η) (hζ : 0 < ζ) (hz : P.d.ζ = ζ)
    (htail : l^2*Real.exp (-(η/2)*l) ≤ 1)
    (hpoly : P.d.δ^(1/4:ℝ)*(1+(P.s₀:ℝ))^4 ≤ ζ/(125*B))
    (hinc : |remainder P.K P.U v-remainder P.K P.U P.q| ≤
        B*((radius l+P.s₀+1 : ℕ):ℝ)^3 ∧
      (2*P.s₀+4 ≤ radius l →
        |remainder P.K P.U v-remainder P.K P.U P.q| ≤
        B'*((radius l : ℝ)^3*P.u^4+Real.exp (-η*(radius l : ℝ))))) :
    |remainder P.K P.U v-remainder P.K P.U P.q| ≤
      (1+2*B')*scale (Replace.lambda P.d) P.u*P.u^(1/4:ℝ) := by
  have hs := H.scale_ge_one
  have hp := Real.rpow_pos_of_pos H.u_pos (1/4:ℝ)
  by_cases h : 2*P.s₀+4 ≤ radius l
  · have hh := hinc.2 h
    have hc := H.cubic_bound
    have ht := H.tail_bound hη htail
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add hc ht) hB'.le,
      mul_le_mul_of_nonneg_right hs (show 0 ≤ (1+2*B')*P.u^(1/4:ℝ) by positivity)]
  · have hh := crude_bound H hB hζ hz (by omega) hpoly
    nlinarith [mul_nonneg (show 0 ≤ 2*B' by positivity)
      (show 0 ≤ scale (Replace.lambda P.d) P.u*P.u^(1/4:ℝ) by positivity)]

end SigmaModel.Replace
