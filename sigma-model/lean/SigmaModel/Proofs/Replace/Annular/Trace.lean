module

public import SigmaModel.Proofs.Replace.Annular.Saving
public import SigmaModel.Proofs.Replace.Annular.FillBounds

/-! Trace and normalized energy bounds, P2:L1436–1443. -/

public section

namespace SigmaModel.Replace

open Compact

theorem AnnularData.annulus_nonneg {R : ℕ} [NeZero R] {P : Problem R} {l : ℝ}
    (H : AnnularData P l) : 0 ≤ P.F (4*l)-P.F l :=
  sub_nonneg.mpr (annular_F_mono P H.localData (by linarith [H.l_ge_eight]))

theorem AnnularData.annulus_div {R : ℕ} [NeZero R] {P : Problem R} {l : ℝ}
    (H : AnnularData P l) : (P.F (4*l)-P.F l)/l ≤ 2304*P.u^(1/4:ℝ) := by
  have hF := F_bound P H.localData (show 1 ≤ 4*l by linarith [H.l_ge_eight]) (by
    nlinarith [H.upper, Real.rpow_pos_of_pos H.u_pos (-5/4:ℝ)])
  have hp := annular_F_nonneg P H.localData l
  have hl : 0 < l := by linarith [H.l_ge_eight]
  calc
    _ ≤ 2304*l*P.u^2 := by
      rw [div_le_iff₀ hl]
      nlinarith
    _ ≤ 2304*P.u^(-5/4:ℝ)*P.u^2 := by gcongr; exact H.upper
    _ = 2304*P.u^(3/4:ℝ) := by
      rw [mul_assoc, ← Real.rpow_two P.u, ← Real.rpow_add H.u_pos]
      norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge H.u_pos H.u_le_one (by norm_num)) (by norm_num)

private theorem exp_l_bound {R : ℕ} [NeZero R] {P : Problem R} {l η : ℝ}
    (H : AnnularData P l) (ht : l^2*Real.exp (-η*l) ≤ 1) :
    l*Real.exp (-η*l) ≤ P.u ∧ Real.exp (-η*l) ≤ P.u := by
  have hl : 0 < l := by linarith [H.l_ge_eight]
  have hu := (div_le_iff₀ H.u_pos).mp H.lower
  have hp : l*Real.exp (-η*l) ≤ P.u := by
    apply le_of_mul_le_mul_left ?_ hl
    nlinarith
  exact ⟨hp, (show Real.exp (-η*l) ≤ l*Real.exp (-η*l) by
    nlinarith [Real.exp_pos (-η*l), H.l_ge_eight]).trans hp⟩

theorem exteriorTail_nonneg {R : ℕ} [NeZero R] (η : ℝ)
    (q : Config (Site R R) 3) (x : Site R R) (m : ℕ) :
    0 ≤ exteriorTail η q x m := by
  unfold exteriorTail
  positivity

theorem boundaryPower_nonneg {R : ℕ} [NeZero R] (q : Config (Site R R) 3)
    (x : Site R R) (m : ℕ) (j : ℝ) :
    0 ≤ boundaryPower q x m j := by
  unfold boundaryPower chord
  positivity

/-- Both powers of the boundary trace can be normalized using one common bound. -/
theorem normalized_trace {R : ℕ} [NeZero R] {P : Problem R} {l B η η' : ℝ}
    (H : AnnularData P l) {m : ℕ} (hB : 0 < B)
    (htail : l^2*Real.exp (-η'*l) ≤ 1)
    (htrace : boundaryPower P.q P.x m 2 +
      Replace.lambda P.d * boundaryPower P.q P.x m p + exteriorTail η P.q P.x m ≤
      B*scale (Replace.lambda P.d) P.u*(P.F (4*l)-P.F l)/l+B*Real.exp (-η'*l)) :
    let Λ := scale (Replace.lambda P.d) P.u
    let A := P.F (4*l)-P.F l
    l*(1/Λ)*boundaryPower P.q P.x m 2 ≤ B*(P.u+A) ∧
    l*(Replace.lambda P.d/Λ)*boundaryPower P.q P.x m p ≤ B*(P.u+A) ∧
    exteriorTail η P.q P.x m/Λ ≤ B*2305*P.u^(1/4:ℝ) := by
  have hl : 0 < l := by linarith [H.l_ge_eight]
  let Λ := scale (Replace.lambda P.d) P.u
  have hΛ1 : 1 ≤ Λ := H.scale_ge_one
  have hΛ : 0 < Λ := by linarith
  have hu := H.u_pos
  change boundaryPower P.q P.x m 2 +
      Replace.lambda P.d * boundaryPower P.q P.x m p + exteriorTail η P.q P.x m ≤
      B*Λ*(P.F (4*l)-P.F l)/l+B*Real.exp (-η'*l) at htrace
  have hA := H.annulus_nonneg
  have hA' := H.annulus_div
  have hS₂ := boundaryPower_nonneg P.q P.x m 2
  have hSp := mul_nonneg H.lambda_pos.le (boundaryPower_nonneg P.q P.x m p)
  have hT := exteriorTail_nonneg η P.q P.x m
  obtain ⟨ht, ht'⟩ := exp_l_bound H htail
  have htrace' : l*(boundaryPower P.q P.x m 2 +
      Replace.lambda P.d*boundaryPower P.q P.x m p)*Λ⁻¹ ≤
      B*(P.u+(P.F (4*l)-P.F l)) := by
    have h := mul_le_mul_of_nonneg_left htrace hl.le
    have hmul : l*(B*Λ*(P.F (4*l)-P.F l)/l+B*Real.exp (-η'*l)) =
        B*Λ*(P.F (4*l)-P.F l)+B*(l*Real.exp (-η'*l)) := by field_simp
    rw [hmul] at h
    rw [← div_eq_mul_inv, div_le_iff₀ hΛ]
    nlinarith [mul_le_mul_of_nonneg_left ht hB.le,
      mul_le_mul_of_nonneg_right hΛ1 (show 0 ≤ B*P.u by positivity), mul_nonneg hl.le hT]
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · dsimp [Λ] at htrace'
    rw [one_div]
    nlinarith [mul_nonneg (show 0 ≤ l*(scale (Replace.lambda P.d) P.u)⁻¹ by positivity) hSp]
  · dsimp [Λ] at htrace'
    rw [div_eq_mul_inv]
    nlinarith [mul_nonneg (show 0 ≤ l*(scale (Replace.lambda P.d) P.u)⁻¹ by positivity) hS₂]
  · change exteriorTail η P.q P.x m/Λ ≤ _
    rw [div_le_iff₀ hΛ]
    have hup : P.u ≤ P.u^(1/4:ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_ge H.u_pos H.u_le_one
        (show (1/4:ℝ) ≤ 1 by norm_num)
    have ht'': B*Real.exp (-η'*l) ≤ B*P.u^(1/4:ℝ)*Λ := by
      calc
        _ ≤ B*P.u^(1/4:ℝ) := mul_le_mul_of_nonneg_left (ht'.trans hup) hB.le
        _ ≤ _ := le_mul_of_one_le_right (by positivity) hΛ1
    have hh := mul_le_mul_of_nonneg_left hA' (show 0 ≤ B*Λ by positivity)
    rw [← mul_div_assoc] at hh
    linarith

private theorem p_factor {R : ℕ} [NeZero R] {P : Problem R} {l : ℝ}
    (H : AnnularData P l) :
    (Replace.lambda P.d/scale (Replace.lambda P.d) P.u)*l^(2-p) ≤ 1 := by
  have hl : 0 < l := by linarith [H.l_ge_eight]
  have hs : l⁻¹ ≤ P.u := by
    rw [inv_eq_one_div, div_le_iff₀ hl]
    have h := (div_le_iff₀ H.u_pos).mp H.lower
    linarith
  have hp : l^(2-p) ≤ Real.sqrt P.u := by
    rw [p, show (2-5/2:ℝ) = -(1/2) by norm_num, Real.rpow_neg hl.le,
      ← Real.inv_rpow hl.le, ← Real.sqrt_eq_rpow]
    exact Real.sqrt_le_sqrt hs
  have hscale : 0 < scale (Replace.lambda P.d) P.u := by linarith [H.scale_ge_one]
  calc
    _ ≤ (Replace.lambda P.d/scale (Replace.lambda P.d) P.u)*Real.sqrt P.u :=
      mul_le_mul_of_nonneg_left hp (div_nonneg H.lambda_pos.le hscale.le)
    _ ≤ _ := by
      rw [div_mul_eq_mul_div, div_le_one hscale]
      unfold scale
      linarith

theorem normalized_fill {R : ℕ} [NeZero R] {P : Problem R} {l M B : ℝ}
    (H : AnnularData P l) {m : ℕ} {v : Config (Site R R) 3} (hf : Filled P m M v)
    (hM : 10 < M) (hB : 0 < B) (hm' : m ≤ 3*radius l)
    (htrace₂ : l*(1/scale (Replace.lambda P.d) P.u)*boundaryPower P.q P.x m 2 ≤
      B*(P.u+(P.F (4*l)-P.F l)))
    (htracep : l*(Replace.lambda P.d/scale (Replace.lambda P.d) P.u)*
      boundaryPower P.q P.x m p ≤ B*(P.u+(P.F (4*l)-P.F l))) :
    let A := P.F (4*l)-P.F l
    let C := 3*(M/4)*(B+B^(1/2:ℝ)+B^(3/5:ℝ))
    let E := energy (Replace.lambda P.d) (Replace.ambient v)
      (insideBonds (ball P.x m))/scale (Replace.lambda P.d) P.u
    E ≤ 2*C*A+2*C*P.u^(1/4:ℝ) ∧
    E ≤ C*(A^(1/2:ℝ)+A^(3/5:ℝ))+2*C*P.u^(1/4:ℝ) := by
  let Λ := scale (Replace.lambda P.d) P.u
  let A := P.F (4*l)-P.F l
  have hΛ : 0 < Λ := by linarith [H.scale_ge_one]
  have hl : 0 < l := by linarith [H.l_ge_eight]
  have hmcast : (m:ℝ) ≤ 3*(radius l : ℝ) := by exact_mod_cast hm'
  have hm : (m:ℝ) ≤ 3*l := hmcast.trans (by linarith [H.floor_le])
  have h1 : (1/Λ)*l^(2-(2:ℝ)) ≤ 1 := by
    simp only [sub_self, Real.rpow_zero, mul_one]
    rw [div_le_one hΛ]
    exact H.scale_ge_one
  have h2 := fill_power_normalized (show 0 < M/4 by positivity)
    (one_div_pos.mpr hΛ) hl (Nat.cast_nonneg m) hm
    (boundaryPower_nonneg P.q P.x m 2) (by norm_num : (1:ℝ)<2) hB H.annulus_nonneg
    H.u_pos htrace₂ h1
  have hp := fill_power_normalized (show 0 < M/4 by positivity)
    (div_pos H.lambda_pos hΛ) hl (Nat.cast_nonneg m) hm
    (boundaryPower_nonneg P.q P.x m p) (by norm_num [p]) hB H.annulus_nonneg
    H.u_pos htracep (p_factor H)
  have hq₂ := mul_le_mul_of_nonneg_left (hf.power_bound 2 (Or.inl rfl))
    (show 0 ≤ 1/Λ by positivity)
  have hqp := mul_le_mul_of_nonneg_left (hf.power_bound p (Or.inr rfl))
    (show 0 ≤ Replace.lambda P.d/Λ by positivity [H.lambda_pos])
  have h₂l := hq₂.trans h2.1
  have hpl := hqp.trans hp.1
  have h₂p := hq₂.trans h2.2
  have hpp := hqp.trans hp.2
  have hexp₂ : 1-(1:ℝ)/2 = 1/2 := by norm_num
  have hexpp : 1-(1:ℝ)/p = 3/5 := by norm_num [p]
  rw [hexp₂] at h₂p
  rw [hexpp] at hpp
  simp only [Real.rpow_two] at h₂l h₂p
  have hu₂ := Real.rpow_le_rpow_of_exponent_ge H.u_pos H.u_le_one
    (show (1/4:ℝ) ≤ 1/2 by norm_num)
  have hup := Real.rpow_le_rpow_of_exponent_ge H.u_pos H.u_le_one
    (show (1/4:ℝ) ≤ 3/5 by norm_num)
  have hu' : P.u ≤ P.u^(1/4:ℝ) := by
    simpa using Real.rpow_le_rpow_of_exponent_ge H.u_pos H.u_le_one
      (show (1/4:ℝ) ≤ 1 by norm_num)
  let C := 3*(M/4)*(B+B^(1/2:ℝ)+B^(3/5:ℝ))
  have hC : 0 < C := by dsimp [C]; positivity
  have hCa : 3*(M/4)*B ≤ C := by
    dsimp [C]
    gcongr
    linarith [Real.rpow_nonneg hB.le (1/2:ℝ), Real.rpow_nonneg hB.le (3/5:ℝ)]
  have hCb : 3*(M/4)*B^(1/2:ℝ) ≤ C := by
    dsimp [C]
    gcongr
    linarith [Real.rpow_nonneg hB.le (3/5:ℝ)]
  have hCc : 3*(M/4)*B^(3/5:ℝ) ≤ C := by
    dsimp [C]
    gcongr
    linarith [Real.rpow_nonneg hB.le (1/2:ℝ)]
  have hE : energy (Replace.lambda P.d) (Replace.ambient v) (insideBonds (ball P.x m))/Λ =
      (1/Λ)*(∑ e ∈ insideBonds (ball P.x m), chord v e^2) +
      (Replace.lambda P.d/Λ)*(∑ e ∈ insideBonds (ball P.x m), chord v e^p) := by
    rw [energy_sq_power, add_div]
    ring
  have hA : 0 ≤ A := H.annulus_nonneg
  have hu := H.u_pos
  have hlin : 3*(M/4)*B*(P.u+A) ≤ C*(P.u^(1/4:ℝ)+A) := by
    calc
      _ ≤ C*(P.u+A) := mul_le_mul_of_nonneg_right hCa (by positivity)
      _ ≤ _ := by gcongr
  have hb₂ : 3*(M/4)*B^(1/2:ℝ)*(P.u^(1/2:ℝ)+A^(1/2:ℝ)) ≤
      C*(P.u^(1/4:ℝ)+A^(1/2:ℝ)) := by
    calc
      _ ≤ C*(P.u^(1/2:ℝ)+A^(1/2:ℝ)) := mul_le_mul_of_nonneg_right hCb (by positivity)
      _ ≤ _ := by gcongr
  have hbp : 3*(M/4)*B^(3/5:ℝ)*(P.u^(3/5:ℝ)+A^(3/5:ℝ)) ≤
      C*(P.u^(1/4:ℝ)+A^(3/5:ℝ)) := by
    calc
      _ ≤ C*(P.u^(3/5:ℝ)+A^(3/5:ℝ)) := mul_le_mul_of_nonneg_right hCc (by positivity)
      _ ≤ _ := by gcongr
  change _ / Λ ≤ 2*C*A+2*C*P.u^(1/4:ℝ) ∧
    _ / Λ ≤ C*(A^(1/2:ℝ)+A^(3/5:ℝ))+2*C*P.u^(1/4:ℝ)
  rw [hE]
  constructor
  · linarith [h₂l.trans hlin, hpl.trans hlin]
  · linarith [h₂p.trans hb₂, hpp.trans hbp]

end SigmaModel.Replace
