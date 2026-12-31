module

public import SigmaModel.Proofs.Step.ChangeBounds.StepBounds

/-! Final coefficient growth and the common half-budget for the two mask changes, L2133. -/

public section

namespace SigmaModel.ChangeBudget

@[expose] noncomputable def outputConstant (Cl : StepClass) (Cs C₁ Ce t U K : ℝ) : ℝ :=
  let Z := shiftBound Cs C₁ K
  K + 2*(1+siteCost*(4*Z*kineticConstant Cl t U +
    Real.exp (2*t)*(4+48*Z*Ce+K)+(3+32*Z*Ce)))

private theorem kineticConstant_nonneg {Cl : StepClass} (hCl : Cl.IsValid) (t U : ℝ) :
    0 ≤ kineticConstant Cl t U := by
  have hc : 0 ≤ Cl.c₀ := by linarith [hCl.d_pos, hCl.d_lt]
  have hd := hCl.d_pos.le
  unfold kineticConstant
  positivity

theorem outputConstant_ge {Cl : StepClass} (hCl : Cl.IsValid)
    {Cs C₁ Ce t U K : ℝ} (hCs : 0 ≤ Cs) (hC₁ : 1 ≤ C₁) (hCe : 0 ≤ Ce) (hK : 1 ≤ K) :
    K ≤ outputConstant Cl Cs C₁ Ce t U K := by
  have hC₁0 := zero_le_one.trans hC₁
  have hK0 := zero_le_one.trans hK
  have hZ : 0 ≤ shiftBound Cs C₁ K := by unfold shiftBound; positivity
  have hD := kineticConstant_nonneg hCl t U
  have hJ := siteCost_nonneg
  unfold outputConstant
  dsimp only
  exact le_add_of_nonneg_right (by positivity)

theorem output_scales {Cl : StepClass} {X : StepData} {m : ℕ} {Q : ℝ}
    (hL : X.IsLarge (m+1) Q) (hCl : Cl.IsValid) {Cs C₁ Ce t U K z : ℝ}
    (hCs : 0 ≤ Cs) (hC₁ : 1 ≤ C₁) (hCe : 0 ≤ Ce) (hK : 1 ≤ K)
    (hz0 : 0 ≤ z) (hz : z ≤ shiftBound Cs C₁ K * X.big^m) :
    let J := siteCost * (X.M' : ℝ)^2
    let q := X.eps ^ (1/4 : ℝ)
    let B := Ce * X.u'^2
    let C := K * X.eps^2 * X.big^m
    let N := outputConstant Cl Cs C₁ Ce t U K * q * X.big^(m+4) / 2
    J*z*(kineticConstant Cl t U*X.u') ≤ N ∧
      J*(Real.exp (2*t)*(4*q+3*z*B+C)+(3*q+2*z*B)) ≤ N := by
  let J := siteCost * (X.M' : ℝ)^2
  let q := X.eps ^ (1/4 : ℝ)
  let Z := shiftBound Cs C₁ K
  let D := kineticConstant Cl t U
  let A := 4*Z*D
  let B := Real.exp (2*t)*(4+48*Z*Ce+K)+(3+32*Z*Ce)
  let N := outputConstant Cl Cs C₁ Ce t U K * q * X.big^(m+4) / 2
  have hJ := siteCost_nonneg
  have hD := kineticConstant_nonneg hCl t U
  have hC₁0 := zero_le_one.trans hC₁
  have hK0 := zero_le_one.trans hK
  have hZ : 0 ≤ Z := by dsimp [Z, shiftBound]; positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hq : 0 ≤ q := Real.rpow_nonneg hL.normal.eps_pos.le _
  have hbig := hL.normal.big
  have hu : 0 ≤ X.u' := hL.ratioU.1.le.trans hL.ratioU.2.1
  have he := hL.normal.eps_pos.le
  have hε : X.eps ≤ q := quarter_ge_eps hL.normal
  have hε₂ : X.eps^2 ≤ q :=
    (pow_le_of_le_one he hL.normal.eps_le_one (by norm_num : (2 : ℕ) ≠ 0)).trans hε
  have hJ' : J ≤ siteCost * X.big^2 := by
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (M'_le_big hL) 2) hJ
  have hu' : X.u' ≤ 4*q*X.big :=
    (u'_bound hL).trans (by gcongr)
  have hu₂ : X.u'^2 ≤ 16*q*X.big^2 := by
    calc _ ≤ (4*X.eps*X.big)^2 := pow_le_pow_left₀ hu (u'_bound hL) _
      _ = 16*X.eps^2*X.big^2 := by ring
      _ ≤ _ := by gcongr
  have hze : z * (Ce * X.u'^2) ≤ 16*Z*Ce*q*X.big^(m+2) := by
    calc _ ≤ (Z*X.big^m) * (Ce*(16*q*X.big^2)) := by gcongr
      _ = _ := by rw [pow_add]; ring
  have hq' : q ≤ q*X.big^(m+2) := le_mul_of_one_le_right hq (one_le_pow₀ hbig)
  have hc : K*X.eps^2*X.big^m ≤ K*q*X.big^(m+2) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hε₂ hK0)
      (pow_le_pow_right₀ hbig (by omega)) (pow_nonneg (zero_le_one.trans hbig) _)
      (mul_nonneg hK0 hq)
  have ha : z*(D*X.u') ≤ A*q*X.big^(m+2) := by
    calc
      _ ≤ (Z*X.big^m)*(D*(4*q*X.big)) := by gcongr
      _ = A*q*X.big^(m+1) := by rw [pow_succ]; dsimp [A]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hbig (by omega)) (mul_nonneg hA hq)
  have hb : Real.exp (2*t)*(4*q+3*z*(Ce*X.u'^2)+K*X.eps^2*X.big^m) +
      (3*q+2*z*(Ce*X.u'^2)) ≤ B*q*X.big^(m+2) := by
    calc
      _ ≤ Real.exp (2*t)*(4*(q*X.big^(m+2))+3*(16*Z*Ce*q*X.big^(m+2))+
        K*q*X.big^(m+2))+(3*(q*X.big^(m+2))+2*(16*Z*Ce*q*X.big^(m+2))) := by
          rw [mul_assoc (3 : ℝ) z, mul_assoc (2 : ℝ) z]
          apply add_le_add
          · exact mul_le_mul_of_nonneg_left
              (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hq' (by norm_num))
                (mul_le_mul_of_nonneg_left hze (by norm_num))) hc) (Real.exp_nonneg _)
          · exact add_le_add (mul_le_mul_of_nonneg_left hq' (by norm_num))
              (mul_le_mul_of_nonneg_left hze (by norm_num))
      _ = _ := by dsimp [B]; ring
  have hf (P : ℝ) (hP : 0 ≤ P) (hP' : P ≤ A+B) :
      (siteCost*X.big^2)*(P*q*X.big^(m+2)) ≤ N := by
    have hconst : siteCost*P ≤ outputConstant Cl Cs C₁ Ce t U K/2 := by
      refine (mul_le_mul_of_nonneg_left hP' hJ).trans ?_
      dsimp [outputConstant, A, B, D, Z]
      linarith
    calc
      _ = (siteCost*P)*q*X.big^(m+4) := by
        rw [show m+4 = 2+(m+2) by omega, pow_add]
        ring
      _ ≤ (outputConstant Cl Cs C₁ Ce t U K/2)*q*X.big^(m+4) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hconst hq) (by positivity)
      _ = N := by dsimp [N]; ring
  constructor
  · change J*z*(D*X.u') ≤ N
    rw [mul_assoc]
    exact (mul_le_mul hJ' ha (by positivity) (by positivity)).trans
      (hf A hA (le_add_of_nonneg_right hB))
  · change J*_ ≤ N
    exact (mul_le_mul hJ' hb (by positivity) (by positivity)).trans
      (hf B hB (le_add_of_nonneg_left hA))

end SigmaModel.ChangeBudget
