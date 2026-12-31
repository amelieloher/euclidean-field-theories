module

public import SigmaModel.Proofs.FieldLimit.LiftLocal.Support
public import SigmaModel.Proofs.Lift.ResampleInitial.Geometry
public import SigmaModel.Proofs.Cost.LiftOne.Period
public import SigmaModel.Proofs.Tools.Chain.Setup

/-! FieldLiftLocal, L7883–L7888, L7999: selected scale and the comparison margin. -/

public section

namespace SigmaModel.FieldLiftLocalAux

open CostLiftOne

theorem field_scale_bounds {n L : ℕ} (hn : 3 ≤ n) (hL : 2 ≤ L)
    {β r B S : ℝ} (hB : 1 ≤ B) (hrem : IsRemaining n β r B)
    (hS : IsRemaining n β ((L : ℝ)^fieldLevel L r B) S) :
    1 ≤ fieldSide L r B ∧ B ≤ S ∧ fieldSide L r B ≤ L * S^(1/6 : ℝ) := by
  obtain ⟨hm,hm',hm'',hlevel⟩ := FieldScaleAux.field_rounding
    (by exact_mod_cast (by omega : 1 < L)) hrem.1 hB
  have hBS : B ≤ S := by
    apply ((logLength_strictMonoOn hn).le_iff_le hrem.2.2.1 hS.2.2.1).1
    rw [hrem.2.2.2,hS.2.2.2]
    linarith [Real.log_le_log (by positivity : 0 < (L : ℝ)^fieldLevel L r B) hlevel]
  refine ⟨hm.trans hm',hBS,hm''.le.trans ?_⟩
  exact mul_le_mul_of_nonneg_left
    ((min_le_right _ _).trans (Real.rpow_le_rpow (by linarith) hBS (by norm_num))) (by positivity)

/-- The comparison margin gives the rectangle window for each cell. -/
theorem window_of_margin {L N k j t : ℕ} {B Pper : ℝ} (hL : 2 ≤ L)
    (hj : LocMarginAt L N k j t t B Pper) (ht : 3 ≤ t) :
    MobRectWindow L N k t t B Pper := by
  obtain ⟨h1,h2,h3,h4,h5⟩ := hj
  have hd := Nat.le_of_dvd (by omega : 0 < t) h3
  have hk := Nat.pow_le_pow_right (by omega : 0 < L) h1.le
  have h2k : 2*L^k ≤ L^j := by
    calc
      _ ≤ L * L^k := Nat.mul_le_mul_right _ hL
      _ = L^(k+1) := by rw [pow_succ,mul_comm]
      _ ≤ _ := Nat.pow_le_pow_right (by omega) h1
  exact ⟨h1.le.trans h2,ht,ht,h2k.trans hd,hk.trans hd,j,h1,h2,h3,h4,h5⟩

/-- A sufficiently large power margin contains the whole plane weight support. -/
theorem weight_period {L J k j N : ℕ} {φ : ℝ → ℝ} {T : ℕ → ℕ} [∀ i, NeZero (T i)]
    (hL : 2 ≤ L) (hk : k ≤ J) (hc : (rectChain T T).IsCompatible
      (fun _ => ordinaryGrid φ L) J)
    {B P m : ℝ} (hm : 1 ≤ m) (hB : 32*(L : ℝ)^2+1 ≤ B)
    (hmB : m ≤ L * B^(1/6 : ℝ)) (hP : 2 ≤ P)
    (hmar : LocMarginAt L N k j (T 0) (T 0) B P) :
    32*m^2 < T k := by
  obtain ⟨hkj,_,⟨u,hu⟩,_,hpow⟩ := hmar
  have he := rectangular_side hc k hk
  have ht : T k = L^(j-k)*u := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos (by omega : 0 < L) k)
    rw [← he,hu,← mul_assoc,← pow_add,Nat.add_sub_of_le hkj.le]
  have hu' : 0 < u := by
    by_contra! h
    have : u = 0 := by omega
    simp [this,NeZero.ne (T 0)] at hu
  have hpow' : B^P ≤ T k := hpow.trans (by
    exact_mod_cast (ht ▸ Nat.le_mul_of_pos_right (L^(j-k)) hu'))
  have hB1 : 1 ≤ B := by nlinarith [sq_nonneg (L : ℝ)]
  have hb : B^(1/6 : ℝ) ≤ B^(1/2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hB1 (by norm_num)
  have hms : m ≤ L * Real.sqrt B := hmB.trans
    (mul_le_mul_of_nonneg_left (by rwa [Real.sqrt_eq_rpow]) (by positivity))
  have hsq := pow_le_pow_left₀ (by linarith : 0 ≤ m) hms 2
  rw [mul_pow,Real.sq_sqrt (by linarith : 0 ≤ B)] at hsq
  have hBsq : B^2 ≤ B^P := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hB1 (by simpa using hP)
  nlinarith [mul_le_mul_of_nonneg_right hB (show 0 ≤ B by linarith)]

/-- The collar budget leaves ten cell widths at all intermediate levels. -/
theorem collar_room {L k i : ℕ} {C Cr B A : ℝ} (hL : 0 < L) (hi : i ≤ k)
    (hC : Cr ≤ C) (hA : A ≤ (L : ℝ)^k * Cr * Real.log (2+B)^18) :
    A + (10*L^i : ℕ) ≤ (L^k * (20+⌈C*Real.log (2+B)^18⌉₊) : ℕ) := by
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hpow := pow_le_pow_right₀ hLr hi
  have hceil := Nat.le_ceil (C*Real.log (2+B)^18)
  have hlog : 0 ≤ Real.log (2+B)^18 := by positivity
  push_cast
  calc
    _ ≤ (L : ℝ)^k * Cr * Real.log (2+B)^18 + 10*(L : ℝ)^k := by gcongr
    _ ≤ (L : ℝ)^k * (20 + (⌈C*Real.log (2+B)^18⌉₊ : ℝ)) := by
      rw [mul_assoc, mul_comm (10 : ℝ), ← mul_add]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith [mul_le_mul_of_nonneg_right hC hlog]

end SigmaModel.FieldLiftLocalAux
