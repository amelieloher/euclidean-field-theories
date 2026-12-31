module

public import YMFlow.M1.Proofs.Mean.ZLow
public import YMFlow.M1.Proofs.Mean.Num
import YMFlow.Lib.Graphs.Graphs03

/-!
# Mean: the bound for one flow, given that `α` is large

`R = ⌈α² exp T⌉`, `T = (log α)^{D+3}`, `Q = C_m α R⁴`.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace YMFlow.M1.Mean

open YMFlow

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

theorem exp_four_pow {α T : ℝ} (hα : 0 < α) :
    Real.exp (Real.log 4 + 4 * Real.log α + 2 * T) = 4 * α ^ 4 * Real.exp T ^ 2 := by
  have h1 : Real.exp (4 * Real.log α) = α ^ 4 := by
    rw [show (4 : ℝ) * Real.log α = ((4 : ℕ) : ℝ) * Real.log α by norm_num, Real.exp_nat_mul,
      Real.exp_log hα]
  have h2 : Real.exp (2 * T) = Real.exp T ^ 2 := by
    rw [show (2 : ℝ) * T = ((2 : ℕ) : ℝ) * T by norm_num, Real.exp_nat_mul]
  rw [Real.exp_add, Real.exp_add, Real.exp_log (by norm_num), h1, h2]

variable {F : Flow K} {m : ℕ} {hm : F.Def m} {Cp ct Ct Ccu : ℝ}

/-- `R ≥ 2`, `R² ≤ side` and the two bounds of `R`. -/
theorem choose_R (hα3 : 3 ≤ F.βs m) {T : ℝ} (hT0 : 0 ≤ T)
    (hside : Real.log 4 + 4 * Real.log (F.βs m) + 2 * T ≤
      (F.βs m / 2 - K.βstar - kappa N * Real.log K.b) / kappa N)
    (hs1 : ((K.b : ℕ) : ℝ) ^ (F.n - m) ≤ ((F.side m : ℕ) : ℝ))
    (hs2 : Real.exp ((F.βs m / 2 - K.βstar - kappa N * Real.log K.b) / kappa N) ≤ ((K.b : ℕ) : ℝ) ^ (F.n - m)) :
    let R := ⌈F.βs m ^ 2 * Real.exp T⌉₊
    F.βs m ^ 2 * Real.exp T ≤ R ∧ (R : ℝ) ≤ 2 * F.βs m ^ 2 * Real.exp T ∧ 2 ≤ R ∧ R ^ 2 ≤ (F.side m : ℕ) := by
  intro R
  have hα0 : 0 < F.βs m := by linarith
  have hE : 1 ≤ Real.exp T := Real.one_le_exp hT0
  have hα2 : 9 ≤ F.βs m ^ 2 := by nlinarith
  have h9 : 9 ≤ F.βs m ^ 2 * Real.exp T := by nlinarith
  have hR1 : F.βs m ^ 2 * Real.exp T ≤ R := Nat.le_ceil _
  have hR2 : (R : ℝ) ≤ 2 * F.βs m ^ 2 * Real.exp T := by
    have := Nat.ceil_lt_add_one (by positivity : 0 ≤ F.βs m ^ 2 * Real.exp T)
    linarith
  have hR3 : 2 ≤ R := by
    have : (2 : ℝ) ≤ R := by linarith
    exact_mod_cast this
  refine ⟨hR1, hR2, hR3, ?_⟩
  have hRpos : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have h1 : (R : ℝ) ^ 2 ≤ (2 * F.βs m ^ 2 * Real.exp T) ^ 2 := pow_le_pow_left₀ hRpos hR2 2
  have h2 : (2 * F.βs m ^ 2 * Real.exp T) ^ 2 = 4 * F.βs m ^ 4 * Real.exp T ^ 2 := by ring
  have h3 := exp_four_pow (T := T) hα0
  have h4 : Real.exp (Real.log 4 + 4 * Real.log (F.βs m) + 2 * T) ≤
      Real.exp ((F.βs m / 2 - K.βstar - kappa N * Real.log K.b) / kappa N) := Real.exp_le_exp.2 hside
  have h5 : (R : ℝ) ^ 2 ≤ ((F.side m : ℕ) : ℝ) := by linarith
  exact_mod_cast h5

/-- The bound for one flow, when `α` is large. -/
theorem final_flow (D : ℝ) (hb : Pointwise.Body F m hm Cp) (htail : Tail.Body F m hm ct Ct) (S : SUF N)
    (hct : 0 < ct) (hCcu : 0 ≤ Ccu) (hm1 : 1 ≤ m)
    (hcub : ∀ R : ℕ, 2 ≤ R → R ^ 2 ≤ (F.side m : ℕ) →
      (∀ U, |F.S m hm U - F.S m hm 1 -
        ∑ k : CubeIdx ((F.side m : ℕ+) : ℕ) R, F.SY0 m hm R ((cubeSym R k : Sym (Torus (F.side m))).pull U)| ≤
          Ccu * F.βs m * (Fintype.card (Pt (Torus (F.side m))) : ℝ) / R) ∧
      (Fintype.card (CubeIdx ((F.side m : ℕ+) : ℕ) R) : ℝ) * Real.log (F.Z0 m hm R) -
        Ccu * F.βs m * (Fintype.card (Pt (Torus (F.side m))) : ℝ) / R ≤ Real.log (F.Zfull m hm))
    (hs1 : ((K.b : ℕ) : ℝ) ^ (F.n - m) ≤ ((F.side m : ℕ) : ℝ))
    (hs2 : Real.exp ((F.βs m / 2 - K.βstar - kappa N * Real.log K.b) / kappa N) ≤ ((K.b : ℕ) : ℝ) ^ (F.n - m))
    (hside : Real.log 4 + 4 * Real.log (F.βs m) + 2 * Real.log (F.βs m) ^ (D + 3) ≤
      (F.βs m / 2 - K.βstar - kappa N * Real.log K.b) / kappa N)
    (hE1 : 8 * Ccu ≤ F.βs m)
    (hE2 : max (Real.log (24 * (Cp + 1))) (Real.log (1152 * max 1 (8 * Cp * S.Clog + 4 * C3 S K.c))) +
        (9 + |Ct|) * Real.log (F.βs m) + 5 * Real.log (F.βs m) ^ (D + 3) ≤
      (ct * K.c ^ 2 / 64) * Real.exp (2 * Real.log (Real.log (F.βs m)) ^ 2)) :
    Integrable (F.Upsilon m hm) (F.law m hm) ∧
    Integrable (fun U => (plaqCount (F.tau m hm / 2) U : ℝ)) (F.law m hm) ∧
    |∫ U, F.Upsilon m hm U ∂(F.law m hm)| +
        F.βs m ^ 2 * ∫ U, (plaqCount (F.tau m hm / 2) U : ℝ) ∂(F.law m hm) ≤
      ((F.side m : ℕ) : ℝ) ^ 4 * Real.exp (-(Real.log (F.βs m) ^ (D + 3))) := by
  have hα3 : 3 ≤ F.βs m := (F.adm m hm).three_le
  have hα0 : 0 < F.βs m := by linarith
  have hlog0 : 0 ≤ Real.log (F.βs m) := Real.log_nonneg (by linarith)
  set T := Real.log (F.βs m) ^ (D + 3) with hT
  have hT0 : 0 ≤ T := Real.rpow_nonneg hlog0 _
  have hCp : 0 ≤ Cp := by
    by_contra h
    rw [not_le] at h
    nlinarith [(lineBound_S hb).nonneg]
  have hc : 0 < K.c := (F.adm m hm).W.c_pos
  set Cm := max 1 (8 * Cp * S.Clog + 4 * C3 S K.c) with hCm
  obtain ⟨hR1, hR2, hR3, hR4⟩ := choose_R hα3 hT0 hside hs1 hs2
  set R := ⌈F.βs m ^ 2 * Real.exp T⌉₊ with hR
  have hRpos : 0 < R := by omega
  have hcb := hcub R hR3 hR4
  have hV : (Fintype.card (Pt (Torus (F.side m))) : ℝ) = ((F.side m : ℕ) : ℝ) ^ 4 := Lib.Graphs.card_pt _
  rw [hV] at hcb
  have hCm1 : 1 ≤ Cm := le_max_left _ _
  have hQ : 0 ≤ Cm * F.βs m * (R : ℝ) ^ 4 := by positivity
  have hZ0 := Z0_exp hb S (Cm := Cm) (le_max_right _ _) R
  have hSY : ∀ V, |F.SY0 m hm R V| ≤ Cm * F.βs m * (R : ℝ) ^ 4 := by
    intro V
    refine (SY0_bound hb S R V).trans ?_
    have h3 := C3_nonneg S K.c
    have hR4' : (0 : ℝ) ≤ (R : ℝ) ^ 4 := by positivity
    have h1 : 8 * Cp * S.Clog ≤ Cm := by
      have := le_max_right 1 (8 * Cp * S.Clog + 4 * C3 S K.c)
      linarith
    have : 0 ≤ (Cm - 8 * Cp * S.Clog) * F.βs m * (R : ℝ) ^ 4 :=
      mul_nonneg (mul_nonneg (by linarith) hα0.le) hR4'
    nlinarith
  obtain ⟨hi1, hi2, hle⟩ := flow_estimate hb htail S hCcu hm1 hRpos hQ hSY hZ0 hcb.1 hcb.2
  refine ⟨hi1, hi2, hle.trans ?_⟩
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hτ : K.c ^ 2 * Real.exp (2 * Real.log (Real.log (F.βs m)) ^ 2) ≤ F.βs m * F.tau m hm ^ 2 :=
    tau_sq_lower (F.adm m hm)
  exact num_bound hα3 hT0 hCp hCm1 hct hc hτ hR1 hR2 hE1 hE2

end YMFlow.M1.Mean
